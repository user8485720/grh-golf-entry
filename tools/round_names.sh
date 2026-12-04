#!/bin/bash
# Rename the entry's constants (and alias Mathlib theorems) from a finished build, then build the result.
# usage: round_names.sh SRC BUILD WORK [EXCLUDE_FILE] [CODES_FROM_REPORT]
#   SRC:   the tree that BUILD built (with comments)
#   BUILD: a finished build_direct.py folder of SRC (lib/ with .olean and .ilean, src/ blanked)
#   WORK:  where the analysis, the renamed tree (WORK/renamed/src) and its build (WORK/build) go
# Every step but the build is quick; the build is resumable (rerun this script after a fix).
set -u
SRC="$1"; BUILD="$2"; WORK="$3"; EXCL="${4:-}"; FROM="${5:-}"
HERE="$(cd "$(dirname "$0")" && pwd)"
# where things are: set these (for example in a small env file you source first)
T="${LEAN_TOOLCHAIN:?set LEAN_TOOLCHAIN to the Lean v4.35.0 toolchain folder (holds bin/lean)}"
P="${MATHLIB_PACKAGES:?set MATHLIB_PACKAGES to the .lake/packages folder of a built Mathlib 56a00585}"
REF="${LAKE_REF:?set LAKE_REF to a Lake project that built this tree once (build_direct.py reads its setup)}"
CODES="${CODES:-${HERE}/code_chars.txt}"
LP=""; for p in batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do LP="${LP}${P}/${p}/.lake/build/lib/lean:"; done
A="${WORK}/ana"; mkdir -p "${A}"
say() { echo "[$(date +%H:%M:%S)] $*"; }

say "modules and files"
python3 -I "${HERE}/ci_text_checks.py" "${SRC}" --lists-to "${A}" > /dev/null
find "${SRC}" -name '*.lean' | sort > "${A}/ns_list.txt"

say "constant kinds, namespace commands, external names (in parallel)"
( cd "${A}" && env LEAN_PATH="${LP}${BUILD}/lib" LEAN_SYSROOT="${T}" LEAN_NUM_THREADS=2 "${T}/bin/lean" --run "${HERE}/ConstKinds.lean" "${A}/modules.txt" > kinds.tsv 2> kinds.err ) &
( cd "${A}" && env LEAN_PATH="${LP}${BUILD}/lib" LEAN_SYSROOT="${T}" LEAN_NUM_THREADS=2 "${T}/bin/lean" --run "${HERE}/NsCmds.lean" "${A}/ns_list.txt" "${A}/modules.txt" > ns.tsv 2> ns.err ) &
( python3 -I "${HERE}/measure_refs.py" "${BUILD}" "${SRC}" --external-names "${A}/ext_names.txt" > "${A}/measure.txt" && cd "${A}" && env LEAN_PATH="${LP%:}" LEAN_SYSROOT="${T}" LEAN_NUM_THREADS=2 "${T}/bin/lean" --run "${HERE}/NameKinds.lean" "${A}/ext_names.txt" > ext_kinds.tsv 2> ext_kinds.err ) &
wait
for f in kinds ns ext_kinds; do [ -s "${A}/${f}.tsv" ] || { say "${f}.tsv is empty:"; head -c 600 "${A}/${f}.err"; exit 1; }; done
say "kinds $(wc -l < "${A}/kinds.tsv") | namespace records $(wc -l < "${A}/ns.tsv") | external names $(wc -l < "${A}/ext_kinds.tsv")"
awk -F'\t' '$1=="F" && $4!="0"' "${A}/ns.tsv" | head -3

say "rename"
R="${WORK}/renamed/src"; rm -rf "${WORK}/renamed"
python3 -I "${HERE}/rename_consts.py" --build "${BUILD}" --src "${SRC}" --out "${R}" --kinds "${A}/kinds.tsv" --codes "${CODES}" \
  --parents --ns "${A}/ns.tsv" --ns-list "${A}/ns_list.txt" --aliases "${A}/ext_kinds.tsv" --report "${A}/rename_report.json" \
  ${EXCL:+--exclude "${EXCL}"} ${FROM:+--codes-from "${FROM}"} > "${A}/rename.out" || { cat "${A}/rename.out"; exit 1; }
grep -E '"(renamed|parents_renamed|aliases|edits|characters_saved)"' "${A}/rename.out"

say "headers"
python3 -I - "${R}" <<'PY'
import os, sys
root = sys.argv[1]
H = "-- Modified from lsernau/grh-lean, compact edition (commit 72fead10), Apache-2.0: comments removed; declarations renamed, Mathlib theorems used through short aliases, layout changed. See NOTICE."
HM = "-- Modified from lsernau/grh-lean, compact edition (commit 72fead10), Apache-2.0: declarations renamed, layout changed, λ for fun. See NOTICE."
n = 0
for d, _, fs in os.walk(root):
    for f in fs:
        if not f.endswith(".lean"):
            continue
        p = os.path.join(d, f); rel = os.path.relpath(p, root)
        t = open(p, encoding="utf-8").read()
        first, rest = t.split("\n", 1)
        if rel.split(os.sep)[0] in ("Lib", "New"):
            assert first.startswith("-- Modified from"), p
            t = H + "\n" + rest; n += 1
        elif rel == "Main.lean":
            assert first.startswith("-- Modified from"), p
            t = HM + "\n" + rest; n += 1
        open(p, "w", encoding="utf-8", newline="\n").write(t)
print("headers set in", n, "files")
PY

say "score and the counter's checks"
python3 -I "${HERE}/leaderboard_count.py" "${R}" | sed -n '3,4p' | cut -c1-200
B2="${WORK}/build"; mkdir -p "${B2}"
python3 -I "${HERE}/ci_text_checks.py" "${R}" --strip-to "${B2}/src" --lists-to "${WORK}/lists" | sed -n '2,3p;6,8p'
cp "${SRC}/Statements.lean" "${B2}/src/Statements.lean"

say "build"
python3 -I "${HERE}/build_direct.py" --src "${B2}/src" --out "${B2}" --ref "${REF}" --lean "${T}/bin/lean" --workers "${WORKERS:-4}" --threads 2 > "${B2}/driver.out" 2>&1
echo "driver exit code: $?" >> "${B2}/driver.out"
tail -n 3 "${B2}/driver.out" | cut -c1-300
say "done"
