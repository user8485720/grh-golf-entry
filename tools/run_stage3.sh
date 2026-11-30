#!/bin/bash
# Stage 3: join (tactic lines and structure fields), pack, remove optional spaces, re-check, score.
# usage: run_stage3.sh IN_SRC WORK_DIR LEAN_BIN PACKAGES_DIR [--lambda]
# Every step is certified by Lean's parser against IN_SRC; nothing is elaborated. Build the result
# (build_direct.py) and replay it (JudgeReplay.lean) before trusting it.
set -u
IN="$1"; J="$2"; LEAN="$3"; PK="$4"; LAM="${5:-}"
HERE="$(cd "$(dirname "$0")" && pwd)"
# The first line every file of the entry carries. It describes all the changes from the compact
# edition, including those of the re-layout this run started from (comments removed, `{ }` blocks).
HDR='-- Modified from lsernau/grh-lean, compact edition (commit 72fead10), Apache-2.0: comments removed, and only whitespace, `;`, `( )`, `{ }` blocks, `λ` for `fun` and `(x : _)` binders were changed. See NOTICE.'
rm -rf "${J}" && mkdir -p "${J}"
echo "[1] $(date +%H:%M:%S) join lines, one command at a time, each checked against the original syntax tree"
python3 -I "${HERE}/join_tactics.py" "${IN}" "${J}/joined" --lean "${LEAN}" --packages "${PK}" --jobs 3 --work "${J}/work" || { echo "join failed"; exit 1; }
echo "[2] $(date +%H:%M:%S) pack: conservative (p1) and aggressive (p2)"
python3 -I "${HERE}/pack_commands.py" "${J}/joined" "${J}/p1" --join-imports --header "${HDR}"
python3 -I "${HERE}/pack_commands.py" "${J}/joined" "${J}/p2" --join-imports --append-ambiguous --append-to-imports --header "${HDR}"
echo "[3] $(date +%H:%M:%S) parse check of the aggressive pack against the input"
python3 -I "${HERE}/parse_check.py" "${IN}" "${J}/p2" --lean "${LEAN}" --packages "${PK}" --jobs 3 --work "${J}/chk2" --report "${J}/chk2/report.json" --normalised
python3 -I - "${J}" <<'PY'
import json, os, shutil, sys
j = sys.argv[1]
rep = json.load(open(os.path.join(j, "chk2", "report.json"), encoding="utf-8"))
diff = set(rep["different"])
shutil.copytree(os.path.join(j, "p2"), os.path.join(j, "packed"))
for rel in diff:
    shutil.copyfile(os.path.join(j, "p1", rel), os.path.join(j, "packed", rel))
print("files taken from the conservative pack:", len(diff))
PY
echo "[4] $(date +%H:%M:%S) remove the spaces Lean does not need"
python3 -I "${HERE}/squeeze_ws.py" "${J}/packed" "${J}/final" --lean "${LEAN}" --packages "${PK}" --jobs 3 --work "${J}/sq" ${LAM} || { echo "squeeze failed"; exit 1; }
echo "[5] $(date +%H:%M:%S) parse check of the final tree against the input"
python3 -I "${HERE}/parse_check.py" "${IN}" "${J}/final" --lean "${LEAN}" --packages "${PK}" --jobs 3 --work "${J}/chk3" --report "${J}/chk3/report.json" --normalised
echo "final parse check exit code: $?"
echo "[6] $(date +%H:%M:%S) the counter's own checks and the score"
python3 -I "${HERE}/ci_text_checks.py" "${J}/final"
for T in packed final; do python3 -I "${HERE}/leaderboard_count.py" "${J}/${T}" | sed -n '1,4p' | cut -c1-230; done
echo "done $(date +%H:%M:%S)"
