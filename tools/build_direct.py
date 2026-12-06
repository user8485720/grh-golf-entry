#!/usr/bin/env python3
"""Compile a GRH-golf source tree module by module, into a separate output folder.

Each module is compiled with the command Lake itself uses for it (taken from Lake's trace log):

    LEAN_PATH=<package libs>:<OUT>/lib lean --tstack=400000 <src>/<Mod>.lean \
        -o <OUT>/lib/<Mod>.olean -i <OUT>/lib/<Mod>.ilean --setup <OUT>/setup/<Mod>.setup.json --json

The setup file is the reference build's own setup file for that module with the project's artifact
paths pointed at OUT, so options, module name and import resolution are exactly Lake's. Nothing is
written outside OUT: the package libraries and the reference build are only read.

Modules are scheduled in import order, most-depended-on first. A failed module is reported and its
dependents are skipped; everything else still builds. Re-running resumes: a module is skipped when
its source hash and its imports' results are unchanged.

usage: build_direct.py --src SRC --out OUT --ref REF_PROJECT --lean LEAN_BIN
                       [--workers 6] [--threads 3] [--limit N] [--timeout 10800]
"""
from __future__ import annotations

import argparse
import hashlib
import heapq
import json
import os
import re
import signal
import subprocess
import sys
import threading
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import leaderboard_count as cc  # noqa: E402


def sha(path: str) -> str:
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--ref", required=True, help="reference Lake project (read only): its .lake/build gives setup files")
    ap.add_argument("--lean", required=True)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--threads", type=int, default=3)
    ap.add_argument("--limit", type=int, default=0, help="stop after this many modules (smoke test)")
    ap.add_argument("--timeout", type=int, default=10800)
    a = ap.parse_args()

    src, out = os.path.abspath(a.src), os.path.abspath(a.out)
    ref_lib = os.path.join(os.path.abspath(a.ref), ".lake", "build", "lib", "lean")
    ref_ir = os.path.join(os.path.abspath(a.ref), ".lake", "build", "ir")
    lib, setup_dir, log_dir = (os.path.join(out, d) for d in ("lib", "setup", "logs"))
    for d in (lib, setup_dir, log_dir):
        os.makedirs(d, exist_ok=True)

    # package library path, exactly as Lake had it (from a reference trace log), plus our own lib
    with open(os.path.join(ref_lib, "Main.trace"), encoding="utf-8") as fh:
        first = json.load(fh)["log"][0]["message"]
    lean_path = [p for p in re.search(r"LEAN_PATH=(\S+)", first).group(1).split(":") if p != ref_lib]
    absent = [p for p in lean_path if not os.path.isdir(p)]
    for p in absent:
        print("note: package library not built (Lake lists it anyway):", p)
    if not any(p.endswith("/mathlib/.lake/build/lib/lean") and os.path.isdir(p) for p in lean_path):
        print("Mathlib's built library is missing; cannot build")
        return 2
    env = dict(os.environ)
    env["LEAN_PATH"] = ":".join(lean_path + [lib])
    env["LEAN_NUM_THREADS"] = str(a.threads)

    mods: dict[str, str] = {}
    for d, _, fs in os.walk(src):
        for f in fs:
            if f.endswith(".lean"):
                p = os.path.join(d, f)
                mods[os.path.relpath(p, src)[:-5].replace(os.sep, ".")] = p
    imports: dict[str, list[str]] = {}
    for m, p in mods.items():
        with open(p, "rb") as fh:
            text = cc.normalize(fh.read())
        imports[m] = [i for i in cc.parse_imports(cc.strip_comments(text)) if i in mods]
    dependents: dict[str, list[str]] = {m: [] for m in mods}
    for m, imps in imports.items():
        for i in imps:
            dependents[i].append(m)

    # weight = number of transitive dependents (build the most-needed modules first)
    weight: dict[str, int] = {}
    closure: dict[str, set[str]] = {}

    def down(m: str) -> set[str]:
        if m not in closure:
            s: set[str] = set()
            for d in dependents[m]:
                s.add(d)
                s |= down(d)
            closure[m] = s
        return closure[m]

    sys.setrecursionlimit(100000)
    for m in mods:
        weight[m] = len(down(m))

    status_path = os.path.join(out, "status.json")
    status: dict[str, dict] = {}
    if os.path.exists(status_path):
        with open(status_path, encoding="utf-8") as fh:
            status = json.load(fh)
    src_hash = {m: sha(p) for m, p in mods.items()}

    def olean(m: str) -> str:
        return os.path.join(lib, *m.split(".")) + ".olean"

    lock = threading.Lock()
    cond = threading.Condition(lock)
    state: dict[str, str] = {}          # ok | fail | skip
    pending = {m: len(imports[m]) for m in mods}
    ready: list[tuple[int, str]] = []
    running: set[str] = set()
    started = [0]
    t0 = time.time()
    prog = open(os.path.join(out, "progress.log"), "a", encoding="utf-8")

    def note(msg: str) -> None:
        line = "{} {}".format(time.strftime("%H:%M:%S"), msg)
        prog.write(line + "\n")
        prog.flush()
        print(line, flush=True)

    def reusable(m: str) -> bool:
        st = status.get(m)
        return bool(st and st.get("rc") == 0 and st.get("sha") == src_hash[m] and os.path.exists(olean(m))
                    and all(status.get(i, {}).get("built_at", 0) <= st.get("built_at", 0) for i in imports[m]))

    def finish(m: str, result: str) -> None:
        # caller holds the lock
        state[m] = result
        if result == "ok":
            for d in dependents[m]:
                pending[d] -= 1
                if pending[d] == 0 and d not in state:
                    heapq.heappush(ready, (-weight[d], d))
        else:
            for d in down(m):
                if d not in state:
                    state[d] = "skip"
        cond.notify_all()

    # One snapshot of Lake's setup data, read once: the root module's setup lists every external
    # module and every project module with its artifact paths. Per module only `name` changes, so
    # the run does not depend on the reference project after this point.
    with open(os.path.join(ref_ir, "Main.setup.json"), encoding="utf-8") as fh:
        master_raw = fh.read().replace(ref_lib + "/", lib + "/")
    master = json.loads(master_raw)
    assert master.get("name") == "Main" and master.get("isModule") is False, "unexpected reference setup"
    # The tree's own modules at their paths under OUT: a merged or renamed tree has module names the
    # reference build never had. External packages stay as Lake listed them.
    arts = master["importArts"]
    for k in [k for k, v in arts.items() if any(p.startswith(lib + "/") for grp in v for p in grp)]:
        del arts[k]
    for m in mods:
        arts[m] = [[olean(m)]]
    note_opts = json.dumps(master.get("options"))

    def write_setup(m: str) -> str:
        rel = os.path.join(*m.split("."))
        data = dict(master)
        data["name"] = m
        dst = os.path.join(setup_dir, rel + ".setup.json")
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        with open(dst, "w", encoding="utf-8") as fh:
            json.dump(data, fh)
        return dst

    def run(m: str) -> None:
        rel = os.path.join(*m.split("."))
        ol = olean(m)
        os.makedirs(os.path.dirname(ol), exist_ok=True)
        logp = os.path.join(log_dir, m + ".jsonl")
        try:
            setup = write_setup(m)
            cmd = [a.lean, "--tstack=400000", mods[m], "-o", ol, "-i", ol[:-6] + ".ilean", "--setup", setup, "--json"]
            ts = time.time()
            with open(logp, "w", encoding="utf-8") as lf:
                p = subprocess.Popen(cmd, env=env, stdout=lf, stderr=subprocess.STDOUT, start_new_session=True)
                killer = threading.Timer(a.timeout, lambda: os.killpg(p.pid, signal.SIGKILL))
                killer.start()
                _, wstatus, ru = os.wait4(p.pid, 0)
                killer.cancel()
            try:
                os.remove(setup)  # several MB each; only needed while the job runs
            except OSError:
                pass
            rc = os.waitstatus_to_exitcode(wstatus)
            secs = time.time() - ts
            rss = ru.ru_maxrss / (1024 * 1024) if sys.platform == "darwin" else ru.ru_maxrss / 1024
            cpu = ru.ru_utime + ru.ru_stime
            errs = warns = 0
            first_err = ""
            with open(logp, encoding="utf-8", errors="replace") as lf:
                for line in lf:
                    try:
                        msg = json.loads(line)
                    except Exception:  # noqa: BLE001
                        if line.strip():
                            errs += 0
                            first_err = first_err or line.strip()[:300]
                        continue
                    sev = msg.get("severity")
                    if sev == "error":
                        errs += 1
                        first_err = first_err or "{}:{}: {}".format(
                            msg.get("pos", {}).get("line"), msg.get("pos", {}).get("column"),
                            str(msg.get("data", ""))[:300].replace("\n", " "))
                    elif sev == "warning":
                        warns += 1
            ok = rc == 0 and errs == 0 and os.path.exists(ol)
        except Exception as exc:  # noqa: BLE001
            rc, secs, rss, errs, warns, first_err, ok = -1, 0.0, 0.0, 1, 0, "driver error: {}".format(exc), False
            cpu = 0.0
        with lock:
            running.discard(m)
            status[m] = {"rc": rc if ok or rc != 0 else 1, "errors": errs, "warnings": warns, "secs": round(secs, 1),
                         "cpu": round(cpu, 1), "rss_mb": round(rss), "sha": src_hash[m], "built_at": time.time(), "first_error": first_err}
            with open(status_path + ".tmp", "w", encoding="utf-8") as fh:
                json.dump(status, fh)
            os.replace(status_path + ".tmp", status_path)
            finish(m, "ok" if ok else "fail")
            n_ok = sum(1 for v in state.values() if v == "ok")
            n_fail = sum(1 for v in state.values() if v == "fail")
            n_skip = sum(1 for v in state.values() if v == "skip")
            note("ok={} fail={} skipped={} of {} | {} {} {:.0f}s {:.0f}MB warn={}{}".format(
                n_ok, n_fail, n_skip, len(mods), "ok  " if ok else "FAIL", m, secs, rss, warns,
                "" if ok else " :: " + first_err))

    with lock:
        for m in mods:
            if pending[m] == 0:
                heapq.heappush(ready, (-weight[m], m))
    note("start: {} modules, {} workers x {} threads, out={}".format(len(mods), a.workers, a.threads, out))
    note("options from Lake's setup: {}".format(note_opts))

    def worker() -> None:
        while True:
            with lock:
                while True:
                    if len(state) + len(running) >= len(mods) and not ready:
                        return
                    if os.path.exists(os.path.join(out, "STOP")) or (a.limit and started[0] >= a.limit):
                        if not running or True:
                            return
                    if ready:
                        _, m = heapq.heappop(ready)
                        if m in state:
                            continue
                        if reusable(m):
                            finish(m, "ok")
                            continue
                        running.add(m)
                        started[0] += 1
                        break
                    if not running and not ready:
                        return
                    cond.wait(timeout=5)
            run(m)

    threads = [threading.Thread(target=worker, daemon=True) for _ in range(a.workers)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()

    ok = sum(1 for v in state.values() if v == "ok")
    fail = sorted(m for m, v in state.items() if v == "fail")
    skip = sum(1 for v in state.values() if v == "skip")
    todo = len(mods) - len(state)
    cpu_total = sum(v.get("cpu", 0.0) for v in status.values())
    note("END ok={} fail={} skipped={} not_started={} wall={:.0f}s | CPU time of all modules on record {:.0f}s ({:.1f} core-hours)".format(
        ok, len(fail), skip, todo, time.time() - t0, cpu_total, cpu_total / 3600))
    for m in fail[:20]:
        note("  FAILED {} :: {}".format(m, status.get(m, {}).get("first_error", "")))
    return 0 if ok == len(mods) else 1


if __name__ == "__main__":
    sys.exit(main())
