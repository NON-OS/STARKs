#!/usr/bin/env python3
# NONOS Operating System (AGPL-3.0-or-later)
"""The benchmark table: prover time and peak resident memory for one transfer
and one attestation proof at 1, 2 and 4 threads, and at 4 threads under 2, 4
and 8 GB address-space limits; proof sizes; clean and incremental build times.

    python3 ci/bench.py --root . [--write README.md] [--quick]

Prints the table as Markdown. With --write, replaces the text between the
README's bench markers. --only NAME runs the provers whose name contains NAME
and skips the builds. --quick skips the 1-thread and limit rows (a smoke run).
A memory limit is RLIMIT_AS on the prover process, which counts reserved as
well as resident pages, so it is stricter than the same physical memory.
"""
import argparse, os, re, resource, subprocess, sys, time

BEGIN, END = "<!-- bench:begin -->", "<!-- bench:end -->"
TRANSFER = "spec/wallet-vectors-not-before/transfer-eth"
PROVERS = {
    "transfer (37 words)": (
        ["nox_prover", "parallel not_before", "nox_bench"],
        [f"{TRANSFER}/request.json", f"{TRANSFER}/seed.json"]),
    "attestation": (["stark_proofs", "parallel fri8", "bench_attest"], []),
    "attestation, format 8": (["air8", "", "bench_attest8"], []),
}


def sh(cmd, root, env=None):
    return subprocess.run(cmd, cwd=root, env=env, capture_output=True, text=True)


def build(root, pkg, feats, binary):
    flags = ["--features", feats] if feats else []
    r = sh(["cargo", "build", "--release", "-q", "-p", pkg, *flags, "--bin", binary], root)
    if r.returncode:
        sys.exit(r.stderr)
    return os.path.join(root, "target", "release", binary)


def run(exe, args, root, threads, limit_gb, out):
    env = dict(os.environ, RAYON_NUM_THREADS=str(threads))
    lim = None if limit_gb is None else limit_gb << 30

    def cap():
        if lim:
            resource.setrlimit(resource.RLIMIT_AS, (lim, lim))

    t = time.time()
    with open(out + ".log", "w+") as log:
        p = subprocess.Popen([exe, *args, *([out] if args else [])], cwd=root, env=env,
                             stdout=log, stderr=subprocess.DEVNULL, preexec_fn=cap)
        _, status, use = os.wait4(p.pid, 0)
        wall = time.time() - t
        log.seek(0)
        m = re.search(r"proved\s+(\d+) bytes", log.read())
    # wait4 gives this one process's own peak resident set, in kB on Linux.
    return {"ok": status == 0 and m is not None, "wall": wall,
            "rss": use.ru_maxrss // 1024, "bytes": int(m.group(1)) if m else 0}


def builds(root):
    """Clean workspace build, then one edit to the engine rebuilt."""
    sh(["cargo", "clean"], root)
    t = time.time()
    sh(["cargo", "build", "--release", "--workspace", "--features", "parallel", "-j4"], root)
    clean = time.time() - t
    os.utime(os.path.join(root, "nonos-stark", "src", "lib.rs"))
    t = time.time()
    sh(["cargo", "build", "--release", "--workspace", "--features", "parallel", "-j4"], root)
    return clean, time.time() - t


def table(root, quick, only=None):
    rows = [(4, None), (2, None)] if quick else \
        [(1, None), (2, None), (4, None), (4, 8), (4, 4), (4, 2)]
    out = os.path.join(root, "target", "bench-proof.json")
    lines = ["| statement | threads | memory limit | prover time | peak RSS | proof size |",
             "|---|---:|---:|---:|---:|---:|"]
    for name, (b, args) in PROVERS.items():
        if only and only not in name:
            continue
        exe = build(root, *b)
        for threads, gb in rows:
            r = run(exe, args, root, threads, gb, out)
            lim = f"{gb} GB" if gb else "none"
            if r["ok"]:
                lines.append(f"| {name} | {threads} | {lim} | {r['wall']:.1f} s | "
                             f"{r['rss']} MB | {r['bytes'] / 1000:.1f} kB |")
            else:
                lines.append(f"| {name} | {threads} | {lim} | fails | | |")
    if not quick and not only:
        clean, incr = builds(root)
        lines += ["", "| build (4 jobs) | time |", "|---|---:|",
                  f"| clean workspace, release | {clean:.0f} s |",
                  f"| incremental, one engine file touched | {incr:.0f} s |"]
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=".")
    ap.add_argument("--write")
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--only", help="run only the provers whose name contains this")
    a = ap.parse_args()
    t = table(os.path.abspath(a.root), a.quick, a.only)
    print(t)
    if a.write:
        s = open(a.write).read()
        if BEGIN not in s or END not in s:
            sys.exit(f"{a.write}: no bench markers")
        head, rest = s.split(BEGIN, 1)
        open(a.write, "w").write(head + BEGIN + "\n" + t + "\n" + END + rest.split(END, 1)[1])


main()
