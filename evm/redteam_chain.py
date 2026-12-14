# NONOS Operating System (AGPL-3.0-or-later)
"""Forged transfer proofs against the T1 verifier on a local anvil chain: the
entry (vyper/t1_entry.vy) in front of the Yul verifier and its parts is
deployed, the pinned proof (spec/t1) is sent as a transaction and passes,
then each forgery is sent the same way and must revert.

    python3 evm/redteam_chain.py [--anvil PATH] [--forged N]

anvil is started on 127.0.0.1 with its own unlocked development accounts
and stopped at the end: nothing reaches any other chain. Exits 1 if any
forgery is accepted."""
import argparse
import json
import os
import random
import subprocess
import sys
import time
import urllib.request

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "tests"))
import solcx  # noqa: E402
import solc_pin  # noqa: E402
from eth_abi import encode  # noqa: E402
from eth_utils import keccak  # noqa: E402
from evm import RUNS, SHARED, SOLC, X, YUL_PARTS  # noqa: E402
from t1shape import WORDS  # noqa: E402

ROOT = os.path.dirname(os.path.abspath(__file__))
SPEC = os.path.join(ROOT, "..", "spec", X.lower())
PORT = 8546
URL = f"http://127.0.0.1:{PORT}"


def rpc(method, *params):
    req = urllib.request.Request(URL, json.dumps({"jsonrpc": "2.0", "id": 1, "method": method,
                                                  "params": list(params)}).encode(),
                                 {"Content-Type": "application/json"})
    out = json.load(urllib.request.urlopen(req))
    if "error" in out:
        raise RuntimeError(out["error"])
    return out["result"]


def send(sender, data, to=None):
    tx = {"from": sender, "data": "0x" + data.hex(), "gas": hex(29_000_000)}
    if to:
        tx["to"] = to
    h = rpc("eth_sendTransaction", tx)
    while True:
        r = rpc("eth_getTransactionReceipt", h)
        if r:
            return r
        time.sleep(0.005)


def creation(path, name, via_ir, optimize):
    extra = {"optimize": True, "optimize_runs": RUNS} if optimize else {}
    out = solcx.compile_files([os.path.join(ROOT, path)], output_values=["bin"], solc_version=SOLC,
                              via_ir=via_ir, base_path=ROOT, allow_paths=[ROOT], **extra)
    return bytes.fromhex(out[next(k for k in out if k.endswith(":" + name))]["bin"])


def deploy(sender, code):
    r = send(sender, code)
    assert int(r["status"], 16) == 1, "deployment"
    return r["contractAddress"]


def main():
    global SPEC
    a = argparse.ArgumentParser()
    a.add_argument("--anvil", default="anvil")
    a.add_argument("--forged", type=int, default=200)
    a.add_argument("--spec", default=SPEC, help="a statement directory: proof.bin and words.json")
    args = a.parse_args()
    SPEC = args.spec
    node = subprocess.Popen([args.anvil, "--port", str(PORT), "--silent", "--code-size-limit", "24576"],
                            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        for _ in range(100):
            try:
                rpc("eth_chainId")
                break
            except OSError:
                time.sleep(0.1)
        chain = int(rpc("eth_chainId"), 16)
        sender = rpc("eth_accounts")[0]
        print(f"local anvil at {URL}, chain id {chain}")
        solc_pin.pinned()
        made = {n: deploy(sender, creation(f"src/{n}.sol", n, ir, opt)) for n, ir, opt in YUL_PARTS if n not in SHARED}
        parts = [made[SHARED.get(n, n)] for n, _, _ in YUL_PARTS]
        vcode = creation(f"src/{X}VerifierYul.sol", f"{X}VerifierYul", True, True)
        verifier = deploy(sender, vcode + encode([f"address[{len(parts)}]"], [parts]))
        entry_code = bytes.fromhex(subprocess.check_output(
            [sys.executable, "-m", "vyper", "-f", "bytecode", os.path.join(ROOT, "vyper", f"{X.lower()}_entry.vy")],
            text=True).strip()[2:])
        entry = deploy(sender, entry_code + encode(["address", f"address[{len(parts)}]"], [verifier, parts]))
        deployed = f"deployed: {len(set(parts))} parts, the verifier {verifier}, the entry {entry}"

        proof = open(os.path.join(SPEC, "proof.bin"), "rb").read()
        words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
        sel = keccak(f"verify(bytes,uint256[{WORDS}])".encode())[:4]
        call = lambda p: sel + encode(["bytes", f"uint256[{WORDS}]"], [p, words])
        r = send(sender, call(proof), entry)
        ok = int(r["status"], 16) == 1
        print(f"honest: {'accepted' if ok else 'refused'}")
        print(deployed)
        print(f"valid proof: {'PASSED' if ok else 'REVERTED'}, transaction gas {int(r['gasUsed'], 16):,}, "
              f"{len(proof):,} bytes")
        if not ok:
            return 1

        rng = random.Random(2026)
        forged = []
        while len(forged) < args.forged:
            b = bytearray(proof)
            kind = rng.randrange(4)
            if kind == 0:
                i = rng.randrange(8 * len(b))
                b[i // 8] ^= 1 << (i % 8)
                forged.append(("bit flip", bytes(b)))
            elif kind == 1:
                forged.append(("truncated", bytes(b[:rng.randrange(len(b))])))
            elif kind == 2:
                i = rng.randrange(len(b))
                b[i] ^= rng.randrange(1, 256)
                forged.append(("byte replaced", bytes(b)))
            else:
                i, j = sorted(rng.sample(range(len(b) - 8), 2))
                b[i:i + 8], b[j:j + 8] = b[j:j + 8], b[i:i + 8]
                forged.append(("words swapped", bytes(b)))
            # A forgery is never the valid proof itself: a swap of two equal
            # words leaves it whole, and is drawn again.
            if forged[-1][1] == proof:
                forged.pop()
        assert all(p != proof for _, p in forged)
        reverted, accepted, start = 0, 0, time.time()
        for n, (kind, p) in enumerate(forged, 1):
            r = send(sender, call(p), entry)
            if int(r["status"], 16) == 1:
                accepted += 1
                print(f"\nACCEPTED: forgery {n} ({kind})")
            else:
                reverted += 1
            print(f"\rforged {n} / accepted {accepted} / reverted {reverted} / "
                  f"{n / (time.time() - start):.1f} per s", end="", flush=True)
        print(f"\ntotal: {len(forged)} forged transactions, {reverted} reverted, {accepted} accepted")
        return 1 if accepted else 0
    finally:
        node.terminate()


if __name__ == "__main__":
    sys.exit(main())
