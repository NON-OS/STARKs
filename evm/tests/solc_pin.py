# NONOS Operating System (AGPL-3.0-or-later)
"""solc 0.8.28, fetched only from binaries.soliditylang.org and run only once its
SHA-256 is the pin of this platform. The binary is kept where py-solc-x looks
(SOLCX_BINARY_PATH, else ~/.solcx), so a compile through py-solc-x finds this
checked file and fetches nothing. The same pins as NON-OS/shielded-pool
contracts/verifier/yul/build.py."""

import hashlib
import os
import platform
import sys
import tempfile
import urllib.request

SOLC = "0.8.28"
PINS = {
    "linux-amd64": "9a0fb7e0db2c0641dbae1c5cc645dc686820c83af516226abb1c0a2f76636f25",
    "macosx-amd64": "81515b0e53deaa266d549545ccaac0a5a96e6d4e8201c77f673b2c710976d9ea",
}
URL = "https://binaries.soliditylang.org/{0}/solc-{0}-v0.8.28+commit.7893614a"


def _name():
    if sys.platform.startswith("linux") and platform.machine() in ("x86_64", "AMD64"):
        return "linux-amd64"
    if sys.platform == "darwin":
        return "macosx-amd64"
    sys.exit(f"no pinned solc {SOLC} for {sys.platform} {platform.machine()}")


def _sha256(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def pinned():
    """The path of the checked solc, fetched first if absent. Exits on any other bytes."""
    name = _name()
    folder = os.environ.get("SOLCX_BINARY_PATH") or os.path.join(os.path.expanduser("~"), ".solcx")
    os.makedirs(folder, exist_ok=True)
    path = os.path.join(folder, f"solc-v{SOLC}")
    if not os.path.exists(path):
        fd, part = tempfile.mkstemp(prefix=f"solc-v{SOLC}.", dir=folder)
        try:
            req = urllib.request.Request(URL.format(name), headers={"User-Agent": "solc_pin.py"})
            with os.fdopen(fd, "wb") as f, urllib.request.urlopen(req, timeout=120) as r:
                f.write(r.read())
            if _sha256(part) != PINS[name]:
                sys.exit(f"solc {SOLC} fetched for {name} is not the pinned binary")
            os.chmod(part, 0o755)
            os.replace(part, path)
        finally:
            if os.path.exists(part):
                os.remove(part)
    if _sha256(path) != PINS[name]:
        sys.exit(f"solc {SOLC} at {path} is not the pinned binary")
    return path
