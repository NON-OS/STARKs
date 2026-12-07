// NONOS Operating System (AGPL-3.0-or-later)
// Every case of a directory through the module's T1 export, for the
// cross-test of the verifiers (ci/cross_verify.py):
//   node js/verify_dir.mjs <nox_verify_wasm.wasm> <dir>
// For each NAME.bin with NAME.words beside it, in name order: NAME accept, or NAME refuse.

import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";
import { load } from "./nox-verify.mjs";

const [wasm, dir] = process.argv.slice(2);
const v = await load(readFileSync(wasm));
const names = readdirSync(dir).filter((n) => n.endsWith(".bin")).map((n) => n.slice(0, -4)).sort();
for (const n of names) {
  const proof = new Uint8Array(readFileSync(join(dir, `${n}.bin`)));
  const lines = readFileSync(join(dir, `${n}.words`), "utf8").split("\n").filter((l) => l.trim());
  const words = lines.map((l) => BigInt(l.trim()));
  console.log(`${n} ${v.verifyT1(proof, words).ok ? "accept" : "refuse"}`);
}
