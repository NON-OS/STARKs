// NONOS Operating System (AGPL-3.0-or-later)
//
// The wasm T1 prover under Node: checks the batched keccak-f against the
// scalar one, proves the pinned statement once, and exits 1 unless both hold
// and the proof equals spec/t1/proof.bin byte for byte.
//
//   node nox_prove_wasm/js/check.mjs <nox_prove_wasm.wasm>

import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const pinned = readFileSync(join(here, "..", "..", "spec", "t1", "proof.bin"));
const { instance } = await WebAssembly.instantiate(readFileSync(process.argv[2]), {});
const x = instance.exports;
const lanes = x.np_keccak_check(1000) === 1;
console.log(`batched keccak-f equals the scalar one on 1000 batches: ${lanes}`);
const cap = 1 << 17;
const buf = x.np_alloc(cap);
const t = performance.now();
const n = x.np_prove_example(buf, cap);
const s = ((performance.now() - t) / 1000).toFixed(3);
const proof = new Uint8Array(x.memory.buffer, buf, Math.min(n, cap));
const same = n === pinned.length && proof.every((b, j) => b === pinned[j]);
console.log(`wasm T1 prover: ${n} B in ${s} s, equal to spec/t1/proof.bin: ${same}`);
process.exit(same && lanes ? 0 : 1);
