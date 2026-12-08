// NONOS Operating System (AGPL-3.0-or-later)
// Every single-bit flip of a T1 proof through the module T1 export, split
// across workers; the first line says whether the proof itself is accepted,
// and a run where it is not exits 1:
//   node js/flips.mjs <js/nox-verify.mjs> <nox_verify_wasm.wasm> <proof.bin> <words.json> [workers]
import { readFileSync } from "node:fs";
import { Worker, isMainThread, parentPort, workerData } from "node:worker_threads";
const [loader, wasm, proofPath, wordsPath, workersArg] = process.argv.slice(2);
const proof = new Uint8Array(readFileSync(proofPath));
// Read as text: JSON numbers past 2^53 lose precision before BigInt sees them.
const words = readFileSync(wordsPath, "utf8").split("[")[1].split("]")[0].split(",").map((w) => BigInt(w.trim()));
const bits = proof.length * 8;
if (isMainThread) {
  const n = Number(workersArg || 4);
  const { load } = await import(loader);
  const honest = (await load(readFileSync(wasm))).verifyT1(proof, words).ok;
  console.log(`honest: ${honest ? "accepted" : "refused"}`);
  if (!honest) process.exit(1);
  let done = 0, accepted = [], finished = 0;
  for (let w = 0; w < n; w++) {
    const worker = new Worker(new URL(import.meta.url), { argv: process.argv.slice(2), workerData: { w, n } });
    worker.on("message", (m) => {
      done += m.done; accepted.push(...m.accepted);
      if (++finished === n) {
        console.log(`${done} of ${bits} flips verified, ${accepted.length} accepted`);
        if (accepted.length) console.log("ACCEPTED bits:", accepted.slice(0, 20).join(" "));
        if (accepted.length) process.exitCode = 1;
      }
    });
  }
} else {
  const { load } = await import(loader);
  const v = await load(readFileSync(wasm));
  const { w, n } = workerData;
  const out = { done: 0, accepted: [] };
  const p = new Uint8Array(proof);
  for (let b = w; b < bits; b += n) {
    p[b >> 3] ^= 1 << (b & 7);
    if (v.verifyT1(p, words).ok) out.accepted.push(b);
    p[b >> 3] ^= 1 << (b & 7);
    out.done++;
  }
  parentPort.postMessage(out);
}
