// NONOS Operating System (AGPL-3.0-or-later)
//
// The threaded wasm T1 prover in Chromium. A server on 127.0.0.1 gives the
// page the cross-origin isolation shared memory needs; for each thread count
// a fresh page spawns that many workers (js/worker.js) over one shared
// memory, proves the pinned statement, and returns the time and the proof,
// which must equal spec/t1/proof.bin. Nothing leaves the machine.
//
//   node nox_prove_wasm/js/bench-threads.mjs <threaded .wasm> [runs] [threads...]
//
// Build the module with js/build-threads.sh. Needs playwright and Chromium.

import { readFileSync } from "node:fs";
import { createServer } from "node:http";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const require = createRequire(import.meta.url);
const { chromium } = require("playwright");
const here = dirname(fileURLToPath(import.meta.url));
const pinned = readFileSync(join(here, "..", "..", "spec", "t1", "proof.bin"));
const runs = Number(process.argv[3] ?? 3);
const counts = process.argv.slice(4).map(Number);
const files = {
  "/": ["text/html", "<!doctype html><title>T1 prover</title>"],
  "/worker.js": ["text/javascript", readFileSync(join(here, "worker.js"))],
  "/prover.wasm": ["application/wasm", readFileSync(process.argv[2])],
};
const server = createServer((req, res) => {
  const f = files[req.url];
  res.writeHead(f ? 200 : 404, {
    "Content-Type": f ? f[0] : "text/plain",
    "Cross-Origin-Opener-Policy": "same-origin",
    "Cross-Origin-Embedder-Policy": "require-corp",
  });
  res.end(f ? f[1] : "");
}).listen(0, "127.0.0.1");
await new Promise((r) => server.on("listening", r));
const url = `http://127.0.0.1:${server.address().port}/`;

// In the page: one prove on `threads` workers.
const prove = async (threads) => {
  const module = await WebAssembly.compileStreaming(fetch("prover.wasm"));
  const memory = new WebAssembly.Memory({ initial: 512, maximum: 32768, shared: true });
  const spawn = () => new Worker("worker.js");
  const reply = (w) => new Promise((r) => (w.onmessage = ({ data }) => r(data)));
  const main = spawn();
  main.postMessage({ module, memory, role: "prover", threads });
  const { helpers } = await reply(main);
  for (const h of helpers) {
    const w = spawn();
    w.postMessage({ module, memory, role: "helper", ...h });
    await reply(w);
  }
  main.postMessage({ go: true });
  return await reply(main);
};

const browser = await chromium.launch();
let ok = true;
for (const threads of counts.length ? counts : [1, 2, 4]) {
  const times = [];
  for (let i = 0; i < runs; i++) {
    const page = await browser.newPage();
    await page.goto(url);
    const iso = await page.evaluate(() => crossOriginIsolated);
    const out = await page.evaluate(prove, threads);
    await page.close();
    const same = out.proof !== null && out.n === pinned.length && out.proof.every((b, j) => b === pinned[j]);
    if (!iso || !same) {
      console.log(`threads ${threads}: isolated ${iso}, proof ${out.n} B, equal to spec/t1/proof.bin: ${same}`);
      ok = false;
    }
    times.push(out.ms / 1000);
  }
  const t = [...times].sort((a, b) => a - b);
  const q = (f) => t[Math.min(t.length - 1, Math.floor(f * t.length))].toFixed(3);
  console.log(`threads ${threads}: ${runs} proves equal to spec/t1/proof.bin: ${ok}, median ${q(0.5)} s, p90 ${q(0.9)} s`);
}
await browser.close();
server.close();
process.exit(ok ? 0 : 1);
