// NONOS Operating System (AGPL-3.0-or-later)
//
// The page prover (prover.js and prover-worker.js) in Chromium, served from
// 127.0.0.1 under the Pixel 7 emulation and a 4x CPU throttle of the page
// thread, twice: without cross-origin isolation headers, where it must run
// the one thread build although the threaded one is offered, and with COOP
// and COEP, where it must run the threaded build. Each pass exits 1 unless:
//   - the pinned statement and the spec/t1-user witness prove to their
//     pinned bytes, with the stages loading, ready, proving, done;
//   - each invalid witness is refused with the code its file name carries;
//   - the page thread never stalls 200 ms or more while a proof runs;
//   - cancel() rejects the running proof at once, and the next proof
//     equals the pin.
//
//   node nox_prove_wasm/js/worker-check.mjs <one thread .wasm> [threaded .wasm]

import { readFileSync, readdirSync } from "node:fs";
import { createServer } from "node:http";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const require = createRequire(import.meta.url);
const { chromium, devices } = require("playwright");
const here = dirname(fileURLToPath(import.meta.url));
const user = join(here, "..", "..", "spec", "t1-user");
const files = {
  "/": ["text/html", "<!doctype html><title>prover</title>"],
  "/prover.js": ["text/javascript", readFileSync(join(here, "prover.js"))],
  "/prover-worker.js": ["text/javascript", readFileSync(join(here, "prover-worker.js"))],
  "/worker.js": ["text/javascript", readFileSync(join(here, "worker.js"))],
};
const isolate = { "Cross-Origin-Opener-Policy": "same-origin", "Cross-Origin-Embedder-Policy": "require-corp" };
// Every response of a pass carries the headers, workers included: a worker
// script without COEP is refused inside an isolated page.
let headers = {};
const server = createServer((req, res) => {
  const f = files[req.url];
  res.writeHead(f ? 200 : 404, { "Content-Type": f ? f[0] : "text/plain", ...headers });
  res.end(f ? f[1] : "");
}).listen(0, "127.0.0.1");
await new Promise((r) => server.on("listening", r));
const origin = `http://127.0.0.1:${server.address().port}`;

const arr = (p) => Array.from(readFileSync(p));
const input = {
  wasm: arr(process.argv[2]),
  threaded: process.argv[3] ? arr(process.argv[3]) : null,
  t1: arr(join(here, "..", "..", "spec", "t1", "proof.bin")),
  user: arr(join(user, "proof.bin")),
  npw: arr(join(user, "witness.npw")),
  invalid: readdirSync(join(user, "invalid")).map((f) => [Number(f.split("-")[0]), f, arr(join(user, "invalid", f))]),
};

// In the page: both proofs with a heartbeat, the refusals, then a cancel.
const PAGE = async (i) => {
  const { Prover } = await import("/prover.js");
  const stages = [], percents = [];
  const note = (s, d) => (s === "phase" ? percents.push(d.percent) : stages.push(s));
  const opts = i.threaded ? { threaded: new Uint8Array(i.threaded).buffer, helper: "/worker.js", threads: 4 } : {};
  const p = new Prover(new Uint8Array(i.wasm).buffer, "/prover-worker.js", note, opts);
  const eq = (a, b) => a.length === b.length && a.every((v, j) => v === b[j]);
  let last = performance.now(), gap = 0;
  const beat = setInterval(() => { const t = performance.now(); gap = Math.max(gap, t - last); last = t; }, 16);
  const t1 = eq(await p.proveExample(), i.t1);
  const user = eq(await p.proveWitness(new Uint8Array(i.npw), new TextEncoder().encode("t1 user golden vector")), i.user);
  clearInterval(beat);
  const order = stages.join(",");
  const progress = percents.join(",");
  const threads = p.threads;
  const refused = [];
  for (const [code, name, npw] of i.invalid) {
    const got = await p.proveWitness(new Uint8Array(npw)).then(() => 0, (e) => e.code);
    refused.push([name, code, got]);
  }
  const running = p.proveExample();
  await new Promise((ok) => setTimeout(ok, 800));
  const t0 = performance.now(), mark = stages.length;
  p.cancel();
  const why = await running.then(() => "finished", (e) => e.message);
  const cancelMs = performance.now() - t0;
  const after = eq(await p.proveExample(), i.t1);
  const tail = stages.slice(mark).join(",");
  // A long grace on an isolated page: the prover stops at the next phase
  // end with its buffers cleared, and the same Worker proves next.
  let cleared = "no flag";
  if (globalThis.crossOriginIsolated) {
    const s2 = [];
    const q = new Prover(new Uint8Array(i.wasm).buffer, "/prover-worker.js", (s) => s !== "phase" && s2.push(s), { grace: 60000 });
    const run = q.proveExample();
    await new Promise((ok) => setTimeout(ok, 800));
    q.cancel();
    await run.catch(() => 0);
    while (!s2.includes("cleared") && !s2.includes("terminated")) await new Promise((ok) => setTimeout(ok, 50));
    const again = eq(await q.proveExample(), i.t1);
    cleared = `${s2.join(",")} ${again}`;
  }
  return { threads, t1, user, order, progress, gap, refused, why, cancelMs, after, tail, cleared };
};

const browser = await chromium.launch();
let all = true;
for (const iso of input.threaded ? [false, true] : [false]) {
  const ctx = await browser.newContext({ ...devices["Pixel 7"] });
  const page = await ctx.newPage();
  headers = iso ? isolate : {};
  await page.goto(`${origin}/`);
  await (await ctx.newCDPSession(page)).send("Emulation.setCPUThrottlingRate", { rate: 4 });
  const r = await page.evaluate(PAGE, input);
  await ctx.close();
  const checks = [
    [`threads ${r.threads}`, iso ? r.threads > 1 : r.threads === 1],
    [`pinned t1 proof`, r.t1],
    [`spec/t1-user proof`, r.user],
    [`stages ${r.order}`, r.order === "loading,ready,proving,done,proving,done"],
    [`progress ${r.progress}`, r.progress === "29,35,53,72,99,100,29,35,53,72,99,100"],
    [`page thread longest stall ${r.gap.toFixed(0)} ms`, r.gap < 200],
    ...r.refused.map(([n, c, g]) => [`${n} refused with ${g}`, c === g]),
    [`cancel: ${r.why} after ${r.cancelMs.toFixed(0)} ms`, r.why === "cancelled" && r.cancelMs < 100],
    [`after cancel the pinned t1 proof, stages ${r.tail}`, r.after && r.tail === (iso
      ? "cancelled,cleared,proving,done" : "cancelled,terminated,loading,ready,proving,done")],
    [`cancel with a long grace: ${r.cleared}`, iso ? r.cleared === "loading,ready,proving,cancelled,cleared,proving,done true" : true],
  ];
  console.log(iso ? "with COOP and COEP:" : "without isolation headers:");
  for (const [what, ok] of checks) console.log(`  ${ok ? "ok  " : "FAIL"} ${what}`);
  all &&= checks.every((c) => c[1]);
}
await browser.close();
server.close();
process.exit(all ? 0 : 1);
