#!/usr/bin/env node
/**
 * Zero-dep Headless Chrome CDP QA for ProofDojo v1.0.0 14-Lab Live-.wasm Zero-CDN Playground.
 *
 * Audits `assets/proofdojo_interactive_lab.html` across 6 viewport x theme combinations:
 *   (1440x900, 1024x768, 390x844) x (light, dark)
 * Verifies:
 *   - 0 external http(s):// URLs inside HTML
 *   - 0 px horizontal overflow (scrollWidth <= clientWidth)
 *   - 0 console errors, 0 uncaught page errors, 0 external network requests
 *   - 14/14 interactive lab tabs rendered & clickable + Clean/Buggy toggle + Tab 14 Counterexample-Before-Proof DOM flow
 *   - Live headless Chrome V8 `await window.proofdojoWasmAudit()` executing embedded Rust `.wasm`
 *
 * Usage:
 *   node scripts/qa_workbench_cdp.mjs           # Run QA and write artifacts/chrome_qa_receipt.json
 *   node scripts/qa_workbench_cdp.mjs --check   # Read-only QA verifying match against receipt
 *   node scripts/qa_workbench_cdp.mjs --no-write # Read-only QA printing JSON without writing
 */
import crypto from 'node:crypto';
import fs from 'node:fs';
import http from 'node:http';
import os from 'node:os';
import path from 'node:path';
import { spawn } from 'node:child_process';
import { fileURLToPath } from 'node:url';

process.env.NO_PROXY = '127.0.0.1,localhost';
process.env.no_proxy = '127.0.0.1,localhost';

const args = new Set(process.argv.slice(2));
const checkMode = args.has('--check');
const noWriteMode = checkMode || args.has('--no-write');

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..');
const HTML_PATH = path.join(REPO_ROOT, 'assets', 'proofdojo_interactive_lab.html');
const RECEIPT_PATH = path.join(REPO_ROOT, 'artifacts', 'chrome_qa_receipt.json');

const CHROME_CANDIDATES = [
  path.join(process.env.ProgramFiles || 'C:\\Program Files', 'Google\\Chrome\\Application\\chrome.exe'),
  path.join(process.env['ProgramFiles(x86)'] || 'C:\\Program Files (x86)', 'Google\\Chrome\\Application\\chrome.exe'),
  path.join(process.env['ProgramFiles(x86)'] || 'C:\\Program Files (x86)', 'Microsoft\\Edge\\Application\\msedge.exe'),
];
const CHROME_BIN = CHROME_CANDIDATES.find((p) => fs.existsSync(p));
if (!CHROME_BIN) {
  console.error('FAIL: Chrome/Edge binary not found');
  process.exit(1);
}

const htmlText = fs.readFileSync(HTML_PATH, 'utf8');
if (/https?:\/\//i.test(htmlText)) {
  console.error('FAIL: external http(s):// URL found in HTML');
  process.exit(1);
}
const htmlBytes = Buffer.from(htmlText, 'utf8');
const htmlSha256 = crypto.createHash('sha256').update(htmlBytes).digest('hex');

const server = http.createServer((_req, res) => {
  res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
  res.end(htmlBytes);
});
await new Promise((resolve) => server.listen(0, '127.0.0.1', resolve));
const { port } = server.address();
const localUrl = `http://127.0.0.1:${port}/`;

const userDataDir = fs.mkdtempSync(path.join(os.tmpdir(), 'proofdojo-v100-cdp-'));
const chrome = spawn(CHROME_BIN, [
  '--headless=new',
  '--disable-gpu',
  '--no-first-run',
  '--no-default-browser-check',
  '--remote-debugging-port=0',
  `--user-data-dir=${userDataDir}`,
  'about:blank',
], { stdio: ['ignore', 'pipe', 'pipe'] });

const wsUrl = await new Promise((resolve, reject) => {
  const timer = setTimeout(() => reject(new Error('Chrome DevTools WS timeout')), 20000);
  chrome.stderr.on('data', (chunk) => {
    const m = chunk.toString().match(/DevTools listening on (ws:\/\/[^\s]+)/);
    if (m) {
      clearTimeout(timer);
      resolve(m[1]);
    }
  });
  chrome.on('exit', (code) => {
    clearTimeout(timer);
    reject(new Error(`Chrome exited early: ${code}`));
  });
});

const dbgPort = new URL(wsUrl).port;
const targets = await (await fetch(`http://127.0.0.1:${dbgPort}/json/list`)).json();
const pageTarget = targets.find((t) => t.type === 'page') || targets[0];
const ws = new WebSocket(pageTarget.webSocketDebuggerUrl);
await new Promise((resolve, reject) => {
  ws.addEventListener('open', resolve);
  ws.addEventListener('error', reject);
});

let msgId = 0;
const pending = new Map();
const consoleErrors = [];
const pageErrors = [];
const externalRequests = [];

ws.addEventListener('message', (ev) => {
  const data = JSON.parse(String(ev.data));
  if (data.id && pending.has(data.id)) {
    const { resolve, reject } = pending.get(data.id);
    pending.delete(data.id);
    if (data.error) reject(new Error(JSON.stringify(data.error)));
    else resolve(data.result);
    return;
  }
  if (data.method === 'Runtime.consoleAPICalled' && data.params?.type === 'error') {
    consoleErrors.push(JSON.stringify(data.params.args));
  }
  if (data.method === 'Runtime.exceptionThrown') {
    pageErrors.push(JSON.stringify(data.params.exceptionDetails));
  }
  if (data.method === 'Network.requestWillBeSent') {
    const url = String(data.params?.request?.url || '');
    if (!url.startsWith(localUrl) && !url.startsWith('data:') && !url.startsWith('about:')) {
      externalRequests.push(url);
    }
  }
});

function send(method, params = {}) {
  const id = ++msgId;
  ws.send(JSON.stringify({ id, method, params }));
  return new Promise((resolve, reject) => {
    pending.set(id, { resolve, reject });
  });
}

async function evalJs(expression, awaitPromise = false) {
  const res = await send('Runtime.evaluate', { expression, returnByValue: true, awaitPromise });
  if (res.exceptionDetails) {
    throw new Error(`JS exception: ${JSON.stringify(res.exceptionDetails)}`);
  }
  return res.result?.value;
}

const VIEWPORTS = [
  { name: 'desktop', width: 1440, height: 900 },
  { name: 'tablet', width: 1024, height: 768 },
  { name: 'mobile', width: 390, height: 844 },
];
const THEMES = ['light', 'dark'];

const checks = [];
let interactiveOk = false;
let wasmAudit = null;

try {
  await send('Page.enable');
  await send('Runtime.enable');
  await send('Network.enable');

  const loadDone = new Promise((resolve) => {
    const handler = (ev) => {
      const d = JSON.parse(String(ev.data));
      if (d.method === 'Page.loadEventFired') {
        ws.removeEventListener('message', handler);
        resolve();
      }
    };
    ws.addEventListener('message', handler);
  });
  await send('Page.navigate', { url: localUrl });
  await loadDone;

  // Execute live embedded Rust .wasm audit inside Chrome V8
  wasmAudit = await evalJs('window.proofdojoWasmAudit()', true);

  // Verify 14/14 tabs + Clean/Buggy toggle + Tab 14 Counterexample-Before-Proof 0 -> 15 UI flow
  interactiveOk = await evalJs(`(() => {
    const tabs = document.querySelectorAll('#labTabs button');
    if (tabs.length !== 14) return false;
    for (let i = 0; i < tabs.length; i++) {
      tabs[i].click();
    }
    const btnBuggy = document.getElementById('btnBuggy');
    const btnClean = document.getElementById('btnClean');
    if (!btnBuggy || !btnClean) return false;
    btnBuggy.click();
    btnClean.click();
    // Tab 14 is now active: attempt Proof Unlock BEFORE counterexample -> Credit: 0
    const unlockBtn1 = document.getElementById('pkProofUnlock');
    if (!unlockBtn1) return false;
    unlockBtn1.click();
    const badgeBefore = document.getElementById('pkCreditBadge')?.textContent || '';
    if (!badgeBefore.includes('Credit: 0')) return false;
    // Trigger Malleable S+L counterexample -> Clean Repair -> Proof Unlock -> Credit: 15
    document.getElementById('pkCeMal')?.click();
    document.getElementById('pkCleanRepair')?.click();
    document.getElementById('pkProofUnlock')?.click();
    const badgeAfter = document.getElementById('pkCreditBadge')?.textContent || '';
    return badgeAfter.includes('Credit: 15');
  })()`);

  for (const vp of VIEWPORTS) {
    await send('Emulation.setDeviceMetricsOverride', {
      width: vp.width,
      height: vp.height,
      deviceScaleFactor: 1,
      mobile: vp.width < 500,
    });
    for (const theme of THEMES) {
      await evalJs(`document.documentElement.setAttribute('data-theme', '${theme}')`);
      const metrics = await evalJs(`(() => ({
        scrollWidth: document.documentElement.scrollWidth,
        clientWidth: document.documentElement.clientWidth,
        overflowPx: Math.max(0, document.documentElement.scrollWidth - document.documentElement.clientWidth),
        labTabCount: document.querySelectorAll('#labTabs button').length,
        theme: document.documentElement.getAttribute('data-theme')
      }))()`);
      checks.push({
        viewport: `${vp.width}x${vp.height}`,
        theme,
        scroll_width: metrics.scrollWidth,
        client_width: metrics.clientWidth,
        overflow_px: metrics.overflowPx,
        lab_tab_count: metrics.labTabCount,
        passed: metrics.overflowPx === 0 && metrics.labTabCount === 14 && metrics.theme === theme,
      });
    }
  }
} finally {
  ws.close();
  const exited = new Promise((resolve) => chrome.once('exit', resolve));
  chrome.kill();
  await Promise.race([exited, new Promise((resolve) => setTimeout(resolve, 2000))]);
  server.close();
  try {
    fs.rmSync(userDataDir, { recursive: true, force: true, maxRetries: 5, retryDelay: 150 });
  } catch {
    // Ignore transient Windows Chrome profile lock on exit
  }
}

const allMatrixPassed = checks.length === 6 && checks.every((c) => c.passed);
const wasmOk = Boolean(wasmAudit && wasmAudit.wasm_live_verified && wasmAudit.all_passed);
const allPassed =
  allMatrixPassed &&
  consoleErrors.length === 0 &&
  pageErrors.length === 0 &&
  externalRequests.length === 0 &&
  interactiveOk &&
  wasmOk;

const receipt = {
  schema: 'proofdojo_chrome_cdp_qa.v2',
  version: '1.0.0',
  passed: allPassed,
  html_path: 'assets/proofdojo_interactive_lab.html',
  html_sha256: htmlSha256,
  html_bytes: htmlBytes.length,
  external_http_urls: 0,
  matrix: `${checks.filter((c) => c.passed).length}/${checks.length}`,
  console_errors: consoleErrors.length,
  page_errors: pageErrors.length,
  external_network_requests: externalRequests.length,
  interactive_dom_verified: interactiveOk,
  wasm_live_verified: wasmOk,
  wasm_audit: wasmAudit,
  checks,
};

const serialized = JSON.stringify(receipt, null, 2) + '\n';
if (checkMode) {
  if (!fs.existsSync(RECEIPT_PATH)) {
    console.error('FAIL: missing artifacts/chrome_qa_receipt.json');
    process.exit(1);
  }
  const disk = fs.readFileSync(RECEIPT_PATH, 'utf8');
  if (disk !== serialized) {
    console.error('FAIL: chrome_qa_receipt.json drift detected');
    process.exit(1);
  }
} else if (!noWriteMode) {
  fs.writeFileSync(RECEIPT_PATH, serialized, 'utf8');
}

process.stdout.write(serialized);
if (!allPassed) {
  process.exit(1);
}
