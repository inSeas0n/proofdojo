#!/usr/bin/env node
/**
 * Zero-dep Headless Chrome CDP Visual & 3-Way Parity QA for ProofDojo v0.4.0 Playground.
 *
 * Verifies `assets/proofdojo_interactive_lab.html` across all 6/6 viewport x theme combinations
 * (1440x900, 768x1024, 390x844 x light, dark):
 *   - 0 px horizontal overflow (scrollWidth <= clientWidth)
 *   - 0 console errors, 0 uncaught page errors, 0 external network requests
 *   - 184/184 3-way Lean x Python x Browser-JS golden-vector parity (r = 1.0, 0 mismatches)
 *   - Interactive tab navigation & clean/buggy mode transitions across Lab 6 (GAR+FY) & Lab 10 (CertKernelMPC)
 *   - Offline `file://` URL smoke test confirming 184/184 parity without any HTTP server
 */
import crypto from 'node:crypto';
import fs from 'node:fs';
import http from 'node:http';
import os from 'node:os';
import path from 'node:path';
import { spawn } from 'node:child_process';
import { fileURLToPath, pathToFileURL } from 'node:url';

process.env.NO_PROXY = '127.0.0.1,localhost';
process.env.no_proxy = '127.0.0.1,localhost';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..');
const HTML_PATH = path.join(REPO_ROOT, 'assets', 'proofdojo_interactive_lab.html');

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
if (!fs.existsSync(HTML_PATH)) {
  console.error('FAIL: Missing HTML at assets/proofdojo_interactive_lab.html');
  process.exit(1);
}

const htmlBytes = fs.readFileSync(HTML_PATH);
const htmlSha256 = crypto.createHash('sha256').update(htmlBytes).digest('hex');

const server = http.createServer((_req, res) => {
  res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
  res.end(htmlBytes);
});

await new Promise((resolve) => server.listen(0, '127.0.0.1', resolve));
const { port } = server.address();
const localUrl = `http://127.0.0.1:${port}/`;
const fileUrl = pathToFileURL(HTML_PATH).href;

const userDataDir = fs.mkdtempSync(path.join(os.tmpdir(), 'proofdojo-v040-cdp-'));
const chrome = spawn(CHROME_BIN, [
  '--headless=new',
  '--disable-gpu',
  '--no-first-run',
  '--no-default-browser-check',
  '--remote-debugging-port=0',
  `--user-data-dir=${userDataDir}`,
  'about:blank',
], { stdio: ['ignore', 'pipe', 'pipe'] });

let wsUrl = null;
const stderrChunks = [];
const wsReady = new Promise((resolve, reject) => {
  const timer = setTimeout(() => reject(new Error('Chrome DevTools WS timeout')), 15000);
  chrome.stderr.on('data', (chunk) => {
    const s = chunk.toString();
    stderrChunks.push(s);
    const m = s.match(/DevTools listening on (ws:\/\/[^\s]+)/);
    if (m) {
      clearTimeout(timer);
      wsUrl = m[1];
      resolve(wsUrl);
    }
  });
  chrome.on('exit', (code) => {
    clearTimeout(timer);
    if (!wsUrl) reject(new Error(`Chrome exited early (${code}): ${stderrChunks.join('')}`));
  });
});

async function runCdp() {
  await wsReady;
  const dbgPort = new URL(wsUrl).port;
  const targets = await (await fetch(`http://127.0.0.1:${dbgPort}/json/list`)).json();
  const pageTarget = targets.find((t) => t.type === 'page');
  if (!pageTarget?.webSocketDebuggerUrl) {
    throw new Error('No page target found');
  }

  const ws = new WebSocket(pageTarget.webSocketDebuggerUrl);
  await new Promise((resolve, reject) => {
    ws.onopen = resolve;
    ws.onerror = reject;
  });

  let nextId = 1;
  const pending = new Map();
  const consoleErrors = [];
  const pageErrors = [];
  const externalReqs = [];

  ws.onmessage = (ev) => {
    const msg = JSON.parse(ev.data);
    if (msg.id && pending.has(msg.id)) {
      const { resolve, reject } = pending.get(msg.id);
      pending.delete(msg.id);
      if (msg.error) reject(new Error(msg.error.message));
      else resolve(msg.result);
    } else if (msg.method === 'Runtime.exceptionThrown') {
      pageErrors.push(msg.params?.exceptionDetails?.text || 'exception');
    } else if (msg.method === 'Log.entryAdded' && msg.params?.entry?.level === 'error') {
      consoleErrors.push(msg.params.entry.text);
    } else if (msg.method === 'Runtime.consoleAPICalled' && msg.params?.type === 'error') {
      consoleErrors.push((msg.params?.args || []).map((a) => a.value || a.description || '').join(' '));
    } else if (msg.method === 'Network.requestWillBeSent') {
      const reqUrl = msg.params?.request?.url || '';
      if (reqUrl.startsWith('http') && !reqUrl.startsWith(`http://127.0.0.1:${port}`)) {
        externalReqs.push(reqUrl);
      }
    }
  };

  const send = (method, params = {}) => new Promise((resolve, reject) => {
    const id = nextId++;
    pending.set(id, { resolve, reject });
    ws.send(JSON.stringify({ id, method, params }));
  });

  await send('Page.enable');
  await send('Runtime.enable');
  await send('Log.enable');
  await send('Network.enable');

  await send('Page.navigate', { url: localUrl });
  await new Promise((r) => setTimeout(r, 500));

  const viewports = [
    { width: 1440, height: 900, label: '1440x900' },
    { width: 768, height: 1024, label: '768x1024' },
    { width: 390, height: 844, label: '390x844' },
  ];
  const viewportResults = [];

  for (const theme of ['light', 'dark']) {
    await send('Runtime.evaluate', {
      expression: `document.documentElement.setAttribute('data-theme', '${theme}')`,
    });
    for (const vp of viewports) {
      await send('Emulation.setDeviceMetricsOverride', {
        width: vp.width,
        height: vp.height,
        deviceScaleFactor: 1,
        mobile: vp.width < 500,
      });
      await new Promise((r) => setTimeout(r, 120));
      const { result } = await send('Runtime.evaluate', {
        returnByValue: true,
        expression: `(() => ({
          theme: document.documentElement.getAttribute('data-theme'),
          scrollWidth: document.documentElement.scrollWidth,
          bodyScrollWidth: document.body.scrollWidth,
          clientWidth: document.documentElement.clientWidth,
          tabCount: document.querySelectorAll('#labTabs .tab').length
        }))()`,
      });
      const v = result.value;
      const overflowPx = Math.max(0, v.scrollWidth - v.clientWidth, v.bodyScrollWidth - v.clientWidth);
      const pass = overflowPx === 0 && v.theme === theme && v.tabCount === 10;
      viewportResults.push({
        theme,
        viewport: vp.label,
        overflowPx,
        tabCount: v.tabCount,
        pass,
      });
      if (!pass) {
        throw new Error(`Viewport/theme check failed at ${theme}/${vp.label}: ${JSON.stringify(v)}`);
      }
    }
  }

  await send('Emulation.setDeviceMetricsOverride', {
    width: 1440,
    height: 900,
    deviceScaleFactor: 1,
    mobile: false,
  });

  const { result: selfTestRes } = await send('Runtime.evaluate', {
    returnByValue: true,
    expression: `(() => {
      const parity = window.__PROOFDOJO_SELF_TEST__();
      document.querySelector('[data-lab="garfy"]').click();
      const garTitle = document.querySelector('#interactivePanel h2')?.textContent || '';
      document.querySelector('[data-lab="certmpc"]').click();
      const mpcTitle = document.querySelector('#interactivePanel h2')?.textContent || '';
      document.querySelector('#btnBuggy').click();
      const buggyText = document.querySelector('#interactivePanel .verdict-title')?.textContent || '';
      document.querySelector('#btnClean').click();
      return { parity, garTitle, mpcTitle, buggyText };
    })()`,
  });

  await send('Page.navigate', { url: fileUrl });
  await new Promise((r) => setTimeout(r, 400));
  const { result: fileRes } = await send('Runtime.evaluate', {
    returnByValue: true,
    expression: `(() => {
      const p = window.__PROOFDOJO_SELF_TEST__();
      return { passed: p.passed, total: p.total, matched: p.matched, pearson_r: p.pearson_r };
    })()`,
  });

  ws.close();

  const parity = selfTestRes.value.parity;
  const ok =
    viewportResults.every((v) => v.pass) &&
    consoleErrors.length === 0 &&
    pageErrors.length === 0 &&
    externalReqs.length === 0 &&
    parity.passed === true &&
    parity.total === 184 &&
    parity.matched === 184 &&
    parity.mismatches === 0 &&
    parity.pearson_r === 1 &&
    fileRes.value.passed === true &&
    fileRes.value.total === 184;

  const summary = {
    schema: 'proofdojo.playground_cdp_qa.v1',
    ok,
    html_sha256: htmlSha256,
    html_bytes: htmlBytes.length,
    viewports_passed: viewportResults.filter((v) => v.pass).length,
    viewports_total: viewportResults.length,
    max_overflow_px: Math.max(...viewportResults.map((v) => v.overflowPx)),
    console_errors: consoleErrors.length,
    console_error_messages: consoleErrors,
    page_errors: pageErrors.length,
    external_requests: externalReqs.length,
    file_url_offline_ok: fileRes.value.passed === true && fileRes.value.total === 184,
    parity,
    lab6_title: selfTestRes.value.garTitle,
    lab10_title: selfTestRes.value.mpcTitle,
    lab10_buggy_banner: selfTestRes.value.buggyText,
    viewports: viewportResults,
  };
  console.log(JSON.stringify(summary, null, 2));
  if (!ok) {
    process.exitCode = 1;
  }
}

try {
  await runCdp();
} finally {
  try { chrome.kill('SIGTERM'); } catch {}
  server.close();
  try { fs.rmSync(userDataDir, { recursive: true, force: true }); } catch {}
}
