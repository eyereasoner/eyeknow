// The playground in a headless Chrome; skipped where there is none.
import test from 'node:test';
import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import { createServer } from 'node:http';
import { mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { extname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('..', import.meta.url));
const chrome = ['google-chrome', 'chromium', 'chromium-browser'].find((name) => spawnSync(name, ['--version']).status === 0);
const skip = !chrome ? 'no Chrome' : typeof WebSocket === 'undefined' ? 'no WebSocket in this Node.js' : false;
const TYPES = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.png': 'image/png', '.n3': 'text/plain' };

test('the playground answers, proves, checks and refuses', { skip, timeout: 60000 }, async () => {
  const server = createServer((request, response) => {
    try {
      const path = new URL(request.url, 'http://x').pathname;
      const body = readFileSync(join(root, path));
      response.writeHead(200, { 'content-type': TYPES[extname(path)] ?? 'text/plain' }).end(body);
    } catch { response.writeHead(404).end(); }
  });
  await new Promise((ready) => { server.listen(0, '127.0.0.1', ready); });
  const profile = mkdtempSync(join(tmpdir(), 'eyeknow-chrome-'));
  const browser = spawn(chrome, ['--headless', '--no-sandbox', '--disable-gpu', '--remote-debugging-port=0', `--user-data-dir=${profile}`, 'about:blank'], { stdio: ['ignore', 'ignore', 'pipe'] });
  let socket;
  try {
    const address = await new Promise((found, fail) => {
      let text = '';
      browser.stderr.on('data', (data) => { text += data; const at = text.match(/listening on (ws:\S+)/); if (at) found(at[1]); });
      browser.on('exit', () => fail(new Error(`Chrome stopped: ${text}`)));
    });
    const [page] = (await (await fetch(`http://${new URL(address).host}/json`)).json()).filter((item) => item.type === 'page');
    socket = new WebSocket(page.webSocketDebuggerUrl);
    await new Promise((ready) => { socket.onopen = ready; });
    const waiting = new Map(), problems = [];
    let last = 0;
    socket.onmessage = ({ data }) => {
      const message = JSON.parse(data);
      if (message.method === 'Runtime.exceptionThrown') problems.push(message.params.exceptionDetails.exception?.description);
      waiting.get(message.id)?.(message.result);
      waiting.delete(message.id);
    };
    const send = (method, params = {}) => new Promise((done) => { waiting.set(++last, done); socket.send(JSON.stringify({ id: last, method, params })); });
    const run = async (expression) => (await send('Runtime.evaluate', { expression, awaitPromise: true, returnByValue: true })).result?.value;
    const status = async (pattern) => {
      let text;
      for (const end = Date.now() + 15000; Date.now() < end;) {
        text = await run('document.getElementById("status")?.textContent');
        if (pattern.test(text)) return text;
        await new Promise((later) => { setTimeout(later, 50); });
      }
      return assert.fail(`the status is ${JSON.stringify(text)}, not ${pattern}`);
    };
    const result = () => run('document.getElementById("result").value');
    const click = (id) => run(`document.getElementById("status").textContent = "", document.getElementById("${id}").click()`);
    const put = (id, value) => run(`{ const field = document.getElementById("${id}"); field.value = ${JSON.stringify(value)}; field.dispatchEvent(new Event("input")); }`);

    await send('Runtime.enable');
    await send('Page.enable');
    await send('Page.navigate', { url: `http://127.0.0.1:${server.address().port}/playground.html` });
    await status(/^2 answers in /);
    assert.match(await result(), /^:risotto :suits :Kim\.$/m);
    assert.equal(await run('document.getElementById("check").disabled'), true);

    assert.equal(await run('document.getElementById("version").textContent'), JSON.parse(readFileSync(join(root, 'package.json'), 'utf8')).version);

    await click('proof');
    await status(/^2 answers in /);
    const proof = await result();
    await click('check');
    await status(/^The proof checks, in 10 steps, for 2 answers\. Its 2 searches missed nothing\.$/);
    await put('result', proof.replaceAll(':risotto', ':lasagne'));
    await click('check');
    await status(/^The proof does not check: /);

    await put('data', '@prefix : <http://e/>. :a :b');
    await click('answers');
    await status(/^Facts and rules:1:\d+: a term expected/);
    assert.equal(await result(), '');
    await put('data', '@prefix : <http://e/>. @prefix log: <http://www.w3.org/2000/10/swap/log#>. {?x log:uri "http://e/a". </README.md> log:content ?t. </none> log:content ?u} => {?x :is ?u}. {</README.md> log:content ?t} => {:it :is :read}.'.replaceAll('</', `<http://127.0.0.1:${server.address().port}/`));
    await put('question', '');
    await click('answers');
    await status(/^1 answer in .*\nNote: cannot read http:.*none: HTTP 404\.$/s);
    await put('data', '@prefix : <http://e/>. :n :is 0. {?x :is ?n. (?n 1) <http://www.w3.org/2000/10/swap/math#sum> ?m} => {?x :is ?m}.');
    await put('question', '');
    await click('answers');
    await status(/^Working/);
    await click('stop');
    await status(/^Stopped\.$/);

    // Every example is there, and answers.
    const names = JSON.parse(await run('JSON.stringify([...document.getElementById("example").options].map((option) => option.value))'));
    assert.deepEqual(names.toSorted(), readdirSync(join(root, 'examples')).filter((name) => /^[^.]+\.n3$/.test(name)).map((name) => name.slice(0, -3)).sort());
    for (const name of names) {
      await run(`{ const field = document.getElementById("example"); document.getElementById("status").textContent = ""; field.value = "${name}"; field.dispatchEvent(new Event("change")); }`);
      await status(/^\d+ answers? in /);
    }
    // A proof too long to show can still be checked.
    await click('proof');
    await status(/Only the start is shown/);
    await click('check');
    await status(/^The proof checks, /);

    // On every screen the fields show all their text, and only the page
    // scrolls; also where the browser cannot size a field by its text.
    const fits = 'document.documentElement.scrollWidth <= innerWidth && [...document.querySelectorAll("textarea")].every((field) => field.scrollHeight <= field.clientHeight && field.scrollWidth <= field.clientWidth)';
    for (const old of [false, true]) {
      if (old) await send('Page.addScriptToEvaluateOnNewDocument', { source: 'CSS.supports = () => false' });
      for (const [name, width, height] of [['wide', 1280, 900], ['phone', 390, 800], ['small', 320, 568], ['landscape', 844, 390]]) {
        const mobile = name !== 'wide', where = `${name}${old ? ', without field-sizing' : ''}`;
        await send('Emulation.setDeviceMetricsOverride', { width, height, deviceScaleFactor: 1, mobile });
        await send('Emulation.setTouchEmulationEnabled', { enabled: mobile });
        await send('Page.navigate', { url: `http://127.0.0.1:${server.address().port}/playground.html?${name}${old}` });
        await status(/^2 answers in /);
        assert.ok(await run(fits), `${where}: a field or the page is cut off`);
        const shot = async (part) => { if (process.env.SCREENSHOTS && !old) writeFileSync(join(process.env.SCREENSHOTS, `${name}-${part}.png`), Buffer.from((await send('Page.captureScreenshot')).data, 'base64')); };
        await shot('start');
        await click('proof');
        await status(/^2 answers in /);
        assert.ok(await run(fits), `${where}: the proof is cut off`);
        const [bar, top] = JSON.parse(await run('JSON.stringify([document.querySelector(".bar").getBoundingClientRect().bottom, document.getElementById("result").getBoundingClientRect().top])'));
        assert.ok(top >= bar && top < height, `${where}: the proof is not in view`);
        await run('scrollTo(0, document.documentElement.scrollHeight)');
        assert.ok(await run('document.querySelector(".bar").getBoundingClientRect().top >= 0'), `${where}: the buttons are out of view`);
        await click('check');
        await status(/^The proof checks, /);
        if (mobile) {
          assert.ok(await run('[...document.querySelectorAll("textarea")].every((field) => parseFloat(getComputedStyle(field).fontSize) >= 16)'), `${where}: a phone would zoom in`);
          assert.ok(await run('[...document.querySelectorAll("button, select")].every((item) => item.offsetHeight >= 44 && item.scrollWidth <= item.clientWidth + 1)'), `${where}: a button is too small`);
        }
        await shot('end');
        await put('data', '# line\n'.repeat(200));
        assert.ok(await run(fits), `${where}: typed text is cut off`);
      }
    }
    assert.deepEqual(problems, []);
  } finally {
    socket?.close();
    const gone = new Promise((done) => { browser.on('exit', done); });
    browser.kill();
    await gone;
    server.close();
    rmSync(profile, { recursive: true, force: true, maxRetries: 5 });
  }
});
