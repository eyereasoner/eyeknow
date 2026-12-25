#!/usr/bin/env node
// Score eyeknow on the Notation3 test suite of Patrick Hochstenbach,
// https://codeberg.org/phochste/notation3tests
//
//     node tools/notation3tests.js [-v] [NAME ...]    only paths with a NAME in them
//
// A file says :test :contains :NAME, and then :result :has :NAME or :test :is
// true when what it tests holds. That must be so for a success-* test, and not
// for a fail-* one; a crash-* test must stop, or conclude nothing. The proof of
// what a file concludes must also check when it is written and read back.
// npm run sync fetches the suite.
import { existsSync, readFileSync, readdirSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { Worker, isMainThread, parentPort, workerData } from 'node:worker_threads';

const cache = fileURLToPath(new URL('../.cache/notation3tests/', import.meta.url));
const TIMEOUT = 10_000;

if (!isMainThread) {
  const { know, verify } = await import('../src/index.js');
  const saved = JSON.parse(readFileSync(`${workerData}documents.json`, 'utf8'));
  // The documents on the Web that tests read, as they were saved with the suite.
  const read = (name) => saved[name] ?? (() => { throw new Error('it is not in the suite'); })();
  parentPort.on('message', (file) => {
    try {
      const documents = [{ text: readFileSync(`${workerData}tests/${file}`, 'utf8'), name: file, base: `file://${workerData}tests/${file}` }];
      const { text, answers, contradiction } = know(documents, { read });
      if (!contradiction) {
        const plain = (lines) => lines.map((line) => line.replace(/_:[bg]\d+|\?[ev]_?\d+/g, '_')).sort().join('');
        if (plain(verify(know(documents, { read, proof: true }).text, documents, { read }).answers) !== plain(answers)) throw new Error('the saved proof has other answers');
      }
      parentPort.postMessage({ text, error: contradiction && 'contradiction' });
    } catch (error) { parentPort.postMessage({ error: String(error.message) }); }
  });
} else {
  if (!existsSync(cache)) { console.error('The suite is not here yet: npm run sync'); process.exit(1); }
  const args = process.argv.slice(2), verbose = args.includes('-v'), only = args.filter((arg) => arg !== '-v');
  const files = readdirSync(`${cache}tests`, { recursive: true }).filter((name) => name.endsWith('.n3') && (!only.length || only.some((part) => name.includes(part)))).sort();
  const lines = [];
  let next = 0, good = 0;
  const verdict = (file, { text = '', error }) => {
    const [kind] = file.split('/').at(-1).replace('sucess', 'success').split('-');
    const contains = /^:test :contains /m.test(text), holds = /^(:result :has |:test :is true)/m.test(text);
    if (kind === 'crash') return error ? !/proof/.test(error) : !contains;
    return !error && contains && holds === (kind === 'success');
  };
  await Promise.all([1, 2].map(async () => {
    let worker;
    while (next < files.length) {
      const file = files[next++];
      worker ??= new Worker(new URL(import.meta.url), { workerData: cache, resourceLimits: { maxOldGenerationSizeMb: 512 } });
      const result = await new Promise((done) => {
        const lost = (error) => { worker.terminate(); worker = null; done({ error }); };
        const timer = setTimeout(() => lost('too slow'), TIMEOUT), failed = (error) => { clearTimeout(timer); lost(error.message); };
        worker.once('error', failed);
        worker.once('message', (value) => { clearTimeout(timer); worker.off('error', failed); done(value); });
        worker.postMessage(file);
      });
      const passed = verdict(file, result);
      if (passed) good++;
      if (!passed || verbose) lines.push(`${passed ? 'ok    ' : 'FAILED'} ${file}  ${(result.error ?? result.text).replaceAll('\n', ' ').slice(0, 200)}`);
    }
    await worker?.terminate();
  }));
  for (const line of lines.sort()) console.log(line);
  console.log(`${good}/${files.length} tests of the Notation3 suite pass`);
  process.exitCode = good === files.length ? 0 : 1;
}
