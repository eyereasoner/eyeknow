#!/usr/bin/env node
import { readFileSync, realpathSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import { know, verify } from './src/index.js';

const HELP = `Usage: eyeknow [options] FILE ...
Reads Notation3 facts and rules, and writes what follows, each answer with a checked proof behind it.

  --query FILE   ask the rules { question } => { answer } of FILE;
                 without a question, eyeknow writes what the => rules conclude
  --proof        write the proof instead of the answers
  --check PROOF  check a proof that --proof wrote, against the same files and
                 questions; writes the answers that it proves
  --stats        write counts and times to standard error
  --limit N      stop after N steps (default 50000000)
  --help, --version
`;
const files = [], questions = [], options = {};
const args = process.argv.slice(2);
const fail = (message) => { process.stderr.write(`eyeknow: ${message}\n`); process.exit(1); };
const wanted = (name) => args.shift() ?? fail(`${name} needs a value`);
while (args.length) {
  const arg = args.shift();
  if (arg === '--help') { process.stdout.write(HELP); process.exit(); }
  else if (arg === '--version') { console.log(JSON.parse(readFileSync(new URL('package.json', import.meta.url))).version); process.exit(); }
  else if (arg === '--check') options.check = wanted(arg);
  else if (arg === '--query') questions.push(wanted(arg));
  else if (arg === '--proof' || arg === '--stats') options[arg.slice(2)] = true;
  else if (arg === '--limit') { options.limit = Number(wanted(arg)); if (!(options.limit > 0)) fail('--limit needs a number'); }
  else if (arg.startsWith('-') && arg !== '-') fail(`unknown option ${arg}`);
  else files.push(arg);
}
if (!files.length) { process.stderr.write(HELP); process.exit(1); }
const read = (name, asking) => (name === '-' ? { text: readFileSync(0, 'utf8'), name: 'stdin', asking }
  : { text: readFileSync(name, 'utf8'), name, base: pathToFileURL(realpathSync(name)).href, asking });
try {
  const documents = [...files.map((name) => read(name, false)), ...questions.map((name) => read(name, true))];
  if (options.check) {
    const { text, steps, searches, trusted } = verify(readFileSync(options.check, 'utf8'), documents);
    process.stdout.write(`# The proof checks, in ${steps} steps.\n${trusted ? `# It rests on ${trusted} searches that could not be confirmed to be complete.\n` : searches ? `# Its ${searches} searches missed nothing.\n` : ''}${text}`);
  } else {
    const { text, stats, contradiction } = know(documents, options);
    process.stdout.write(text);
    if (options.stats) process.stderr.write(`${JSON.stringify(stats)}\n`);
    if (contradiction) { process.stderr.write(`eyeknow: the facts contradict a rule that concludes false: ${contradiction}\n`); process.exitCode = 2; }
  }
} catch (error) {
  fail(error instanceof RangeError ? 'the terms or searches are nested too deeply' : error.message);
}
