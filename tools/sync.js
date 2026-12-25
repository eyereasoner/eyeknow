#!/usr/bin/env node
// Fetch the latest Notation3 test suite into .cache/notation3tests, with the
// documents of its repository that tests read, so that a test run needs no
// network: npm run sync
import { execFileSync } from 'node:child_process';
import { cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

const source = 'https://codeberg.org/phochste/notation3tests';
const cache = fileURLToPath(new URL('../.cache/notation3tests/', import.meta.url));
const at = mkdtempSync(join(tmpdir(), 'eyeknow-sync-'));
try {
  const checkout = join(at, 'suite');
  execFileSync('git', ['clone', '--quiet', '--depth', '1', `${source}.git`, checkout], { stdio: 'inherit' });
  const revision = execFileSync('git', ['-C', checkout, 'rev-parse', 'HEAD'], { encoding: 'utf8' }).trim();
  const tests = readdirSync(join(checkout, 'tests'), { recursive: true }).filter((name) => name.endsWith('.n3'));
  if (tests.length < 1000) throw new Error(`only ${tests.length} tests found, so the old ones are kept`);
  const documents = {};
  for (const name of tests) {
    for (const [iri, file] of readFileSync(join(checkout, 'tests', name), 'utf8').matchAll(new RegExp(`${source}/raw/branch/main/([A-Za-z0-9_-]+\\.[a-z0-9]+)`, 'g'))) {
      if (existsSync(join(checkout, file))) documents[iri] = readFileSync(join(checkout, file), 'utf8');
    }
  }
  rmSync(cache, { recursive: true, force: true });
  mkdirSync(cache, { recursive: true });
  cpSync(join(checkout, 'tests'), join(cache, 'tests'), { recursive: true });
  cpSync(join(checkout, 'LICENSE'), join(cache, 'LICENSE'));
  writeFileSync(join(cache, 'documents.json'), `${JSON.stringify(documents, null, 2)}\n`);
  writeFileSync(join(cache, 'upstream.json'), `${JSON.stringify({ source, revision, tests: tests.length }, null, 2)}\n`);
  console.log(`${tests.length} tests of the Notation3 suite, at ${revision}`);
} finally { rmSync(at, { recursive: true, force: true }); }
