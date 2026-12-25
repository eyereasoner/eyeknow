// Runs eyeknow outside the page, so that a long search can be stopped.
import { know, verify } from '../src/index.js';

// A document that a rule asks for, with a request that the engine can wait for.
function read(name) {
  const request = new XMLHttpRequest();
  request.open('GET', name, false);
  try { request.send(); } catch { throw new Error('the browser may not read it, or there is no answer'); }
  if (request.status !== 200) throw new Error(`HTTP ${request.status}`);
  return request.responseText;
}

onmessage = ({ data: { action, documents, proof } }) => {
  try {
    postMessage(action === 'check' ? verify(proof, documents, { read }) : know(documents, { proof: action === 'proof', read }));
  } catch (error) {
    postMessage({ error: error instanceof RangeError ? 'the terms or searches are nested too deeply for this browser' : error.message });
  }
};
