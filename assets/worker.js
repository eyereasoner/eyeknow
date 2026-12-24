// Runs eyeknow outside the page, so that a long search can be stopped.
import { know, verify } from '../src/index.js';

onmessage = ({ data: { action, documents, proof } }) => {
  try {
    postMessage(action === 'check' ? verify(proof, documents) : know(documents, { proof: action === 'proof' }));
  } catch (error) {
    postMessage({ error: error instanceof RangeError ? 'the terms or searches are nested too deeply for this browser' : error.message });
  }
};
