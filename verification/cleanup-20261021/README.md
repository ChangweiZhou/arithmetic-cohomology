# Newest-update cleanup, 2026-10-21

Base: `e7d0c51102d8808168bc9e0cffe11f65a76c93c7` on the existing
`codex/iut-consolidated-20261020` branch. No new branch or force update.

This patch changes validation tooling and status documentation only. Every Lean
source, package pin, supplied certificate, and saved compiler log is preserved.
It adds no proof, no axiom, no compiled output, and no external-service request.

## Corrected defects

- Empty/unknown targets, ambiguous worker names, missing worker imports, and
  import cycles fail before compiler startup. Nested comments and multi-module
  import lines are handled by the diagnostic scanner.
- A cache record without its dependency/context key is no longer adopted.
  Reuse additionally binds compiler, toolchain, manifest, and options, and requires
  matching source, output, and clean log hashes. Legacy records remain historical
  evidence but cannot silently become new cache certificates.
- A zero compiler exit with sorry or unexpected printed axioms is not an accepted
  record. Such output is removed, and failure remains visible.
- Saved-record audits use completion timestamps (both historical field names),
  include the conjugacy check, reject empty evidence, and exclude invalid/missing
  or failed source/log pairs from completed-component counts.
- Status text distinguishes sufficient valuation conditions from necessary ones,
  unproved conditions from impossibility, historical closure checks from current
  component checks, and revised drafts from their earlier failed versions.

## Validation and limits

From the repository root:

```
python3 -m unittest discover \
  -s verification/source-faithful-restart/local-continuation-20261020 \
  -p test_validation.py -v
```

Twenty regression tests pass using temporary fixtures and mocked processes.
The exact latest 165-file update was fetched and matched against Git blob hashes.
The 114-worker source graph resolves; the historical 216-file closure has no
identified sorry/admit/axiom/implemented_by or compile-time filesystem/process
commands under the diagnostic scan. Its historical certificate matches 214
current sources, with the two already-documented import-only differences.
Eleven latest local components have exact successful source/log matches and 64
standard-axiom prints. See `VALIDATION.json` and the checked-scope document.

No fresh Lean build or end-to-end compiler integration run was performed during
this cleanup. Existing external artifacts remain outside the checker's fresh
certificate scope. The full saved-record audit correctly remains nonzero: four
current sources lack successful current checks; this partial source snapshot
also lacks seven sources referenced by older records. This is not reported as a
passing whole-repository audit. No compiled artifacts are published.

The rational-to-generic tempered-fibre bridge, coherent endpoint paths, native
comparison and remaining Stage 1 gates remain open. Corollary 3.12 and
unconditional ABC are not established.
