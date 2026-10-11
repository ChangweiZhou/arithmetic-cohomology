# Parshin: Néron–Hodge dyadic bridge

## GitHub delivery

- Base (unmodified): `codex/parshin-ramification` at `c557f3c`.
- Working branch: `codex/parshin-neron-stable-hodge-20261010`.
- Draft PR against Parshin (not main): https://github.com/ChangweiZhou/arithmetic-cohomology/pull/52
- New sources: `RequestProject/Parshin/DoubleConicNeron/IntegralSandwich.lean` and `CokernelTwoTorsion.lean`; aggregator `DoubleConicNeron.lean`.
- Proof documentation: `docs/Parshin/NERON_STABLE_HODGE_DYADIC_BRIDGE_2026-10-10.md`.

## Mathematical results

The attached three-page paper note obtains the true stable Hodge lattice from the Néron invariant-differential lattice via Raynaud/Cais and duality. Actual norm/pullback morphisms of the three elliptic quotients extend by Néron functoriality and satisfy the integral Klein-four sum identity. Thus the image lattice lies between 2Λ and Λ, and its normalized index is in [0,3]. This yields the exact dyadic correction interval for rational double-conic members.

This is a paper-level mathematical closure using **published** geometric theorems as input, not a new Lean proof of those theorems. The accompanying Lean file formalizes only the integral algebraic consequence **conditional on instantiating the actual geometric maps**. It does not identify a fake matrix with the Hodge lattice. The new file is on an isolated draft PR because the local environment has no `lean` or `lake`; a kernel-checked CI receipt does **not** exist.

## Files

- `NERON_STABLE_HODGE_BRIDGE.md` — detailed paper proof, precise hypotheses and references.
- `NERON_STABLE_HODGE_BRIDGE.tex` — LaTeX source compiled with XeLaTeX.
- `NERON_STABLE_HODGE_BRIDGE.pdf` — three-page printable manuscript.
- `IntegralSandwich.lean` — Lean algebraic sandwich theorem and explicit residue-character identity.
- `CokernelTwoTorsion.lean` — Lean implication that the cokernel is annihilated by 2.
- `DoubleConicNeron.lean` — imports for `lake build RequestProject.Parshin.DoubleConicNeron` once a Lean environment is available.
- `check_quotients.py` — SymPy verification of quartic identities, differential pullbacks, determinant, character action, and elliptic invariants.
- `SHA256SUMS` — file hashes.

## Exact check

```
python check_quotients.py
```

Outputs `ALL SYMBOLIC CHECKS PASSED`. The script is **not** a check of Néron models, stable reduction, or Lean compilation.
