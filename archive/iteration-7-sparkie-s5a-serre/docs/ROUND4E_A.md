# Round 4E-A: checked projective geometry; cohomology finiteness still open

## Independently checked slice

The following three proof modules compile with the pinned Lean 4.28.0, without
changes to any original Aristotle source file:

- `GradedPieces.lean`: each homogeneous piece of a polynomial ring in finitely
  many variables is a finite module over any commutative semiring
- `ProjectiveSpaceCover.lean`: actual Pᴺ as Mathlib Proj, its actual standard open
  cover with a finite index type, affine members, and finite polynomial pieces
- `ProjectiveCurve.lean`: the actual structure morphism Pᴺ → Spec R, its properness,
  and a geometric projective-flat-curve input defined using a real closed immersion
  over the base. Properness of the curve is derived. No cohomology-finiteness,
  resolution, finite-model or duality field is present

`ProjectiveGeometryAudit.lean` compiled and produced all 14 requested fresh axiom
receipts. Each uses only `propext`, `Classical.choice`, `Quot.sound`. Evidence and
source hashes are in `verification/round4e-geometry/`.

The audit is an ordinary non-module Lean driver because Lean 4.28 rejects
`#print axioms` inside a `module` header. The initial invalid audit-driver attempt
was rejected; the corrected driver was rerun and all receipts were validated.
No mathematical statement or proof was changed to address that driver issue.

## Not established

This slice does not construct general twisting sheaves, compute their actual
cohomology, prove Serre twist generation, or prove F1 for projective curves.
It is not an external comparator pass, and the full original 142-module rebuild
remains in progress.

The exact next geometric dependency and regressions are in `NEXT_PN_TWIST.md`.

## Other prepared candidates, not yet verified or included here

- Finite projective model existence versus finiteness of actual H⁰/H¹
- Canonical-base-ring-linear finite-free P¹ H⁰/H¹ coordinates
- Identification of the P¹ gluing-defined base action with its actual Proj
  structure morphism, including properness and flatness

Those candidates are separate from this checked slice and must pass their own
compiler and fresh axiom gates before being presented as proved.
