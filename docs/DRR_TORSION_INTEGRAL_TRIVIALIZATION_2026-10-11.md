# DRR CP2: integral torsion determinant and rational section — 2026-10-11

**Status: source candidate, NOT Lean verified.** The work was prepared in the local working area first. Target branch: `codex/drr-branch`.

## New construction

The preceding `TorsionNodeDeterminant` proved only the Picard-class equality for the genuine node cokernel. Even for a principal ideal the class is trivial, while the finite divisor of its canonical determinant section is not. This iteration preserves the latter.

For a nonzero ideal I of the original number-field integer ring R, the genuine exact projective presentation

    0 → I → R → R/I → 0

has tensor determinant det(R) ⊗ det(I)^vee. Using the existing integral `SerreLambda.LambdaLine` and `lambdaLatticeEquiv` (rather than an abstract Picard representative), the new `quotientPresentationDetLineEquiv` maps this invertible R-line to the actual inverse ideal lattice I^(-1). The `quotientIdealUnit_val` and `_inverse_val` statements preserve the original fractional lattice, including nonprincipal I.

The inclusion supplies canonical generic rational frame 1 and its precise local order

    sectionOrd_v(1 ; det(R/I)) = count_v(I).

The new `torsionQuotientDetLattice_unit_change` and `torsionQuotientDetSectionOrd_unit_change` show that multiplying a nodal parameter by a unit changes neither the lattice nor those finite orders. The former `NodeCotangentDefect.nodeDefectEquiv` and `nodeResidueEquiv` identify the ORIGINAL node canonical-map cokernel at xy=pi with R/(pi), to which the construction applies.

The finite-only normalized metric line yields degree log card(R/I) from the inverse ideal norm. Its zero logarithmic metric at infinity is a finite bookkeeping convention, **not** the geometric Quillen, Deligne or Faltings metric.

## Independent exact checks

The new test carries out 16,000 random cyclic free-resolution determinant and unit-sign checks over Z, plus a nonprincipal lattice test in Z[sqrt(-5)]: I=(2,1+sqrt(-5)) has determinant covolume 2, while I^(-1) has covolume 1/2. Explicit products of the generators contain 2 and 3, hence I*I^(-1)=R. This checks the inverse lattice orientation, not Lean or global Mumford geometry.

## Remaining critical proof obligations

1. CP1: construct the canonical generic Mumford comparison from the actual determinant and norm-defined Deligne self-pairing, preserving naturality, covering choices and signs.
2. CP2: identify the pushforward of the ORIGINAL global cotangent-defect complex with the chosen local nodal quotient models, including residue extensions and thick nodes. Prove that SAME Mumford comparison's valuations are exactly the discriminant orders. This file is the integral local quotient-line producer, not a global sheaf-gluing theorem.
3. CP3–5: compose the geometric inputs into the corrected integral Mumford/Deligne isomorphism, and its arbitrary-line variation with base change.
4. CP6: prove the actual GAGA determinant-line Quillen metric and Deligne/Faltings/Wentworth constants, including the 2pi normalization. No arbitrary metric rescaling is a replacement.

## Verification

The container has no `lean`, `lake` or Mathlib cache, and cannot git-clone from GitHub. Relevant statement signatures were inspected in the repository and pinned Mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The Lean source and the axiom-audit source are uncompiled and MUST NOT be reported as kernel checked. Existing Mumford/Noether bridge candidates are also uncompiled and may need repairs.

To verify in a compatible checkout:

    lake build RequestProject.DRR.Noether.TorsionIntegralDeterminantLine
    lake env lean RequestProject/DRR/Noether/TorsionIntegralDeterminantLineAudit.lean
    python3 tests/drr_torsion_inverse_ideal_regression.py
