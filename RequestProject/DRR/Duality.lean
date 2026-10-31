module

public import RequestProject.DRR.Chart
public import RequestProject.DRR.CauchyBinet

public import RequestProject.DRR.LatticeDualityCore

/-!
# Duality of the Steinitz class

For a finitely generated projective module `A` over a Dedekind domain `R` (fraction field `K`),

  `stClass R K (Dual R A) = (stClass R K A)⁻¹`.

* `detIdeal_dual_mul`: for a lattice `Λ ⊂ V` and a lattice `D ⊂ Dual K V` pairing integrally with it
  and containing a dual-basis family, `detIdeal b* D * detIdeal b Λ = 1`.  The inclusion `≤` is
  integrality of `det (φ i (v j))`; the inclusion `≥` is the Cauchy–Binet identity
  (`exists_one_eq_sum_det_mul_det`).
* `stClass_dual`: the statement above, through the chart `Dual R A → Dual K V`.
* `lambdaClass_dual`: the dual complex `[P¹∨ → P⁰∨]` has the same class as `[P⁰ → P¹]`.

This is the algebraic half of the Serre-symmetry `λ(ω ⊗ L⁻¹) ≅ λ(L)`; the geometric half is the
duality quasi-isomorphism, which is *not* proved here.
-/

@[expose] public section

open scoped TensorProduct nonZeroDivisors Matrix


