module

public import RequestProject.Faltings.Degenerating.HomologyCycles_Periods

/-!
# Homology and cycles — the form `b_s` (§4, part 5)

The paper: "if we use residues to identify the space of `α_k`'s with
`X_ℝ`, then the real parts of the integrals define a symmetric bilinear
form `b_s` on `X × X`. Up to a uniformly (in `s`) bounded form it is
given by `Σ_e 2π s_e x_e^2`." Symmetry and the asymptotic are NAMED.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace ArithCoh.Faltings.Degenerating.HomologyCycles

/-- The full §4 data: cycle system + differentials + periods + `b_s`. -/
public structure Section4Data extends PeriodData where
  /-- The symmetric bilinear form `b_s` on `X_ℝ`. -/
  bs : (Fin toCycleShape.r → ℝ) → (Fin toCycleShape.r → ℝ) → ℝ
  /-- `b_s` is symmetric ("invariant under exchange of `k` and `l`").
  NAMED. -/
  bs_symm : ∀ x y, bs x y = bs y x
  /-- Uniformly bounded correction in the `b_s` asymptotic. -/
  bs_corr : (Fin toCycleShape.r → ℝ) → (Fin toCycleShape.r → ℝ) → ℝ
  /-- The correction is controlled. NAMED. -/
  bs_corr_bounded : ∃ C, ∀ x : Fin toCycleShape.r → ℝ,
    |bs_corr x x| ≤ C * ∑ k, (x k) ^ 2
  /-- §4: `b_s(x,x) = Σ_e 2π s_e x_e^2` up to the bounded correction.
  NAMED. -/
  bs_asymptotic : ∀ x : Fin toCycleShape.r → ℝ,
    bs x x = (∑ e : Fin toCycleShape.nE,
      2 * Real.pi * se e * (∑ k, x k * rho k e) ^ 2) + bs_corr x x

/-- The `e`-coordinate of `x ∈ X_ℝ` via the residue identification:
`x_e = Σ_k x_k ρ_{k,e}`. -/
public def Section4Data.coord (D : Section4Data)
    (x : Fin D.r → ℝ) (e : Fin D.nE) : ℝ :=
  ∑ k, x k * D.rho k e

end ArithCoh.Faltings.Degenerating.HomologyCycles
