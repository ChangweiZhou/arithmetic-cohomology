module

public import RequestProject.DRR.HorizontalIteration.RelativeRR

/-!
# The remaining absolute normalization, stated separately

The horizontal relative DRR theorem is proved geometrically. Supplying the
independent structure-sheaf normalization `λ(O)^12 = κ Δ` then gives the
absolute twelfth-power formula on this entire horizontal subgroup.
The normalization is an explicit input here, not a new axiom and not a
theorem proved by the relative calculation: the case `n = 0` already requires
it. Canonical maps and metrics are separate obligations.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor

namespace ArithCoh.DRR.HorizontalIteration

variable {K : Type} [Field K] [NumberField K]

theorem norm_unitLine (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) :
    (unitLine C).norm C E = 1 := curveNormLine_unit C E

/-- Conditional absolute DRR, with the sole remaining class normalization exposed. -/
theorem absoluteRR_up_of_mumford (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) (kappa delta : CommRing.Pic (𝓞 K))
    (hmum : (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve ^ 12 =
      kappa * delta) (n : ℕ) :
    ((unitLine C.toProjectiveFlatRelativeCurve).upIter C.toProjectiveFlatRelativeCurve E n).lambda
      C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta *
        (selfNorm C.toProjectiveFlatRelativeCurve E ^ (n*n) *
          (((omegaLine C).norm C.toProjectiveFlatRelativeCurve E)⁻¹) ^ n) ^ 6 := by
  have h := relativeRR_up C E (unitLine C.toProjectiveFlatRelativeCurve) n
  rw [norm_unitLine] at h
  simp only [one_pow, mul_one] at h
  have h6 := congrArg (fun x : CommRing.Pic (𝓞 K) => x ^ 6) h
  simp only [mul_pow, ← pow_mul, show (2 : ℕ)*6 = 12 from rfl] at h6
  rw [hmum] at h6
  simpa only [mul_pow, ← pow_mul, mul_assoc] using h6

theorem absoluteRR_down_of_mumford (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) (kappa delta : CommRing.Pic (𝓞 K))
    (hmum : (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve ^ 12 =
      kappa * delta) (n : ℕ) :
    ((unitLine C.toProjectiveFlatRelativeCurve).downIter C.toProjectiveFlatRelativeCurve E n).lambda
      C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta *
        (selfNorm C.toProjectiveFlatRelativeCurve E ^ (n*n) *
          (omegaLine C).norm C.toProjectiveFlatRelativeCurve E ^ n) ^ 6 := by
  have h := relativeRR_down C E (unitLine C.toProjectiveFlatRelativeCurve) n
  rw [norm_unitLine] at h
  simp only [inv_one, one_pow, mul_one] at h
  have h6 := congrArg (fun x : CommRing.Pic (𝓞 K) => x ^ 6) h
  simp only [mul_pow, ← pow_mul, show (2 : ℕ)*6 = 12 from rfl] at h6
  rw [hmum] at h6
  simpa only [mul_pow, ← pow_mul, mul_assoc] using h6

end ArithCoh.DRR.HorizontalIteration
