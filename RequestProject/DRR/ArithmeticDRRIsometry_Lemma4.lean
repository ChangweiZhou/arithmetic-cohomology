module

public import RequestProject.DRR.HorizontalIteration.AbsoluteReduction

/-!
# DRR isometry — Lemma 4: bridge to the proved relative DRR

The absolute reduction at n = 0 is exactly the Mumford normalization
`hmum`; the relative calculation adds nothing there. This connects the
assembly to `relativeRR_up`/`absoluteRR_up_of_mumford` (proved).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration

namespace ArithCoh.DRR.Isometry

variable {K : Type} [Field K] [NumberField K]

/-- The n = 0 case of the absolute reduction recovers `hmum`. -/
theorem absoluteRR_up_zero (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) (kappa delta : CommRing.Pic (𝓞 K))
    (hmum : (unitLine C.toProjectiveFlatRelativeCurve).lambda
        C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta) :
    ((unitLine C.toProjectiveFlatRelativeCurve).upIter
        C.toProjectiveFlatRelativeCurve E 0).lambda
        C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta := by
  have h := absoluteRR_up_of_mumford C E kappa delta hmum 0
  have hup : ((unitLine C.toProjectiveFlatRelativeCurve).upIter
      C.toProjectiveFlatRelativeCurve E 0)
      = unitLine C.toProjectiveFlatRelativeCurve := rfl
  rw [hup] at h
  have hcorr : (selfNorm C.toProjectiveFlatRelativeCurve E ^ (0 * 0) *
      (((omegaLine C).norm C.toProjectiveFlatRelativeCurve E)⁻¹) ^ 0) ^ 6
      = 1 := by simp
  rw [hcorr, mul_one] at h
  exact h

end ArithCoh.DRR.Isometry
