module

public import RequestProject.Archimedean.WentworthCollarDifferential
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false

/-! Actual mixed derivatives of compact smooth tests commute. Consequently
an actual pair of weak derivatives is curl-free; this is the missing
compatibility used when reducing the weak real Laplacian to weak dbar. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace ArithCoh.Archimedean.WentworthCollar

theorem contDiff_infty_dx {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (dx φ) :=
  (contDiff_infty_iff_fderiv.mp hφ).2.clm_apply contDiff_const

theorem contDiff_infty_dy {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (dy φ) :=
  (contDiff_infty_iff_fderiv.mp hφ).2.clm_apply contDiff_const

/-- Equality of the literal Cartesian mixed partials. -/
theorem dx_dy_eq_dy_dx {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : Plane) :
    dx (dy φ) p = dy (dx φ) p := by
  have hD := (((contDiff_infty_iff_fderiv.mp hφ).2.differentiable (by simp)) p).hasFDerivAt
  have he (v : Plane) :
      fderiv ℝ (fun q => fderiv ℝ φ q v) p = (fderiv ℝ (fderiv ℝ φ) p).flip v := by
    have h := hD.clm_apply (hasFDerivAt_const v p)
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using h.fderiv
  unfold dx dy
  rw [he, he]
  exact ((contDiffAt_infty.mp hφ.contDiffAt 2).isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

/-- The original weak partial identities force distributional curl zero.
No separate curl-free assumption is inserted into the later Weyl argument. -/
theorem plane_weak_partials_curl_zero
    (s : Set Plane) (u X Y : Plane → ℝ)
    (hx : ∀ (φ : Plane → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
      (∫ p in s, X p * φ p) = -(∫ p in s, u p * dx φ p))
    (hy : ∀ (φ : Plane → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
      (∫ p in s, Y p * φ p) = -(∫ p in s, u p * dy φ p))
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ)
    (hS : tsupport φ ⊆ s) :
    (∫ p in s, X p * dy φ p) = ∫ p in s, Y p * dx φ p := by
  have hsx : tsupport (dx φ) ⊆ s :=
    (tsupport_fderiv_apply_subset ℝ (1, 0)).trans hS
  have hsy : tsupport (dy φ) ⊆ s :=
    (tsupport_fderiv_apply_subset ℝ (0, 1)).trans hS
  rw [hx (dy φ) (contDiff_infty_dy hφ) (hC.fderiv_apply ℝ (0, 1)) hsy,
    hy (dx φ) (contDiff_infty_dx hφ) (hC.fderiv_apply ℝ (1, 0)) hsx]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => by
    change u p * dx (dy φ) p = u p * dy (dx φ) p
    rw [dx_dy_eq_dy_dx hφ p])

end ArithCoh.Archimedean.WentworthCollar
end
