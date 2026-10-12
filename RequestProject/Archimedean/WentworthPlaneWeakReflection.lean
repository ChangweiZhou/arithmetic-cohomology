module

public import RequestProject.Archimedean.WentworthRadialReflectionMeasure
public import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

/-! Literal weak derivatives under the actual affine radial reflection.
These transport a proved weak identity; the original closed-chart producer
supplies that identity in the geometric consumer. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace ArithCoh.Archimedean.WentworthCollar

private theorem reflected_test_support (b : ℝ) {s : Set Plane}
    (hR : radialReflect b ⁻¹' s = s) {φ : Plane → ℝ} (hS : tsupport φ ⊆ s) :
    tsupport (radialReflectField b φ) ⊆ s := by
  change tsupport (φ ∘ radialReflect b) ⊆ s
  exact (tsupport_comp_subset_preimage φ (radialReflect_contDiff b).continuous).trans
    (by rw [← hR]; exact preimage_mono hS)

private theorem reflected_test_smooth (b : ℝ) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (radialReflectField b φ) :=
  hφ.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)

/-- Reflection can be moved from either factor to the other in the literal
restricted pairing. Its own inverse and exact area preservation fix the signs. -/
theorem integral_reflected_pairing (b : ℝ) (s : Set Plane)
    (hR : radialReflect b ⁻¹' s = s) (u φ : Plane → ℝ) :
    (∫ p in s, u (radialReflect b p) * φ p) =
      ∫ p in s, u p * φ (radialReflect b p) := by
  have h := integral_radialReflect_restrict b s hR
    (fun p => u p * φ (radialReflect b p))
  have hi (p : Plane) : radialReflect b (radialReflect b p) = p :=
    (radialReflectionHomeomorph b).left_inv p
  simpa only [hi] using h

/-- The genuine weak normal derivative changes sign under reflection. -/
theorem planeWeak_dx_radialReflect (b : ℝ) (s : Set Plane)
    (hR : radialReflect b ⁻¹' s = s) (u X : Plane → ℝ)
    (hweak : ∀ (φ : Plane → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
      (∫ p in s, X p * φ p) = -(∫ p in s, u p * dx φ p))
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ)
    (hS : tsupport φ ⊆ s) :
    (∫ p in s, (-X (radialReflect b p)) * φ p) =
      -(∫ p in s, u (radialReflect b p) * dx φ p) := by
  have hw := hweak (radialReflectField b φ) (reflected_test_smooth b hφ)
    (hC.comp_homeomorph (radialReflectionHomeomorph b)) (reflected_test_support b hR hS)
  calc
    (∫ p in s, (-X (radialReflect b p)) * φ p) =
        -(∫ p in s, X (radialReflect b p) * φ p) := by
      simp only [neg_mul, integral_neg]
    _ = -(∫ p in s, X p * φ (radialReflect b p)) :=
      congrArg Neg.neg (integral_reflected_pairing b s hR X φ)
    _ = ∫ p in s, u p * dx (radialReflectField b φ) p := by
      change -(∫ p in s, X p * radialReflectField b φ p) = _
      rw [hw, neg_neg]
    _ = -(∫ p in s, u p * dx φ (radialReflect b p)) := by
      have hd (p : Plane) : dx (radialReflectField b φ) p = -dx φ (radialReflect b p) :=
        dx_radialReflectField b (hφ.differentiable (by simp)) p.1 p.2
      simp only [hd, mul_neg, integral_neg]
    _ = -(∫ p in s, u (radialReflect b p) * dx φ p) :=
      congrArg Neg.neg (integral_reflected_pairing b s hR u (dx φ)).symm

/-- The genuine weak tangential derivative retains its sign. -/
theorem planeWeak_dy_radialReflect (b : ℝ) (s : Set Plane)
    (hR : radialReflect b ⁻¹' s = s) (u Y : Plane → ℝ)
    (hweak : ∀ (φ : Plane → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
      (∫ p in s, Y p * φ p) = -(∫ p in s, u p * dy φ p))
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ)
    (hS : tsupport φ ⊆ s) :
    (∫ p in s, Y (radialReflect b p) * φ p) =
      -(∫ p in s, u (radialReflect b p) * dy φ p) := by
  have hw := hweak (radialReflectField b φ) (reflected_test_smooth b hφ)
    (hC.comp_homeomorph (radialReflectionHomeomorph b)) (reflected_test_support b hR hS)
  calc
    (∫ p in s, Y (radialReflect b p) * φ p) =
        ∫ p in s, Y p * φ (radialReflect b p) := integral_reflected_pairing b s hR Y φ
    _ = -(∫ p in s, u p * dy (radialReflectField b φ) p) := hw
    _ = -(∫ p in s, u p * dy φ (radialReflect b p)) := by
      have hd (p : Plane) : dy (radialReflectField b φ) p = dy φ (radialReflect b p) :=
        dy_radialReflectField b (hφ.differentiable (by simp)) p.1 p.2
      simp only [hd]
    _ = -(∫ p in s, u (radialReflect b p) * dy φ p) :=
      congrArg Neg.neg (integral_reflected_pairing b s hR u (dy φ)).symm

end ArithCoh.Archimedean.WentworthCollar
end
