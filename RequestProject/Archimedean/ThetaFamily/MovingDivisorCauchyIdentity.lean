import RequestProject.Archimedean.ChartCauchyFundamentalIdentity
import RequestProject.Archimedean.ChartWirtingerCovariance
import Mathlib.MeasureTheory.Group.Integral

/-! The literal shifted Cauchy identity consumed by the supported moving-divisor
Serre calculation. Translation preserves the existing -π normalization. -/
noncomputable section
open MeasureTheory
namespace ArithCoh.Archimedean.ThetaFamily

/-- The proved fundamental solution at an arbitrary actual coordinate point. -/
theorem movingDivisor_cauchy_identity {φ : ℂ → ℂ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) (q : ℂ) :
    (∫ z : ℂ, (z - q)⁻¹ * localDbar φ z) = -(Real.pi : ℂ) * φ q := by
  have hc' : HasCompactSupport (fun z => φ (z + q)) :=
    hc.comp_homeomorph (Homeomorph.addRight q)
  have hφ' : ContDiff ℝ 1 (fun z => φ (z + q)) :=
    hφ.comp (contDiff_id.add contDiff_const)
  have hd (z : ℂ) : localDbar (fun w => φ (w + q)) z = localDbar φ (z + q) := by
    simpa only [Function.comp_def, star_one, mul_one] using
      (localDbar_comp_of_hasDerivAt (f := φ) (g := fun w : ℂ => w + q)
        (z := z) (a := 1) (hφ.differentiable one_ne_zero (z + q))
        ((hasDerivAt_id z).add_const q))
  have h := complexInv_mul_localDbar_integral hc' hφ'
  have he : (∫ z : ℂ, z⁻¹ * localDbar (fun w => φ (w + q)) z) =
      ∫ z : ℂ, (z - q)⁻¹ * localDbar φ z := by
    calc
      _ = ∫ z : ℂ, ((z + q) - q)⁻¹ * localDbar φ (z + q) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun z => by
          dsimp only
          rw [hd, add_sub_cancel_right])
      _ = _ := integral_add_right_eq_self (fun z : ℂ => (z - q)⁻¹ * localDbar φ z) q
  exact he.symm.trans (by simpa only [zero_add] using h)

end ArithCoh.Archimedean.ThetaFamily
