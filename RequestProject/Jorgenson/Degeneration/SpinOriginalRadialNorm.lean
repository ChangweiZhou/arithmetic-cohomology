module
public import RequestProject.Jorgenson.Degeneration.SpinRadialTestSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem originalRadialTest_norm_sq (f : RadialTest) :
    ‖testL2 f‖^2 = ∫ r : ℝ, ‖f r‖^2 := by
  have hi : Integrable (fun r : ℝ => ‖f r‖^2) :=
    (test_memLp f).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hc : (∫ r : ℝ, ((‖f r‖^2 : ℝ) : ℂ)) = ((∫ r : ℝ, ‖f r‖^2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hi
  have he : (∫ r : ℝ, star (f r) * f r) = ((∫ r : ℝ, ‖f r‖^2 : ℝ) : ℂ) := by
    rw [← hc]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun r => by
      dsimp only
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      rfl)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), testL2_inner, he]
  rfl
end ArithCoh.Jorgenson.Degeneration.Spin
