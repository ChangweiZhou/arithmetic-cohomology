module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Tactic.Ring

/-! Integration by parts on the actual unit circle converts a genuine
coordinate derivative into its exact Fourier multiplier, including the
zero coefficient. This is the smooth-domain input for the two-dimensional
coordinate Laplacian comparison. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Actual continuous-circle derivatives have the computed Fourier coefficient. -/
theorem unitCircle_fourierCoeff_derivative (f g : C(UnitAddCircle, ℂ))
    (hfg : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f (y : UnitAddCircle))
      (g (x : UnitAddCircle)) x) (n : ℤ) :
    fourierCoeff g n = (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * fourierCoeff f n := by
  let F : ℝ → ℂ := fun x => f (x : UnitAddCircle)
  let G : ℝ → ℂ := fun x => g (x : UnitAddCircle)
  let U : ℝ → ℂ := fun x => fourier (-n) (x : UnitAddCircle)
  let c : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)
  have hF : Continuous F := f.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
  have hG : Continuous G := g.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
  have hU : Continuous U := (fourier (-n)).continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
  have hdU (x : ℝ) : HasDerivAt U (c * U x) x := by
    simpa only [U, c, Complex.ofReal_one, div_one] using hasDerivAt_fourier_neg 1 n x
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := (1 : ℝ)) hU.continuousOn hF.continuousOn
    (fun x _ => hdU x) (fun x _ => hfg x)
    ((continuous_const.mul hU).intervalIntegrable 0 1) (hG.intervalIntegrable 0 1)
  have hend : U 1 * F 1 - U 0 * F 0 = 0 := by
    change fourier (-n) ((1 : ℝ) : UnitAddCircle) * f ((1 : ℝ) : UnitAddCircle) -
      fourier (-n) ((0 : ℝ) : UnitAddCircle) * f ((0 : ℝ) : UnitAddCircle) = 0
    rw [AddCircle.coe_period, AddCircle.coe_zero, sub_self]
  rw [hend, zero_sub] at h
  have hprod : (∫ x in (0 : ℝ)..1, (c * U x) * F x) =
      c * ∫ x in (0 : ℝ)..1, U x * F x := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul c (fun x => U x * F x)
  rw [hprod] at h
  have hcf : fourierCoeff f n = ∫ x in (0 : ℝ)..1, U x * F x := by
    simpa only [U, F, one_div_one, one_smul, zero_add, smul_eq_mul] using
      fourierCoeff_eq_intervalIntegral f n 0
  have hcg : fourierCoeff g n = ∫ x in (0 : ℝ)..1, U x * G x := by
    simpa only [U, G, one_div_one, one_smul, zero_add, smul_eq_mul] using
      fourierCoeff_eq_intervalIntegral g n 0
  rw [← hcf, ← hcg] at h
  calc
    _ = -(c * fourierCoeff f n) := h
    _ = _ := by dsimp only [c]; ring

/-- Repeating the actual derivative gives the second-order Fourier multiplier. -/
theorem unitCircle_fourierCoeff_secondDerivative (f g h : C(UnitAddCircle, ℂ))
    (hfg : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f (y : UnitAddCircle))
      (g (x : UnitAddCircle)) x)
    (hgh : ∀ x : ℝ, HasDerivAt (fun y : ℝ => g (y : UnitAddCircle))
      (h (x : UnitAddCircle)) x) (n : ℤ) :
    fourierCoeff h n = (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ^ 2 * fourierCoeff f n := by
  rw [unitCircle_fourierCoeff_derivative g h hgh n,
    unitCircle_fourierCoeff_derivative f g hfg n]
  ring

end ArithCoh.Jorgenson.ForwardFlatTorus
