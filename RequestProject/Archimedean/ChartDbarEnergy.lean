module

public import RequestProject.Archimedean.ChartStokes
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The compact-support energy identity for the actual chart differential

The derivatives are the real Frechet derivatives of literal complex-valued
test functions. Mixed terms cancel by integration by parts and symmetry of
the second derivative. The normalization is the existing
`localDbar = (D_1 + i D_i)/2` and the measure is complex-plane volume.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory
open scoped Distributions ContDiff

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

/-- Differentiation in an actual constant real tangent direction. -/
def chartDirectional (Ω : Opens ℂ) (v : ℂ) : 𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, ℂ) :=
  (TestFunction.postcompCLM (realDerivativeEval v)).comp (testFDerivCLM Ω)

@[simp] theorem chartDirectional_apply (v : ℂ) (f : 𝓓(Ω, ℂ)) (z : ℂ) :
    chartDirectional Ω v f z = fderiv ℝ f z v := rfl

/-- Conjugation is real linear on actual chart test functions. -/
def chartConj (Ω : Opens ℂ) : 𝓓(Ω, ℂ) →L[ℝ] 𝓓(Ω, ℂ) :=
  TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap

@[simp] theorem chartConj_apply (f : 𝓓(Ω, ℂ)) (z : ℂ) :
    chartConj Ω f z = star (f z) := rfl

theorem chartConj_fderiv (f : 𝓓(Ω, ℂ)) (z v : ℂ) :
    fderiv ℝ (chartConj Ω f) z v = star (fderiv ℝ f z v) := by
  have hf := (contDiff_infty_iff_fderiv.mp f.contDiff).1 z
  change fderiv ℝ (Complex.conjCLE.toContinuousLinearMap ∘ f) z v = _
  rw [(Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]
  rfl

/-- The mixed derivatives commute as actual test functions. -/
theorem chartDirectional_comm (f : 𝓓(Ω, ℂ)) (v w : ℂ) :
    chartDirectional Ω w (chartDirectional Ω v f) =
      chartDirectional Ω v (chartDirectional Ω w f) := by
  apply TestFunction.ext
  intro z
  have hd := (contDiff_infty_iff_fderiv.mp f.contDiff).2
  have hv : fderiv ℝ (chartDirectional Ω v f) z =
      ((realDerivativeEval v).restrictScalars ℝ).comp (fderiv ℝ (fderiv ℝ f) z) := by
    exact (((realDerivativeEval v).restrictScalars ℝ).hasFDerivAt.comp z
      (hd.differentiable (by simp) z).hasFDerivAt).fderiv
  have hw : fderiv ℝ (chartDirectional Ω w f) z =
      ((realDerivativeEval w).restrictScalars ℝ).comp (fderiv ℝ (fderiv ℝ f) z) := by
    exact (((realDerivativeEval w).restrictScalars ℝ).hasFDerivAt.comp z
      (hd.differentiable (by simp) z).hasFDerivAt).fderiv
  simp only [chartDirectional_apply, hv, hw, ContinuousLinearMap.comp_apply]
  exact (f.contDiff.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.isSymmSndFDerivAt
    (by simp) w v

/-- Integration by parts cancels the full complex mixed energy term. -/
theorem integral_chartDirectional_mul_conj_symm (f : 𝓓(Ω, ℂ)) (v w : ℂ) :
    (∫ z, fderiv ℝ f z v * star (fderiv ℝ f z w)) =
      ∫ z, fderiv ℝ f z w * star (fderiv ℝ f z v) := by
  have hv := test_directional_integration_by_parts
    (chartConj Ω f) (chartDirectional Ω v f) w
  have hw := test_directional_integration_by_parts
    (chartConj Ω f) (chartDirectional Ω w f) v
  have he : (∫ z, star (f z) * fderiv ℝ (chartDirectional Ω v f) z w) =
      ∫ z, star (f z) * fderiv ℝ (chartDirectional Ω w f) z v := by
    congr 1
    funext z
    exact congrArg (fun t : 𝓓(Ω, ℂ) => star (f z) * t z)
      (chartDirectional_comm f v w)
  simp only [chartConj_apply, chartConj_fderiv, chartDirectional_apply] at hv hw
  rw [hv, hw] at he
  have he' := neg_injective he
  simpa only [mul_comm] using he'

theorem integrable_test_mul_conj (f g : 𝓓(Ω, ℂ)) :
    Integrable (fun z => f z * star (g z)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact f.contDiff.continuous.mul (continuous_star.comp g.contDiff.continuous)
  · exact f.hasCompactSupport.mul_right

theorem integrable_test_norm_sq (f : 𝓓(Ω, ℂ)) :
    Integrable (fun z => ‖f z‖ ^ 2) := by
  have hc : HasCompactSupport (fun z => ‖f z‖ ^ 2) :=
    f.hasCompactSupport.comp_left (g := fun a : ℂ => ‖a‖ ^ 2) (by simp)
  exact (f.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport hc

/-- The literal pointwise mixed term, before integration cancels it. -/
theorem four_mul_norm_sq_dbarCoefficient (a b : ℂ) :
    (4 : ℂ) * ((‖(2 : ℂ)⁻¹ * (a + Complex.I * b)‖ ^ 2 : ℝ) : ℂ) =
      ((‖a‖ ^ 2 : ℝ) : ℂ) + ((‖b‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * (b * star a - a * star b) := by
  simp only [Complex.ofReal_pow]
  rw [← Complex.mul_conj', ← Complex.mul_conj', ← Complex.mul_conj']
  simp only [map_mul, map_add, map_inv₀, Complex.conj_ofNat, Complex.conj_I]
  norm_num
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Exact Euclidean energy of the chart `dbar`, with the fixed factor four. -/
theorem test_localDbar_energy (f : 𝓓(Ω, ℂ)) :
    (∫ z, ‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z Complex.I‖ ^ 2) =
      4 * ∫ z, ‖localDbar f z‖ ^ 2 := by
  have hx := integrable_test_norm_sq (chartDirectional Ω 1 f)
  have hy := integrable_test_norm_sq (chartDirectional Ω Complex.I f)
  have hxy := integrable_test_mul_conj
    (chartDirectional Ω 1 f) (chartDirectional Ω Complex.I f)
  have hyx := integrable_test_mul_conj
    (chartDirectional Ω Complex.I f) (chartDirectional Ω 1 f)
  simp only [chartDirectional_apply] at hx hy hxy hyx
  have hm : (∫ z, Complex.I *
      (fderiv ℝ f z Complex.I * star (fderiv ℝ f z 1) -
        fderiv ℝ f z 1 * star (fderiv ℝ f z Complex.I))) = 0 := by
    rw [integral_const_mul, integral_sub hyx hxy,
      integral_chartDirectional_mul_conj_symm f Complex.I 1, sub_self, mul_zero]
  have hsum : Integrable (fun z => ((‖fderiv ℝ f z 1‖ ^ 2 : ℝ) : ℂ) +
      ((‖fderiv ℝ f z Complex.I‖ ^ 2 : ℝ) : ℂ)) := hx.ofReal.add hy.ofReal
  have hmix : Integrable (fun z => Complex.I *
      (fderiv ℝ f z Complex.I * star (fderiv ℝ f z 1) -
        fderiv ℝ f z 1 * star (fderiv ℝ f z Complex.I))) :=
    (hyx.sub hxy).const_mul Complex.I
  have he : (4 : ℂ) * (∫ z, ((‖localDbar f z‖ ^ 2 : ℝ) : ℂ)) =
      ∫ z, ((‖fderiv ℝ f z 1‖ ^ 2 : ℝ) : ℂ) +
        ((‖fderiv ℝ f z Complex.I‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    simp_rw [localDbar, dbarCoefficient_apply, four_mul_norm_sq_dbarCoefficient]
    rw [integral_add hsum hmix, hm, add_zero]
  simp only [← Complex.ofReal_add, integral_complex_ofReal] at he
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    using he.symm)

end ArithCoh.Archimedean
