import RequestProject.Parshin.IterationSeventeen.GramProducer
import RequestProject.Parshin.IterationSixteen.BoundaryLedger

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace ArithCoh.Parshin.IterationSeventeen
open IterationFifteen

def parameterScale (t : ℝ) : ℝ := (Real.sqrt t)⁻¹

theorem parameter_scale_bounds {t : ℝ} (ht : 10000≤t) :
    0<parameterScale t ∧ parameterScale t≤1/100 := by
  have hp : 0<t := by linarith
  have hs : 0<Real.sqrt t := Real.sqrt_pos.mpr hp
  have hsq := Real.sq_sqrt hp.le
  have h100 : 100≤Real.sqrt t := by nlinarith
  unfold parameterScale
  constructor
  · exact inv_pos.mpr hs
  · simpa using (inv_anti₀ (by norm_num : (0:ℝ)<100) h100)

theorem parameter_scale_inv_square {t : ℝ} (ht : 0≤t) :
    (parameterScale t)⁻¹^2=t := by
  simp only [parameterScale,inv_inv]
  exact Real.sq_sqrt ht

theorem parameter_scale_six {t : ℝ} (ht : 0≤t) :
    (parameterScale t)^6=t⁻¹^3 := by
  have he2 : (parameterScale t)^2=t⁻¹ := by
    rw [parameterScale,inv_pow,Real.sq_sqrt ht]
  calc _ = ((parameterScale t)^2)^3 := by ring
       _ = t⁻¹^3 := by rw [he2]

def actualParameterGram (t : ℝ) (ht : 10000≤t) : Matrix (Fin 3) (Fin 3) ℂ :=
  actualPatchGram (parameterScale t) (parameter_scale_bounds ht).1 (parameter_scale_bounds ht).2

/-- Uniform genuine local graph Gram estimate for every real parameter
t ≥ 10000. No global Hodge or arithmetic realization is assumed here. -/
theorem actual_parameter_gram_lower (t : ℝ) (ht : 10000≤t) :
    patchGramConstant*t⁻¹^3≤(actualParameterGram t ht).det.re := by
  have h := actual_patch_gram_lower (parameterScale t)
    (parameter_scale_bounds ht).1 (parameter_scale_bounds ht).2
  rw [parameter_scale_six (by linarith : 0≤t)] at h
  exact h

theorem actual_parameter_gram_positive (t : ℝ) (ht : 10000≤t) :
    0<(actualParameterGram t ht).det.re := by
  have htpos : 0<t := by linarith
  have hp : 0<patchGramConstant*t⁻¹^3 := by unfold patchGramConstant;positivity
  exact hp.trans_le (actual_parameter_gram_lower t ht)

theorem actual_parameter_gram_strict_lower (t : ℝ) (ht : 10000≤t) :
    patchGramConstant*t⁻¹^3<(actualParameterGram t ht).det.re := by
  have h := actual_patch_gram_strict_lower (parameterScale t)
    (parameter_scale_bounds ht).1 (parameter_scale_bounds ht).2
  rw [parameter_scale_six (by linarith : 0≤t)] at h
  exact h

end ArithCoh.Parshin.IterationSeventeen
