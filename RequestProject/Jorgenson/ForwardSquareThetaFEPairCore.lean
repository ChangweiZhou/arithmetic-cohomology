module

public import RequestProject.Jorgenson.ForwardSquareGaussianExpansionCore
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uncompiled actual square-theta functional-equation pair. Every field is
constructed from the accepted Gaussian lattice sum, Poisson reciprocity and
exponential tail. The completed Mellin function then comes from Mathlib's
existing analytic construction. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

def squareThetaReal (t : ℝ) : ℝ :=
  ∑' k : Fin 2 → ℤ, finiteLatticeGaussian 2 (fun _ => 0) t k

def squareThetaComplex (t : ℝ) : ℂ := (squareThetaReal t : ℂ)

theorem squareThetaReal_ge_one {t : ℝ} (ht : 0 < t) : 1 ≤ squareThetaReal t := by
  have h := (finiteLatticeGaussian_summable 2 (fun _ => 0) t ht).le_tsum 0
    (fun k _ => (Real.exp_pos _).le)
  simpa [squareThetaReal, finiteLatticeGaussian] using h

theorem squareThetaReal_continuousOn : ContinuousOn squareThetaReal (Ioi 0) := by
  intro t ht
  have hc : ContinuousOn squareThetaReal (Ici (t / 2)) := by
    apply continuousOn_tsum
      (fun k => (show Continuous (fun u : ℝ => finiteLatticeGaussian 2 (fun _ => 0) u k)
        from by unfold finiteLatticeGaussian; fun_prop).continuousOn)
      (finiteLatticeGaussian_summable 2 (fun _ => 0) (t / 2) (half_pos ht))
    intro k u hu
    unfold finiteLatticeGaussian
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hu
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact (hc.continuousAt (Ici_mem_nhds (half_lt_self ht))).continuousWithinAt

theorem squareThetaComplex_continuousOn : ContinuousOn squareThetaComplex (Ioi 0) :=
  Complex.continuous_ofReal.comp_continuousOn squareThetaReal_continuousOn

theorem squareThetaComplex_exp_decay :
    (fun t : ℝ => squareThetaComplex t - 1) =O[atTop]
      (fun t : ℝ => Real.exp (-Real.pi * t)) := by
  apply isBigO_iff.mpr
  refine ⟨(2 / (1 - Real.exp (-Real.pi))) ^ 2 * Real.exp Real.pi, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hpos : 0 < t := zero_lt_one.trans_le ht
  have hnorm : ‖squareThetaComplex t - 1‖ = squareThetaReal t - 1 := by
    change ‖(squareThetaReal t : ℂ) - (1 : ℝ)‖ = _
    rw [← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (squareThetaReal_ge_one hpos))]
  rw [hnorm, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h := squareGaussian_largeTime t ht
  change squareThetaReal t - 1 ≤ _ at h
  rw [show -Real.pi * (t - 1) = Real.pi + (-Real.pi * t) by ring,
    Real.exp_add] at h
  simpa only [mul_assoc] using h

theorem squareThetaComplex_rapid_decay (r : ℝ) :
    (fun t : ℝ => squareThetaComplex t - 1) =O[atTop] (fun t : ℝ => t ^ r) :=
  squareThetaComplex_exp_decay.trans
    (_root_.isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos r).isBigO

theorem squareThetaComplex_reciprocity (t : ℝ) (ht : 0 < t) :
    squareThetaComplex (1 / t) = (t : ℂ) * squareThetaComplex t := by
  have h : squareThetaReal t = (1 / t) * squareThetaReal (1 / t) :=
    finiteLatticeGaussian_two_poisson t ht
  have hr : squareThetaReal (1 / t) = t * squareThetaReal t := by
    rw [h]
    field_simp [ht.ne']
  change (squareThetaReal (1 / t) : ℂ) = (t : ℂ) * (squareThetaReal t : ℂ)
  exact_mod_cast hr

/-- Actual analytic FE data for the square Epstein theta function. -/
def squareThetaFEPair : WeakFEPair ℂ where
  f := squareThetaComplex
  g := squareThetaComplex
  k := 1
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := squareThetaComplex_continuousOn.locallyIntegrableOn measurableSet_Ioi
  hg_int := squareThetaComplex_continuousOn.locallyIntegrableOn measurableSet_Ioi
  hk := zero_lt_one
  hε := one_ne_zero
  h_feq := by
    intro t ht
    simpa only [Real.rpow_one, one_mul, smul_eq_mul] using squareThetaComplex_reciprocity t ht
  hf_top := squareThetaComplex_rapid_decay
  hg_top := squareThetaComplex_rapid_decay

end ArithCoh.Jorgenson.ForwardThetaGaussian
