import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Exact ratio and anomaly cancellation from explicit bosonization inputs.
These hypotheses do not construct the analytic torsion or theta metric. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.IterationTwentyOne

/-- Works both for degree-two theta densities and degree-five partition functions. -/
theorem common_anomaly_ratio {TL TM A ZL ZM : ℝ}
    (hA : A≠0) (hTL : TL=A*ZL) (hTM : TM=A*ZM) :
    TL/TM=ZL/ZM := by rw [hTL,hTM];exact mul_div_mul_left _ _ hA

/-- Bosonization constant in degree two: log B=4log(2pi)+c/4. -/
theorem acyclic_anomaly_normalization {T B Q P theta delta c : ℝ}
    (hB : 0<B) (hQ : 0<Q) (hP : 0<P) (htheta : 0<theta)
    (hT : T=B*Real.sqrt (P/Q)*theta)
    (hconstant : Real.log B=4*Real.log (2*Real.pi)+c/4)
    (hdelta : delta=c-6*Real.log Q) :
    Real.log T-delta/12-Real.log P/2-Real.log theta=
      4*Real.log (2*Real.pi)+c/6 := by
  have hpq : 0<P/Q := div_pos hP hQ
  have hs : Real.sqrt (P/Q)≠0 := ne_of_gt (Real.sqrt_pos.mpr hpq)
  rw [hT,Real.log_mul (mul_ne_zero (ne_of_gt hB) hs) (ne_of_gt htheta),
    Real.log_mul (ne_of_gt hB) hs,Real.log_sqrt (div_nonneg hP.le hQ.le),
    Real.log_div (ne_of_gt hP) (ne_of_gt hQ),hconstant,hdelta]
  ring

/-- Bounded errors in the separating profile force raw torsion to diverge. -/
theorem separating_torsion_diverges {X : Type*} {l : Filter X}
    {logT L : X→ℝ} {C : ℝ}
    (hL : Filter.Tendsto L l Filter.atTop)
    (herror : ∀ x, |logT x-(2/9)*L x|≤C) :
    Filter.Tendsto logT l Filter.atTop := by
  have h := Filter.tendsto_atTop_add_const_right l (-C)
    (hL.const_mul_atTop (by norm_num : (0:ℝ)<2/9))
  apply Filter.tendsto_atTop_mono (fun x => ?_) h
  have := (abs_le.mp (herror x)).1
  linarith

/-- An acyclic insertion premise cannot hold for a source with h1=1. -/
theorem canonical_source_not_acyclic {h1 : ℕ} (hcanonical : h1=1) : h1≠0 := by omega

end ArithCoh.Parshin.IterationTwentyOne
