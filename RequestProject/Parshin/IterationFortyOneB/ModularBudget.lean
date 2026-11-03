import RequestProject.Parshin.IterationForty.QuarticAlgebra
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationFortyOneB
open ArithCoh.Parshin.IterationForty

/-- Compatibility of the proposed chi9 scalar expression under actual weighted
coordinate/frame scaling. This does not identify it with a modular section. -/
theorem weighted_section_invariance {K : Type*} [Field K]
    (a b c frame u : K) (hu : u≠0) :
    quarticDiscriminant (u^6*a) (u^9*b) (u^12*c)^2*(frame/u^8)^9=
      quarticDiscriminant a b c^2*frame^9 := by
  have hs := discriminant_weighted_scaling a b c (u^3)
  simp only [←pow_mul] at hs
  norm_num only [Nat.reduceMul] at hs
  rw [hs]
  field_simp [hu]

/-- The order-three expression is derived from the actual local factors, not
just the arithmetic 2*6-9. The stable-frame identification remains geometric. -/
theorem collision_section_factor {K : Type*} [Field K] (unit frame s : K) (hs : s≠0) :
    (unit*s^6)^2*(frame/s)^9=unit^2*frame^9*s^3 := by
  field_simp [hs]

/-- chi9 and Noether compared on the same arithmetic model. -/
theorem chi9_defect_identity {h W D delta error c : ℝ}
    (hchi : 9*h=3*D+error) (hN : 12*h=W+D+delta+c) :
    W-3*(D+delta)=(4/3)*error-4*delta-c := by linarith

theorem chi9_defect_bound {h W D delta error c E B : ℝ}
    (hchi : 9*h=3*D+error) (hN : 12*h=W+D+delta+c)
    (he : |error|≤E) (hd : |delta|≤B) :
    |W-3*(D+delta)|≤(4/3)*E+4*B+|c| := by
  rw [chi9_defect_identity hchi hN]
  have h1 := abs_sub_le ((4/3)*error) 0 (4*delta)
  have h2 := abs_sub_le ((4/3)*error-4*delta) 0 c
  simp only [sub_zero,zero_sub,abs_neg,abs_mul] at h1 h2
  norm_num at h1 h2
  linarith

/-- Finite continuous log model-norms on a compact parameter set. Actual
stable-moduli metrics, nonvanishing and descent must supply the arguments. -/
theorem compact_nonvanishing_metric_bound {P : Type*} [TopologicalSpace P]
    {S : Set P} (hS : IsCompact S) (norm : P→ℝ) (hc : ContinuousOn norm S)
    (hn : ∀p∈S, norm p≠0) : ∃ C : ℝ, ∀p∈S, |-Real.log (norm p)|≤C := by
  have hlog : ContinuousOn (fun p=>-Real.log (norm p)) S := (hc.log hn).neg
  obtain ⟨C,hC⟩ := hS.bddAbove_image hlog.abs
  exact ⟨C,fun p hp=>hC ⟨p,hp,rfl⟩⟩
end ArithCoh.Parshin.IterationFortyOneB
