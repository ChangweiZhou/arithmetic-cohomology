module

public import RequestProject.Jorgenson.ForwardSquarePositiveHeatDefinitionsCore
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-! Ten exact existing generic spectral-control declarations.
The original record fields and all generic proof bodies are preserved.
Previously moved spectralTrace, ZeroIndex and PositiveIndex remain singly
owned by their accepted definition cores. Concrete producers must supply
every record field. UNCOMPILED source proposal. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*}

structure SpectralControl (eigenvalue : ι → ℝ) where
  eigenvalue_nonneg : ∀ i, 0 ≤ eigenvalue i
  heat_summable : ∀ t : ℝ, 0 < t → Summable (fun i => Real.exp (-t * eigenvalue i))
  time : ℝ
  time_pos : 0 < time
  growth : ℝ
  growth_nonneg : 0 ≤ growth
  trace_le : ∀ t : ℝ, 0 < t → t ≤ time → spectralTrace eigenvalue t ≤ growth / t

theorem SpectralControl.positive_eigenvalue {eigenvalue : ι → ℝ}
    (S : SpectralControl eigenvalue) (i : PositiveIndex eigenvalue) :
    0 < eigenvalue i.val :=
  lt_of_le_of_ne (S.eigenvalue_nonneg i.val) (Ne.symm i.property)

theorem SpectralControl.zeroIndex_finite {eigenvalue : ι → ℝ}
    (S : SpectralControl eigenvalue) : Finite (ZeroIndex eigenvalue) := by
  have hs := (S.heat_summable 1 (by norm_num)).subtype {i | eigenvalue i = 0}
  have hconst : Summable (fun _ : ZeroIndex eigenvalue => (1 : ℝ)) := by
    convert hs using 1
    funext i
    simp only [Function.comp_apply,i.property,mul_zero,Real.exp_zero]
  exact Finite.of_summable_const (by norm_num : (0 : ℝ) < 1) hconst

theorem SpectralControl.positive_heat_summable {eigenvalue : ι → ℝ}
    (S : SpectralControl eigenvalue) {t : ℝ} (ht : 0 < t) :
    Summable (fun i : PositiveIndex eigenvalue => Real.exp (-t * eigenvalue i.val)) :=
  (S.heat_summable t ht).subtype {i | eigenvalue i ≠ 0}

theorem SpectralControl.trace_eq_zeroModes_add_positive {eigenvalue : ι → ℝ}
    (S : SpectralControl eigenvalue) {t : ℝ} (ht : 0 < t) :
    spectralTrace eigenvalue t = (Nat.card (ZeroIndex eigenvalue) : ℝ) +
      ∑' i : PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val) := by
  classical
  letI : Finite (ZeroIndex eigenvalue) := S.zeroIndex_finite
  letI : Fintype (ZeroIndex eigenvalue) := Fintype.ofFinite _
  have hzero (i : ZeroIndex eigenvalue) : Real.exp (-t * eigenvalue i.val) = 1 := by
    rw [i.property,mul_zero,Real.exp_zero]
  have hsumzero : (∑' i : ZeroIndex eigenvalue, Real.exp (-t * eigenvalue i.val)) =
      (Nat.card (ZeroIndex eigenvalue) : ℝ) := by
    simp only [hzero,tsum_fintype,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]
  have hsplit := (S.heat_summable t ht).tsum_subtype_add_tsum_subtype_compl
    {i | eigenvalue i = 0}
  change (∑' i : ZeroIndex eigenvalue, Real.exp (-t * eigenvalue i.val)) +
    (∑' i : PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val)) =
      spectralTrace eigenvalue t at hsplit
  rw [hsumzero] at hsplit
  exact hsplit.symm

variable {eigenvalue : ι → ℝ}

def BoundedIndex (eigenvalue : ι → ℝ) (R : ℝ) := {i : ι // eigenvalue i ≤ R}

theorem SpectralControl.boundedIndex_finite (S : SpectralControl eigenvalue) (R : ℝ) :
    Finite (BoundedIndex eigenvalue R) := by
  have hs := (S.heat_summable 1 (by norm_num)).subtype {i | eigenvalue i ≤ R}
  have hconst : Summable (fun _ : BoundedIndex eigenvalue R => Real.exp (-R)) := by
    apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) _ hs
    intro i
    apply Real.exp_le_exp.mpr
    simpa only [neg_mul,one_mul,Function.comp_apply] using neg_le_neg i.property
  exact Finite.of_summable_const (Real.exp_pos _) hconst

theorem SpectralControl.exists_positive_gap (S : SpectralControl eigenvalue) :
    ∃ gap > 0, ∀ i : PositiveIndex eigenvalue, gap ≤ eigenvalue i.val := by
  classical
  have hb : {i : ι | eigenvalue i ≤ 1}.Finite :=
    Set.finite_coe_iff.mp (S.boundedIndex_finite 1)
  have hs : {i : PositiveIndex eigenvalue | eigenvalue i.val ≤ 1}.Finite :=
    hb.preimage (f := fun i : PositiveIndex eigenvalue => i.val)
      (fun _ _ _ _ h => Subtype.ext h)
  let s : Finset (PositiveIndex eigenvalue) := hs.toFinset
  by_cases hn : s.Nonempty
  · obtain ⟨i, hi, hmin⟩ := s.exists_min_image (fun i => eigenvalue i.val) hn
    refine ⟨min 1 (eigenvalue i.val), lt_min (by norm_num) (S.positive_eigenvalue i), ?_⟩
    intro j
    by_cases hj : eigenvalue j.val ≤ 1
    · exact (min_le_right _ _).trans (hmin j (hs.mem_toFinset.mpr hj))
    · exact (min_le_left _ _).trans (le_of_lt (lt_of_not_ge hj))
  · refine ⟨1, by norm_num, ?_⟩
    intro i
    by_contra hi
    exact hn ⟨i, hs.mem_toFinset.mpr (le_of_lt (lt_of_not_ge hi))⟩

theorem SpectralControl.positive_heat_decay (S : SpectralControl eigenvalue)
    {gap t u : ℝ} (hgap : ∀ i : PositiveIndex eigenvalue, gap ≤ eigenvalue i.val)
    (hu : 0 < u) (hut : u ≤ t) :
    (∑' i : PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val)) ≤
      Real.exp (-(t-u)*gap) *
        (∑' i : PositiveIndex eigenvalue, Real.exp (-u * eigenvalue i.val)) := by
  have ht : 0 < t := hu.trans_le hut
  have hdom : Summable (fun i : PositiveIndex eigenvalue =>
      Real.exp (-(t-u)*gap) * Real.exp (-u * eigenvalue i.val)) :=
    (S.positive_heat_summable hu).mul_left _
  calc
    _ ≤ ∑' i : PositiveIndex eigenvalue,
        Real.exp (-(t-u)*gap) * Real.exp (-u * eigenvalue i.val) := by
      apply (S.positive_heat_summable ht).tsum_le_tsum _ hdom
      intro i
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonpos_left (hgap i) (neg_nonpos.mpr (sub_nonneg.mpr hut))
      nlinarith
    _ = _ := tsum_mul_left

theorem SpectralControl.trace_continuousOn (S : SpectralControl eigenvalue) :
    ContinuousOn (spectralTrace eigenvalue) (Ioi 0) := by
  intro t ht
  have hc : ContinuousOn (spectralTrace eigenvalue) (Ici (t / 2)) := by
    apply continuousOn_tsum (fun i => (show Continuous (fun u : ℝ => Real.exp (-u * eigenvalue i))
      from by fun_prop).continuousOn) (S.heat_summable (t / 2) (half_pos ht))
    intro i u hu
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hu) (S.eigenvalue_nonneg i)
  exact (hc.continuousAt (Ici_mem_nhds (half_lt_self ht))).continuousWithinAt

end ArithCoh.Jorgenson.ForwardHeatZeta
