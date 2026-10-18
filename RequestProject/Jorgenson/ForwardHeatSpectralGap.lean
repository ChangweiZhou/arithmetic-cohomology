module

public import RequestProject.Jorgenson.ForwardHeatSpectralCounting
public import Mathlib.Data.Finset.Max

public import Mathlib.Tactic.Linarith

/-! A positive spectral gap and exponential heat decay, obtained from the
actual heat summability rather than imposed as additional spectral data. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*} {eigenvalue : ι → ℝ}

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

theorem SpectralControl.exists_positive_heat_decay (S : SpectralControl eigenvalue) :
    ∃ gap > 0, ∀ t : ℝ, 1 ≤ t →
      (∑' i : PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val)) ≤
        Real.exp (-(t-1)*gap) *
          (∑' i : PositiveIndex eigenvalue, Real.exp (-eigenvalue i.val)) := by
  obtain ⟨gap,hgap,hbound⟩ := S.exists_positive_gap
  refine ⟨gap,hgap,fun t ht => ?_⟩
  simpa only [neg_mul,one_mul] using S.positive_heat_decay hbound (by norm_num : (0 : ℝ) < 1) ht

end ArithCoh.Jorgenson.ForwardHeatZeta
