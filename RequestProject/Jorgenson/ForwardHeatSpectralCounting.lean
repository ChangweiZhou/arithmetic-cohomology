module

public import RequestProject.Jorgenson.ForwardHeatZetaInterface

public import Mathlib.Tactic.Ring

/-! Spectral counting from the proved heat bound. This retains the full
multiplicity index and requires neither a chosen ordering of eigenvalues nor
a new variational comparison. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*} {eigenvalue : ι → ℝ}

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

theorem SpectralControl.boundedIndex_heat_bound (S : SpectralControl eigenvalue)
    (R : ℝ) {t : ℝ} (ht : 0 < t) :
    (Nat.card (BoundedIndex eigenvalue R) : ℝ) * Real.exp (-t*R) ≤
      spectralTrace eigenvalue t := by
  classical
  letI : Finite (BoundedIndex eigenvalue R) := S.boundedIndex_finite R
  letI : Fintype (BoundedIndex eigenvalue R) := Fintype.ofFinite _
  have hs := (S.heat_summable t ht).subtype {i | eigenvalue i ≤ R}
  calc
    _ = ∑ i : BoundedIndex eigenvalue R, Real.exp (-t*R) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ ∑ i : BoundedIndex eigenvalue R, Real.exp (-t*eigenvalue i.val) := by
      apply Finset.sum_le_sum
      intro i _
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left i.property (neg_nonpos.mpr ht.le))
    _ = ∑' i : BoundedIndex eigenvalue R, Real.exp (-t*eigenvalue i.val) :=
      (tsum_fintype _).symm
    _ ≤ spectralTrace eigenvalue t := by
      exact hs.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun _ _ => (Real.exp_pos _).le) (fun _ => le_rfl) (S.heat_summable t ht)

/-- The counting bound holds above the explicit heat-window threshold. -/
theorem SpectralControl.boundedIndex_card_le (S : SpectralControl eigenvalue)
    {R : ℝ} (hR : 0 < R) (hwindow : R⁻¹ ≤ S.time) :
    (Nat.card (BoundedIndex eigenvalue R) : ℝ) ≤ Real.exp 1 * S.growth * R := by
  have hcount := S.boundedIndex_heat_bound R (inv_pos.mpr hR)
  have htrace := S.trace_le R⁻¹ (inv_pos.mpr hR) hwindow
  have hexponent : -R⁻¹ * R = -1 := by rw [neg_mul,inv_mul_cancel₀ hR.ne']
  rw [hexponent] at hcount
  rw [div_inv_eq_mul] at htrace
  have h := mul_le_mul_of_nonneg_right (hcount.trans htrace) (Real.exp_pos 1).le
  have he : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  calc
    _ = ((Nat.card (BoundedIndex eigenvalue R) : ℝ) * Real.exp (-1)) * Real.exp 1 := by
      rw [mul_assoc,he,mul_one]
    _ ≤ (S.growth * R) * Real.exp 1 := h
    _ = _ := by ring

end ArithCoh.Jorgenson.ForwardHeatZeta
