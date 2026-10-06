module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Envelope

/-- Balanced redundant detectors suffice for averaging; no matroid basis
exchange axiom is needed or assumed. -/
theorem balanced_detector_bound {B E : Type*} [Fintype B] [Nonempty B] [Fintype E]
    [DecidableEq E] (support : B → Finset E) (l : E → ℝ) (k : ℕ)
    (hbalance : ∀ e, ∑ b : B, (if e ∈ support b then (1 : ℝ) else 0) = k) :
    ∃ b : B, (Fintype.card B : ℝ) * (∑ e ∈ support b, l e) ≤ k * ∑ e, l e := by
  classical
  let cost (b : B) : ℝ := ∑ e ∈ support b, l e
  obtain ⟨b,_,hb⟩ := Finset.exists_min_image (Finset.univ : Finset B) cost Finset.univ_nonempty
  have hsum : ∑ b : B, cost b = k * ∑ e, l e := by
    change (∑ b : B, ∑ e ∈ support b, l e) = _
    have he (b : B) : (∑ e ∈ support b, l e) = ∑ e : E, if e ∈ support b then l e else 0 := by
      rw [← Finset.sum_filter]
      simp
    simp_rw [he]
    rw [Finset.sum_comm]
    calc (∑ e : E, ∑ b : B, if e ∈ support b then l e else 0) =
        ∑ e : E, (∑ b : B, if e ∈ support b then (1 : ℝ) else 0) * l e := by
          apply Finset.sum_congr rfl
          intro e _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro b _
          split_ifs <;> simp
      _ = ∑ e : E, (k : ℝ) * l e := by simp_rw [hbalance]
      _ = k * ∑ e, l e := (Finset.mul_sum _ _ _).symm
  refine ⟨b,?_⟩
  have hm : ∑ _ : B, cost b ≤ ∑ t : B, cost t :=
    Finset.sum_le_sum (fun t _ => hb t (Finset.mem_univ t))
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hsum] using hm
end ArithCoh.Parshin.Envelope
