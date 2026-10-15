module

/-
  HodgeIndex_Lemma2b.lean — the radical is the fibre line (Thm 4a, p.408).

  Vanishing of the form forces the coefficient vector constant along the
  connected fibre; hence the zero set is exactly the constant vectors —
  the multiples of F_v = Σ a_j C_j.
-/

public import RequestProject.Faltings.Calculus.HodgeIndex_Lemma2

namespace FaltingsCalculus

variable {r : ℕ} (F : FibrePairing r)

/-- Vanishing forces b constant on the whole connected fibre. -/
public theorem all_eq_of_quadForm_eq_zero (hc : FibreConnected F.M)
    {b : Fin r → ℝ} (hQ : quadForm F.M b = 0) : ∀ j k, b j = b k := by
  have key : ∀ {x y : Fin r},
      Relation.ReflTransGen (FibreAdjacent F.M) x y → b x = b y := by
    intro x y h
    induction h using Relation.ReflTransGen.rec with
    | refl => rfl
    | tail _ hadj ih =>
        exact ih.trans (adj_eq_of_quadForm_eq_zero F hQ hadj.1 hadj.2)
  exact fun j k => key (hc j k)

/-- Theorem 4a, second half: zero set = constant vectors (multiples of F_v). -/
public theorem zeroSet_eq_const (hc : FibreConnected F.M) (hr : 0 < r)
    {b : Fin r → ℝ} (hQ : quadForm F.M b = 0) :
    ∃ d : ℝ, ∀ j, b j = d := by
  refine ⟨b ⟨0, hr⟩, fun j => ?_⟩
  exact all_eq_of_quadForm_eq_zero F hc hQ j ⟨0, hr⟩

/-- The converse: constant vectors (multiples of F_v) have square zero. -/
public theorem quadForm_const_eq_zero (d : ℝ) :
    quadForm F.M (fun _ => d) = 0 := by
  rw [quadForm_eq_neg_half F]
  have h : ∑ j, ∑ k, ((fun _ => d) j - (fun _ => d) k) ^ 2 * F.M j k = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    simp
  rw [h, mul_zero]

end FaltingsCalculus
