module

/-
  HodgeIndex_ThmAB.lean — Theorem 4a and 4b.

  4a: the intersection form is NSD on each V_v, radical = span(F_v).
  4b: NSD on V = ⊕_v V_v (the V_v's are perpendicular — built into the
  block-diagonal totalPair).
-/

public import RequestProject.Faltings.Calculus.HodgeIndex_Interfaces
public import RequestProject.Faltings.Calculus.HodgeIndex_Lemma1b
public import RequestProject.Faltings.Calculus.HodgeIndex_Lemma2b

namespace FaltingsCalculus

open Finset

/-- Theorem 4a, NSD part. -/
public theorem hodge4a_nsd {r : ℕ} (F : FibrePairing r) (b : Fin r → ℝ) :
    fibPair F.M b b ≤ 0 :=
  fibPair_nonpos F b

/-- Theorem 4a, radical part: square zero ⟺ multiple of the fibre. -/
public theorem hodge4a_radical {r : ℕ} (F : FibrePairing r)
    (hc : FibreConnected F.M) (hr : 0 < r) (b : Fin r → ℝ)
    (h : fibPair F.M b b = 0) : ∃ d : ℝ, ∀ j, b j = d := by
  rw [fibPair_self] at h
  exact zeroSet_eq_const F hc hr h

/-- Theorem 4b: NSD on the direct sum V = ⊕_v V_v. -/
public theorem hodge4b (F : FibreFamily) (b : TotalFibre F) :
    totalPair F b b ≤ 0 := by
  unfold totalPair
  apply Finset.sum_nonpos
  intro v _
  exact fibPair_nonpos (F.fibre v) (b v)

end FaltingsCalculus
