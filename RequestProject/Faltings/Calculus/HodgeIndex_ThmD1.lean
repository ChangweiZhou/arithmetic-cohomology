module

/-
  HodgeIndex_ThmD1.lean — the fibre radical is 1-dimensional.

  The zero set of the fibre pairing is the line spanned by the fibre
  (Lemma2b); hence each V_v contributes (r_v − 1) minus signs to the
  signature in Theorem 4d.
-/

public import RequestProject.Faltings.Calculus.HodgeIndex_Interfaces
public import RequestProject.Faltings.Calculus.HodgeIndex_Lemma1b
public import RequestProject.Faltings.Calculus.HodgeIndex_Lemma2b

namespace FaltingsCalculus

open Finset

variable {r : ℕ} (F : FibrePairing r)

/-- Constant coefficient line (the fibre direction). -/
@[expose]
public def constLine : ℝ →ₗ[ℝ] (Fin r → ℝ) where
  toFun c _ := c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

public theorem constLine_injective (hr : 0 < r) :
    Function.Injective (constLine (r := r)) := by
  intro a b hab
  have h := congrFun hab ⟨0, hr⟩
  simpa [constLine] using h

/-- Column sums vanish (symmetry + row sums). -/
public theorem colSum_eq_zero (k : Fin r) : ∑ j, F.M j k = 0 := by
  have h : ∑ j, F.M j k = ∑ j, F.M k j :=
    Finset.sum_congr rfl (fun j _ => F.symm j k)
  rw [h, F.rowSum k]

/-- Radical of the fibre pairing as a submodule. -/
public def radSub : Submodule ℝ (Fin r → ℝ) where
  carrier := {b | ∀ c, fibPair F.M b c = 0}
  add_mem' := fun {a b} ha hb c => by
    show fibPair F.M (a + b) c = 0
    rw [fibPair_add_left (F := F) a b c, ha c, hb c, add_zero]
  zero_mem' := fun c => fibPair_zero_left (F := F) c
  smul_mem' := fun t {b} hb c => by
    show fibPair F.M (t • b) c = 0
    rw [fibPair_smul_left (F := F) t b c, hb c, mul_zero]

/-- The radical is exactly the fibre line. -/
public theorem radSub_eq_range (hc : FibreConnected F.M) (hr : 0 < r) :
    radSub F = LinearMap.range (constLine (r := r)) := by
  apply le_antisymm
  · intro b hb
    have hQ : quadForm F.M b = 0 := by
      have hbb : ∀ c, fibPair F.M b c = 0 := hb
      have h2 := hbb b
      rwa [fibPair_self] at h2
    rcases zeroSet_eq_const (F := F) hc hr hQ with ⟨d, hd⟩
    refine ⟨d, ?_⟩
    show (fun _ => d) = b
    ext j
    exact (hd j).symm
  · intro y hy
    obtain ⟨c, rfl⟩ := hy
    show ∀ w, fibPair F.M (constLine (r := r) c) w = 0
    intro w
    have step : fibPair F.M (fun _ => c) w
        = ∑ k, (c * w k) * (∑ j, F.M j k) := by
      unfold fibPair
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
    have hcc : constLine (r := r) c = (fun _ => c) := rfl
    rw [hcc, step]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [colSum_eq_zero (F := F) k, mul_zero]

/-- Each fibre's radical is 1-dimensional. -/
public theorem finrank_radSub (hc : FibreConnected F.M) (hr : 0 < r) :
    Module.finrank ℝ (radSub F) = 1 := by
  rw [radSub_eq_range F hc hr]
  have hker : LinearMap.ker (constLine (r := r)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (constLine_injective hr)
  have hrn := LinearMap.finrank_range_add_finrank_ker (constLine (r := r))
  rw [hker] at hrn
  have hbot : Module.finrank ℝ ↥(⊥ : Submodule ℝ ℝ) = 0 := by simp
  simp only [Module.finrank_self] at hrn
  omega

end FaltingsCalculus
