import Mathlib.NumberTheory.Padics.ProperSpace
import RequestProject.Parshin.IterationTwentySeven.CompactNorm

/-! The actual compact 2-adic coset 3+8 Z_2. Geometric moduli and model norm
functions are not constructed by this elementary topological producer. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwentySeven

def dyadicParameterSet : Set ℤ_[2] := Set.range (fun v : ℤ_[2] => 3+8*v)

theorem dyadicParameterSet_compact : IsCompact dyadicParameterSet := by
  exact isCompact_range (by fun_prop)

theorem dyadicParameterSet_nonempty : dyadicParameterSet.Nonempty :=
  ⟨3,0,by simp⟩

theorem progression_mem_dyadic (k : ℕ) :
    ((24*k+3:ℕ):ℤ_[2])∈dyadicParameterSet := by
  refine ⟨(3*k:ℕ),?_⟩
  push_cast
  ring

/-- An actual residue-ring computation for every 2-adic parameter. -/
theorem dyadic_square_residue {u : ℤ_[2]} (hu : u∈dyadicParameterSet) :
    PadicInt.toZModPow 4 (u^2) = (9 : ZMod 16) := by
  obtain ⟨v,rfl⟩ := hu
  simp only [map_pow,map_add,map_mul,map_ofNat]
  have hr : ∀ z : ZMod 16,(3+8*z)^2=9 := by
    intro z
    have h48 : (48:ZMod 16)=0 := by decide
    have h64 : (64:ZMod 16)=0 := by decide
    calc
      _ = 9+z*48+z^2*64 := by ring
      _ = _ := by rw [h48,h64]; ring
  exact hr _

theorem dyadic_bad_factors_nonzero {u : ℤ_[2]} (hu : u∈dyadicParameterSet) :
    u^2-2≠0 ∧ u^2-1≠0 ∧ 3*u^2-2≠0 ∧ u^2+2≠0 := by
  have h := dyadic_square_residue hu
  have h1 : PadicInt.toZModPow 4 (u^2-2)=(7:ZMod 16) := by rw [map_sub,map_ofNat,h]; decide
  have h2 : PadicInt.toZModPow 4 (u^2-1)=(8:ZMod 16) := by rw [map_sub,map_one,h]; decide
  have h3 : PadicInt.toZModPow 4 (3*u^2-2)=(9:ZMod 16) := by rw [map_sub,map_mul,map_ofNat,map_ofNat,h]; decide
  have h4 : PadicInt.toZModPow 4 (u^2+2)=(11:ZMod 16) := by rw [map_add,map_ofNat,h]; decide
  constructor
  · intro hz; rw [hz,map_zero] at h1; exact (by decide : (0:ZMod 16)≠7) h1
  constructor
  · intro hz; rw [hz,map_zero] at h2; exact (by decide : (0:ZMod 16)≠8) h2
  constructor
  · intro hz; rw [hz,map_zero] at h3; exact (by decide : (0:ZMod 16)≠9) h3
  · intro hz; rw [hz,map_zero] at h4; exact (by decide : (0:ZMod 16)≠11) h4

theorem dyadic_model_log_bound (norm : ℤ_[2] → ℝ)
    (hc : ContinuousOn norm dyadicParameterSet)
    (hp : ∀ u∈dyadicParameterSet,0<norm u) :
    ∃ C : ℝ,0≤C ∧ ∀ k : ℕ, |Real.log (norm ((24*k+3:ℕ):ℤ_[2]))|≤C := by
  obtain ⟨C,hC,h⟩ := compact_positive_log_bound dyadicParameterSet_compact hc hp
  exact ⟨C,hC,fun k => h _ (progression_mem_dyadic k)⟩

end ArithCoh.Parshin.IterationTwentySeven
