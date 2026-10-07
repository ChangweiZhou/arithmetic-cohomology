import Mathlib.Algebra.Group.Torsion
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
open scoped BigOperators
namespace ArithCoh.Parshin.PrymMechanismAudit

/-- A literal finite six-bit group, not a constructed Jacobian torsion scheme. -/
abbrev Bits := Fin 6 → ZMod 2

def nonzeroBits : Finset Bits := Finset.univ.filter (fun x => x≠0)

theorem all_root_sum_zero : (∑ x ∈ nonzeroBits, x)=0 := by decide +kernel

theorem active_coordinate_count : (nonzeroBits.filter (fun x => x 0≠0)).card=32 := by
  decide +kernel

/-- The nonadditive 0/1 lift has nonzero square/indicator average. This is a
countertest of the GROUP-SUM inference, not a model of the geometric V_eta. -/
theorem lifted_coordinate_average :
    (∑ x ∈ nonzeroBits, if x 0≠0 then (1:ℝ) else 0)=32 := by
  rw [Finset.sum_boole]
  norm_cast

/-- Conversely, a genuine bi-additive pairing of an actually square-trivial
root into a torsion-free group kills each self-pairing individually. Geometry
must supply these hypotheses; vertical extensions need not satisfy them. -/
theorem square_trivial_bilinear_pairing_zero {A C : Type*} [AddCommGroup A]
    [IsAddTorsionFree A] [AddCommGroup C] (B : C →+ C →+ A) (root : C)
    (hroot : (2:ℤ) • root=0) : B root root=0 := by
  have hp : (2:ℤ) • B root root=0 := by
    calc
      _ = B ((2:ℤ) • root) root := by simp only [map_zsmul, AddMonoidHom.zsmul_apply]
      _ = 0 := by simp [hroot]
  apply zsmul_right_injective (by norm_num : (2:ℤ)≠0)
  simpa using hp

/-- Even for a genuine real quadratic form, a zero vector sum controls cross
terms too, so its sum of self-pairings need not vanish. -/
theorem zero_sum_nonzero_quadratic_average :
    (∑ i : Fin 3, (![1,1,-2] : Fin 3 → ℝ) i)=0 ∧
    (∑ i : Fin 3, ((![1,1,-2] : Fin 3 → ℝ) i)^2)=6 := by
  norm_num [Fin.sum_univ_succ]

end ArithCoh.Parshin.PrymMechanismAudit
