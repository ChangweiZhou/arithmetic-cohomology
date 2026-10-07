import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace ArithCoh.Parshin.PrymG3Iteration

abbrev RootVector := Fin 6 → ZMod 2

def transvection (x : RootVector) : RootVector :=
  fun i => if i = 0 then x 0 + x 3 else x i

def symplecticPairing (x y : RootVector) : ZMod 2 :=
  x 0*y 3+x 3*y 0+x 1*y 4+x 4*y 1+x 2*y 5+x 5*y 2

theorem transvection_zero : transvection 0 = 0 := by
  funext i; simp [transvection]

theorem transvection_add (x y : RootVector) :
    transvection (x+y) = transvection x+transvection y := by
  funext i
  by_cases hi : i = 0 <;> simp [transvection,hi,add_add_add_comm]

theorem transvection_involutive : Function.Involutive transvection := by
  intro x
  funext i
  by_cases hi : i = 0
  · subst i
    simp [transvection,Fin.ext_iff,add_assoc,←two_mul,show (2:ZMod 2)=0 by decide]
  · simp [transvection,hi]

theorem transvection_symplectic (x y : RootVector) :
    symplecticPairing (transvection x) (transvection y) = symplecticPairing x y := by
  simp [symplecticPairing,transvection,Fin.ext_iff]
  have h : (2:ZMod 2)=0 := by decide
  linear_combination (x 3*y 3)*h

def RootLabel := {x : RootVector // x ≠ 0}
instance : Fintype RootLabel := inferInstanceAs (Fintype {x : RootVector // x ≠ 0})
instance : DecidableEq RootLabel := inferInstanceAs (DecidableEq {x : RootVector // x ≠ 0})

def rootTransvection (x : RootLabel) : RootLabel :=
  ⟨transvection x.val,fun h => x.property (by
    have hh := congrArg transvection h
    simpa [transvection_involutive x.val,transvection_zero] using hh)⟩

theorem rootTransvection_involutive : Function.Involutive rootTransvection := by
  intro x
  apply Subtype.ext
  exact transvection_involutive x.val

def FixedLabel := {x : RootLabel // rootTransvection x = x}
def PairRepresentative := {x : RootLabel // x.val 3 = 1 ∧ x.val 0 = 0}
instance : Fintype FixedLabel := inferInstanceAs (Fintype {x : RootLabel // rootTransvection x = x})
instance : Fintype PairRepresentative := inferInstanceAs
  (Fintype {x : RootLabel // x.val 3 = 1 ∧ x.val 0 = 0})

/-- Kernel-checked finite enumeration, not native_decide or an external census. -/
theorem root_label_count : Fintype.card RootLabel = 63 := by decide
theorem fixed_label_count : Fintype.card FixedLabel = 31 := by decide
theorem pair_representative_count : Fintype.card PairRepresentative = 16 := by decide

end ArithCoh.Parshin.PrymG3Iteration
