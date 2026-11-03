import RequestProject.Parshin.IterationThirtyFive.EqualityClassification
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyFive
open Polynomial
open ArithCoh.Parshin.IterationThirtyThree

theorem pullback_degrees {u : ℚ[X]} (hu : 0<u.natDegree) :
    (parameterN u).natDegree=3*u.natDegree ∧
    (parameterB u).natDegree=u.natDegree := by
  have hpow : u.natDegree<(u^3).natDegree := by rw [natDegree_pow];omega
  constructor
  · unfold parameterN
    rw [show (1:ℚ[X])=C (1:ℚ) by simp,natDegree_add_C,
      natDegree_sub_eq_left_of_natDegree_lt hpow,natDegree_pow]
  · unfold parameterB
    rw [show (1:ℚ[X])=C (1:ℚ) by simp,natDegree_sub_C]

/-- Converse at the polynomial level: every nonconstant pullback supplies
actual square roots, positive parameter degrees and the excluded factor A≠0. -/
theorem optimal_pullback {u : ℚ[X]} (hu : 0<u.natDegree) :
    0<(parameterN u).natDegree ∧ 0<(parameterB u).natDegree ∧
    factorA (parameterN u) (parameterB u)≠0 ∧
    (squareU u)^2=factorP (parameterN u) (parameterB u) ∧
    (squareV u)^2=factorM (parameterN u) (parameterB u) ∧
    (parameterN u).natDegree=3*(parameterB u).natDegree := by
  have hd := pullback_degrees hu
  have ha : (factorA (parameterN u) (parameterB u)).natDegree=3*u.natDegree := by
    unfold factorA
    rw [show (2:ℚ[X])=C (2:ℚ) by simp [C_ofNat],natDegree_sub_C,
      natDegree_sub_eq_left_of_natDegree_lt (by rw [hd.1,hd.2];omega),hd.1]
  refine ⟨by omega,by omega,?_,(specialization u).2.2.2.1.symm,
    (specialization u).2.2.2.2.symm,by omega⟩
  intro hz
  rw [hz,natDegree_zero] at ha
  omega
end ArithCoh.Parshin.IterationThirtyFive
