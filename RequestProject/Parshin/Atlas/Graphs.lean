module
public import RequestProject.Parshin.Atlas.Algebra
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Atlas

def loopResistance (x : ℝ) := x*(1-x)
def incidentResistance (x : ℝ) := x-x^2/2
def oppositeResistance (x : ℝ) := 1/2+x*(1-x)/2

theorem loop_derivative (x : ℝ) : HasDerivAt loopResistance (1-2*x) x := by
  unfold loopResistance
  convert (hasDerivAt_id x).mul ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)) using 1 <;> dsimp <;> ring

theorem incident_derivative (x : ℝ) : HasDerivAt incidentResistance (1-x) x := by
  unfold incidentResistance
  convert (hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).div_const 2) using 1 <;> dsimp <;> ring

theorem opposite_derivative (x : ℝ) : HasDerivAt oppositeResistance (1/2-x) x := by
  unfold oppositeResistance
  convert (hasDerivAt_const x (1/2:ℝ)).add
    (((hasDerivAt_id x).mul ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))).div_const 2) using 1 <;> dsimp <;> ring

theorem loop_integral : (∫ x : ℝ in 0..1, (1-2*x)^2) = 1/3 := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => x-2*x^2+4/3*x^3) (a := 0) (b := 1)
    (f' := fun x => (1-2*x)^2) ?_ ?_
  · norm_num at hi ⊢; exact hi
  · intro x hx
    convert ((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).const_mul 2)).add
      (((hasDerivAt_id x).pow 3).const_mul (4/3:ℝ)) using 1 <;> dsimp <;> ring
  · exact (by fun_prop : Continuous (fun x : ℝ => (1-2*x)^2)).intervalIntegrable _ _

theorem incident_integral : (∫ x : ℝ in 0..1, (1-x)^2) = 1/3 := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => x-x^2+1/3*x^3) (a := 0) (b := 1)
    (f' := fun x => (1-x)^2) ?_ ?_
  · norm_num at hi ⊢; exact hi
  · intro x hx
    convert ((hasDerivAt_id x).sub ((hasDerivAt_id x).pow 2)).add
      (((hasDerivAt_id x).pow 3).const_mul (1/3:ℝ)) using 1 <;> dsimp <;> ring
  · exact (by fun_prop : Continuous (fun x : ℝ => (1-x)^2)).intervalIntegrable _ _

theorem opposite_integral : (∫ x : ℝ in 0..1, (1/2-x)^2) = 1/12 := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => 1/4*x-1/2*x^2+1/3*x^3) (a := 0) (b := 1)
    (f' := fun x => (1/2-x)^2) ?_ ?_
  · norm_num at hi ⊢; exact hi
  · intro x hx
    convert (((hasDerivAt_id x).const_mul (1/4:ℝ)).sub
      (((hasDerivAt_id x).pow 2).const_mul (1/2:ℝ))).add
      (((hasDerivAt_id x).pow 3).const_mul (1/3:ℝ)) using 1 <;> dsimp <;> ring
  · exact (by fun_prop : Continuous (fun x : ℝ => (1/2-x)^2)).intervalIntegrable _ _

def graphEpsilon (τ θ : ℝ) := 8/3*τ+1/6*θ

theorem loop_constants :
    1/4*(∫ x : ℝ in 0..1, (1-2*x)^2) = 1/12 ∧
    graphEpsilon (1/12) 0 = 2/9 ∧ 1+graphEpsilon (1/12) 0 = 11/9 := by
  rw [loop_integral]; norm_num [graphEpsilon]

theorem k4_constants :
    1/4*(3*(∫ x : ℝ in 0..1, (1-x)^2)+3*(∫ x : ℝ in 0..1, (1/2-x)^2)) = 5/16 ∧
    graphEpsilon (5/16) 6 = 11/6 ∧ 6+graphEpsilon (5/16) 6 = 47/6 := by
  rw [incident_integral,opposite_integral]; norm_num [graphEpsilon]

def laplacian : Matrix (Fin 4) (Fin 4) ℚ := fun i j => if i=j then 3 else -1
def pseudoInverse : Matrix (Fin 4) (Fin 4) ℚ := fun i j => if i=j then 3/16 else -1/16

theorem k4_pseudoInverse : laplacian*pseudoInverse*laplacian = laplacian ∧
    pseudoInverse*laplacian*pseudoInverse = pseudoInverse := by
  decide +kernel

theorem k4_vertex_resistance {i j : Fin 4} (h : i ≠ j) :
    pseudoInverse i i+pseudoInverse j j-2*pseudoInverse i j = 1/2 := by
  simp [pseudoInverse,h]; norm_num

theorem k4_theta : (∑ i : Fin 4, ∑ j : Fin 4, if i=j then (0:ℚ) else 1/2) = 6 := by
  decide +kernel
end ArithCoh.Parshin.Atlas
