import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.Petri_branch
variable {R : Type*} [CommRing R]

def pencilQuartic (a x y z : R) : R :=
  (a+1)*(x*z-y^2)^2+a*(x^4+y^4+z^4)

theorem centre_values (a i c : R) (hi : i^2=-1) (hc : c^2=2) :
    pencilQuartic a i 0 1=a-1 ∧ pencilQuartic a 1 0 1=3*a+1 ∧
    pencilQuartic a 0 1 0=2*a+1 ∧ pencilQuartic a (-1) c 1=3*(5*a+3) := by
  have hi4 : i^4=1 := by calc i^4=(i^2)^2 := by ring
                                             _=1 := by rw [hi];ring
  have hc4 : c^4=4 := by calc c^4=(c^2)^2 := by ring
                                             _=4 := by rw [hc];ring
  constructor
  · simp [pencilQuartic,hi,hi4] <;> ring
  constructor
  · simp [pencilQuartic] <;> ring
  constructor
  · simp [pencilQuartic] <;> ring
  · simp [pencilQuartic,hc,hc4] <;> ring

def factorSlope : Fin 4→R := ![1,3,2,5]
def factorConstant : Fin 4→R := ![-1,1,1,3]
def centreFactor (a : R) (j : Fin 4) : R := factorSlope j*a+factorConstant j

lemma factor_cross_determinants {K : Type*} [Field K]
    (h2 : (2:K)≠0) (h3 : (3:K)≠0) (i j : Fin 4) (hij : i≠j) :
    factorSlope (R:=K) i*factorConstant j-factorSlope j*factorConstant i≠0 := by
  have h4 : (4:K)≠0 := by convert pow_ne_zero 2 h2 using 1 <;> ring
  have h8 : (8:K)≠0 := by convert pow_ne_zero 3 h2 using 1 <;> ring
  fin_cases i <;> fin_cases j
  all_goals try {norm_num at hij}
  all_goals norm_num [factorSlope,factorConstant,Matrix.cons_val_two,Matrix.cons_val_three]
  all_goals first | exact h3 | exact h4 | exact h8 |
    exact neg_ne_zero.mpr h3 | exact neg_ne_zero.mpr h4 | exact neg_ne_zero.mpr h8

/-- No placewise choice is made: at most one of the four explicit factor
values vanishes, over every field of characteristic different from 2 and 3. -/
theorem at_most_one_centre_factor {K : Type*} [Field K]
    (h2 : (2:K)≠0) (h3 : (3:K)≠0) (a : K) (i j : Fin 4)
    (hi : centreFactor a i=0) (hj : centreFactor a j=0) : i=j := by
  by_contra hij
  apply factor_cross_determinants h2 h3 i j hij
  unfold centreFactor at hi hj
  linear_combination factorSlope i*hj-factorSlope j*hi

end ArithCoh.Parshin.Petri_branch
