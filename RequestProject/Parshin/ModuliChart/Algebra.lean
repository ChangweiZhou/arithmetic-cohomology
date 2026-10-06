module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
@[expose] public section
noncomputable section
open MvPolynomial Matrix
open scoped BigOperators
namespace ArithCoh.Parshin.ModuliChart
abbrev Poly := MvPolynomial (Fin 3) ℚ
@[simp] theorem partial_two (i : Fin 3) : pderiv i (2 : Poly) = 0 :=
  Derivation.map_natCast _ 2
theorem canonical3 (h : 2 < 3) : (⟨2,h⟩ : Fin 3) = 2 := rfl
theorem canonical7_2 (h : 2 < 7) : (⟨2,h⟩ : Fin 7) = 2 := rfl
theorem canonical7_3 (h : 3 < 7) : (⟨3,h⟩ : Fin 7) = 3 := rfl
theorem canonical7_4 (h : 4 < 7) : (⟨4,h⟩ : Fin 7) = 4 := rfl
theorem canonical7_5 (h : 5 < 7) : (⟨5,h⟩ : Fin 7) = 5 := rfl
theorem canonical7_6 (h : 6 < 7) : (⟨6,h⟩ : Fin 7) = 6 := rfl
def central : Poly := X 0 * X 1 * X 2 * (X 0+X 1+X 2)
def perturbation : Fin 6 → Poly := ![
  (X 2*(X 0+X 1+X 2))^2, (X 1*(X 0+X 1+X 2))^2,
  (X 1*X 2)^2, (X 0*(X 0+X 1+X 2))^2, (X 0*X 2)^2, (X 0*X 1)^2]
def node : Fin 6 → Fin 3 → ℚ := ![![0,0,1],![0,1,0],![0,1,-1],![1,0,0],![1,0,-1],![1,-1,0]]
def family (a : Fin 7 → ℚ) : Poly := C (a 0)*central + ∑ e : Fin 6, C (a e.succ)*perturbation e

theorem node_evaluation (e f : Fin 6) : eval (node e) (perturbation f) = if e=f then 1 else 0 := by
  fin_cases e <;> fin_cases f <;> norm_num [node,perturbation,Matrix.cons_val_two,Fin.ext_iff]

theorem off_diagonal_first_jet (e f : Fin 6) (i : Fin 3) (hef : e ≠ f) :
    eval (node e) (pderiv i (perturbation f)) = 0 := by
  fin_cases e <;> fin_cases f <;> fin_cases i <;>
    norm_num [node,perturbation,pderiv_mul,pderiv_pow,Pi.single_apply,Matrix.cons_val_two,Fin.ext_iff,Derivation.map_natCast] at *

theorem central_first_jet (e : Fin 6) : eval (node e) central = 0 ∧
    ∀ i, eval (node e) (pderiv i central) = 0 := by
  constructor
  · fin_cases e <;> norm_num [central,node,Matrix.cons_val_two,Fin.ext_iff]
  · intro i; fin_cases e <;> fin_cases i <;> norm_num [central,node,pderiv_mul,Pi.single_apply,Fin.ext_iff,Matrix.cons_val_two,Fin.ext_iff]

theorem retained_node (a : Fin 7 → ℚ) (e : Fin 6) (ha : a e.succ = 0) :
    eval (node e) (family a) = 0 ∧ ∀ i, eval (node e) (pderiv i (family a)) = 0 := by
  constructor
  · simp [family,map_sum,node_evaluation,(central_first_jet e).1,ha]
  · intro i
    simp only [family,map_add,map_sum,pderiv_mul,pderiv_C,zero_mul,zero_add,
      eval_add,eval_sum,eval_mul,eval_C,(central_first_jet e).2 i,mul_zero,zero_add]
    apply Finset.sum_eq_zero
    intro f hf
    by_cases he : e=f
    · subst f; simp [ha]
    · rw [off_diagonal_first_jet e f i he,mul_zero]

theorem euler_identity (a : Fin 7 → ℚ) :
    ∑ i : Fin 3, X i * pderiv i (family a) = 4*family a := by
  simp only [family,central,perturbation,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one,map_add,map_sum,pderiv_mul,pderiv_pow,pderiv_C,pderiv_X,Pi.single_apply,Fin.reduceFinMk,Fin.isValue,reduceIte,smul_eq_mul,zero_mul,mul_zero,zero_add,add_zero,partial_two]
  norm_num [Fin.succ,Fin.ext_iff]
  simp only [canonical3,canonical7_2,canonical7_3,canonical7_4,canonical7_5,canonical7_6]
  ring

theorem hessian_radial (a : Fin 7 → ℚ) (i : Fin 3) :
    ∑ j : Fin 3, X j * pderiv j (pderiv i (family a)) = 3*pderiv i (family a) := by
  fin_cases i <;> simp only [family,central,perturbation,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one,map_add,map_sum,pderiv_mul,pderiv_pow,pderiv_C,pderiv_X,Pi.single_apply,Fin.reduceFinMk,Fin.isValue,reduceIte,smul_eq_mul,zero_mul,mul_zero,zero_add,add_zero,partial_two]
  all_goals norm_num [Fin.succ,Fin.ext_iff]
  all_goals simp only [canonical3,canonical7_2,canonical7_3,canonical7_4,canonical7_5,canonical7_6]
  all_goals ring

def witness : Fin 7 → ℚ := ![3,-1,-1,9,0,0,0]
def witnessHessian : Matrix (Fin 2) (Fin 2) ℚ := fun i j =>
  eval ![1,1,1] (pderiv (Fin.castLE (by decide) i) (pderiv (Fin.castLE (by decide) j) (family witness)))

theorem witness_singular : eval ![1,1,1] (family witness) = 0 ∧
    ∀ i : Fin 2, eval ![1,1,1] (pderiv (Fin.castLE (by decide) i) (family witness)) = 0 := by
  constructor
  · norm_num [family,witness,central,perturbation,Fin.sum_univ_succ,Matrix.cons_val_two,Fin.ext_iff]
  · intro i; fin_cases i <;> norm_num [family,witness,central,perturbation,Fin.sum_univ_succ,pderiv_mul,pderiv_pow,pderiv_C,Pi.single_apply,Matrix.cons_val_two,Fin.ext_iff,Fin.castLE,Derivation.map_natCast]

theorem witness_hessian : witnessHessian = !![2,-1; -1,-22] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [witnessHessian,family,witness,central,perturbation,Fin.sum_univ_succ,pderiv_mul,pderiv_pow,pderiv_C,Pi.single_apply,Matrix.cons_val_two,Fin.ext_iff,Fin.castLE,Derivation.map_natCast]

theorem witness_hessian_det : witnessHessian.det = -45 := by
  rw [witness_hessian]; norm_num [Matrix.det_fin_two]

/-- Selected coefficients, ordered X4,X2Y2,X2YZ,X2Z2,Y4,Y2Z2,Z4.
The expansion theorem checks these against the actual polynomial. -/
def selected (a : Fin 7 → ℚ) : Fin 7 → ℚ :=
  ![a 4,a 2+a 4+a 6,a 0+2*a 4,a 1+a 4+a 5,a 2,a 1+a 2+a 3,a 1]

theorem full_expansion (a : Fin 7 → ℚ) : family a =
    C (selected a 0)*X 0^4+C (selected a 1)*X 0^2*X 1^2+
    C (selected a 2)*X 0^2*X 1*X 2+C (selected a 3)*X 0^2*X 2^2+
    C (selected a 4)*X 1^4+C (selected a 5)*X 1^2*X 2^2+C (selected a 6)*X 2^4+
    C (2*a 4)*X 0^3*X 1+C (2*a 4)*X 0^3*X 2+
    C (2*a 2)*X 0*X 1^3+C (2*a 2)*X 1^3*X 2+
    C (2*a 1)*X 0*X 2^3+C (2*a 1)*X 1*X 2^3+
    C (a 0+2*a 2)*X 0*X 1^2*X 2+C (a 0+2*a 1)*X 0*X 1*X 2^2 := by
  simp [family,central,perturbation,selected,Fin.sum_univ_succ,map_add,map_mul,map_ofNat]
  ring

theorem selected_injective : Function.Injective selected := by
  intro a b h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  have h3 := congrFun h 3; have h4 := congrFun h 4; have h5 := congrFun h 5; have h6 := congrFun h 6
  simp [selected] at h0 h1 h2 h3 h4 h5 h6
  ext i; fin_cases i <;> simp <;> linarith

def centralHessian (e : Fin 6) : Matrix (Fin 3) (Fin 3) ℚ :=
  fun i j => eval (node e) (pderiv i (pderiv j central))
def nodePair : Fin 6 → Fin 2 → Fin 3 := ![![0,1],![0,2],![0,1],![1,2],![0,1],![0,2]]

theorem central_hessian_minor (e : Fin 6) :
    ((centralHessian e).submatrix (nodePair e) (nodePair e)).det = -1 := by
  fin_cases e <;> simp only [nodePair,Matrix.det_fin_two,Matrix.submatrix_apply,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one,Matrix.cons_val_two]
  all_goals norm_num [centralHessian,central,node,pderiv_mul,pderiv_pow,Pi.single_apply,Matrix.cons_val_two,Fin.ext_iff]

theorem central_hessian_det (e : Fin 6) : (centralHessian e).det = 0 := by
  fin_cases e <;> norm_num [centralHessian,central,node,Matrix.det_fin_three,
    pderiv_mul,pderiv_pow,Pi.single_apply,Matrix.cons_val_two,Fin.ext_iff]

end ArithCoh.Parshin.ModuliChart
