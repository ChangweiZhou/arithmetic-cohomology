import RequestProject.Parshin.IterationEighteen.LowDegreeQuotient
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace ArithCoh.Parshin.IterationEighteen
variable {R : Type*} [CommRing R]

def quadExponent : Fin 6 → (Fin 3 →₀ ℕ) :=
  ![Finsupp.single 0 2,Finsupp.single 0 1+Finsupp.single 1 1,
    Finsupp.single 0 1+Finsupp.single 2 1,Finsupp.single 1 2,
    Finsupp.single 1 1+Finsupp.single 2 1,Finsupp.single 2 2]

theorem quad_degree (i : Fin 6) : (quadExponent i).degree=2 := by
  fin_cases i <;> simp [quadExponent,Finsupp.degree_eq_sum,Fin.sum_univ_succ]

theorem quad_exponent_injective : Function.Injective quadExponent := by
  intro i j h
  have h0 := congrArg (fun d : Fin 3 →₀ ℕ => d 0) h
  have h1 := congrArg (fun d : Fin 3 →₀ ℕ => d 1) h
  have h2 := congrArg (fun d : Fin 3 →₀ ℕ => d 2) h
  clear h
  fin_cases i <;> fin_cases j <;> simp_all [quadExponent,Fin.ext_iff]

theorem quad_exponent_complete {d : Fin 3 →₀ ℕ} (hd : d.degree=2) :
    ∃ i : Fin 6, quadExponent i=d := by
  have hsum : d 0+d 1+d 2=2 := by simpa [Finsupp.degree_eq_sum,Fin.sum_univ_succ,add_assoc] using hd
  have hcases :
    (d 0=2 ∧ d 1=0 ∧ d 2=0) ∨ (d 0=1 ∧ d 1=1 ∧ d 2=0) ∨
    (d 0=1 ∧ d 1=0 ∧ d 2=1) ∨ (d 0=0 ∧ d 1=2 ∧ d 2=0) ∨
    (d 0=0 ∧ d 1=1 ∧ d 2=1) ∨ (d 0=0 ∧ d 1=0 ∧ d 2=2) := by omega
  rcases hcases with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ |
    ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
  · refine ⟨0,?_⟩;ext j;fin_cases j <;> simp [quadExponent,h0,h1,h2]
  · refine ⟨1,?_⟩;ext j;fin_cases j <;> simp [quadExponent,h0,h1,h2]
  · refine ⟨2,?_⟩;ext j;fin_cases j <;> simp [quadExponent,h0,h1,h2]
  · refine ⟨3,?_⟩;ext j;fin_cases j <;> simp [quadExponent,h0,h1,h2]
  · refine ⟨4,?_⟩;ext j;fin_cases j <;> simp [quadExponent,h0,h1,h2]
  · refine ⟨5,?_⟩;ext j;fin_cases j <;> simp [quadExponent,h0,h1,h2]

def quadraticPolynomial : (Fin 6 → R) →ₗ[R] MvPolynomial (Fin 3) R where
  toFun a := ∑ i, a i • monomial (quadExponent i) 1
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum,smul_smul]

theorem quadratic_coefficient (a : Fin 6 → R) (i : Fin 6) :
    coeff (quadExponent i) (quadraticPolynomial a)=a i := by
  classical
  simp [quadraticPolynomial,coeff_sum,quad_exponent_injective.eq_iff]

theorem quadratic_homogeneous (a : Fin 6 → R) :
    (quadraticPolynomial a).IsHomogeneous 2 := by
  change (∑ i, a i • monomial (quadExponent i) 1)∈homogeneousSubmodule (Fin 3) R 2
  apply (homogeneousSubmodule (Fin 3) R 2).sum_mem
  intro i _
  apply Submodule.smul_mem
  exact isHomogeneous_monomial 1 (quad_degree i)

def quadraticCoordinates : (Fin 6 → R) →ₗ[R] homogeneousSubmodule (Fin 3) R 2 :=
  (quadraticPolynomial (R := R)).codRestrict _ quadratic_homogeneous

theorem quadratic_coordinates_bijective : Function.Bijective (quadraticCoordinates (R := R)) := by
  constructor
  · intro a b h
    funext i
    have he := congrArg (fun p : homogeneousSubmodule (Fin 3) R 2 => coeff (quadExponent i) p.val) h
    simpa only [quadraticCoordinates,LinearMap.codRestrict_apply,quadratic_coefficient] using he
  · intro p
    refine ⟨fun i => coeff (quadExponent i) p.val,?_⟩
    apply Subtype.ext
    ext d
    by_cases hd : d.degree=2
    · obtain ⟨i,rfl⟩ := quad_exponent_complete hd
      exact quadratic_coefficient _ _
    · have hp : coeff d p.val=0 := by
        by_contra h
        have he := p.property h
        change Finsupp.weight (fun _ : Fin 3 => (1:ℕ)) d=2 at he
        rw [← Finsupp.degree_eq_weight_one] at he
        exact hd he
      have hq : coeff d (quadraticPolynomial (fun i => coeff (quadExponent i) p.val))=0 := by
        by_contra h
        have he := quadratic_homogeneous (fun i => coeff (quadExponent i) p.val) h
        change Finsupp.weight (fun _ : Fin 3 => (1:ℕ)) d=2 at he
        rw [← Finsupp.degree_eq_weight_one] at he
        exact hd he
      exact hq.trans hp.symm

def quadraticCoordinateEquiv : (Fin 6 → R) ≃ₗ[R] homogeneousSubmodule (Fin 3) R 2 :=
  LinearEquiv.ofBijective quadraticCoordinates quadratic_coordinates_bijective

def linearLeft : Fin 6 → Fin 3 := ![0,0,0,1,1,2]
def linearRight : Fin 6 → Fin 3 := ![0,1,2,1,2,2]

theorem actual_linear_products (i : Fin 6) :
    (X (linearLeft i):MvPolynomial (Fin 3) R)*X (linearRight i)=
      monomial (quadExponent i) 1 := by
  fin_cases i <;> simp [linearLeft,linearRight,quadExponent,← X_pow_eq_monomial,
    monomial_add_single,pow_two]

/-- The entries are extracted from actual products in the polynomial ring;
this matrix is not defined to be the identity. -/
def integralPetriMatrix : Matrix (Fin 6) (Fin 6) R := fun i j =>
  coeff (quadExponent i) ((X (linearLeft j):MvPolynomial (Fin 3) R)*X (linearRight j))

theorem integral_petri_matrix : (integralPetriMatrix:Matrix (Fin 6) (Fin 6) R)=1 := by
  classical
  ext i j
  rw [integralPetriMatrix,actual_linear_products,coeff_monomial]
  simp [Matrix.one_apply,quad_exponent_injective.eq_iff,eq_comm]

theorem integral_petri_det : (integralPetriMatrix:Matrix (Fin 6) (Fin 6) R).det=1 := by
  rw [integral_petri_matrix,Matrix.det_one]

/-- No degree-two relation arises after taking the actual quartic quotient. -/
theorem quadratic_quotient_coordinates_injective {F : MvPolynomial (Fin 3) R}
    (hF : F.IsHomogeneous 4) : Function.Injective (fun a : Fin 6 → R =>
      Ideal.Quotient.mk (Ideal.span {F}) (quadraticPolynomial a)) := by
  intro a b h
  have he : quadraticCoordinates a=quadraticCoordinates b :=
    low_degree_quotient_injective hF (by decide : 2<4) h
  exact quadratic_coordinates_bijective.1 he

end ArithCoh.Parshin.IterationEighteen
