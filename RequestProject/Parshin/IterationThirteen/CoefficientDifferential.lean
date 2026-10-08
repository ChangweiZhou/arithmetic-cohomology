import RequestProject.Parshin.FermatQuarticSlice.Family
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ArithCoh.Parshin.IterationThirteen
open MvPolynomial
open ArithCoh.Parshin.FermatQuarticSlice
open scoped BigOperators

def coefficientExponent (i : Fin 15) : Fin 3 →₀ ℕ :=
  ![exponent 4 0 0, exponent 3 1 0, exponent 3 0 1, exponent 1 3 0, exponent 0 4 0, exponent 0 3 1, exponent 1 0 3, exponent 0 1 3, exponent 0 0 4, exponent 2 2 0, exponent 2 0 2, exponent 0 2 2, exponent 2 1 1, exponent 1 2 1, exponent 1 1 2] i

theorem coefficient_degree (i : Fin 15) : (coefficientExponent i).degree=4 := by
  fin_cases i <;> norm_num [coefficientExponent,exponent,Finsupp.degree_eq_sum,Fin.sum_univ_succ]

theorem coefficient_injective : Function.Injective coefficientExponent := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [coefficientExponent,exponent]

theorem coefficient_complete (d : Fin 3 →₀ ℕ) (hd : d.degree=4) :
    ∃ i, d=coefficientExponent i := by
  have hs : d 0+d 1+d 2=4 := by
    simpa [Finsupp.degree_eq_sum,Fin.sum_univ_succ,add_assoc] using hd
  generalize h0 : d 0=a at hs
  generalize h1 : d 1=b at hs
  have ha : a≤4 := by omega
  have hb : b≤4 := by omega
  interval_cases a <;> interval_cases b
  all_goals try omega
  · have h2 : d 2=4 := by omega
    refine ⟨8,?_⟩; ext j; fin_cases j <;> simp [coefficientExponent,exponent,h0,h1,h2]
  · have h2 : d 2=3 := by omega
    refine ⟨7,?_⟩; ext j; fin_cases j <;> simp [coefficientExponent,exponent,h0,h1,h2]
  · have h2 : d 2=2 := by omega
    refine ⟨11,?_⟩; ext j; fin_cases j <;> simp [coefficientExponent,exponent,h0,h1,h2]
  · have h2 : d 2=1 := by omega
    refine ⟨5,?_⟩; ext j; fin_cases j <;> simp [coefficientExponent,exponent,h0,h1,h2]
  · have h2 : d 2=0 := by omega
    refine ⟨4,?_⟩; ext j; fin_cases j <;> simp [coefficientExponent,exponent,h0,h1,h2]
  · have h2 : d 2=3 := by omega
    refine ⟨6,?_⟩; ext j; fin_cases j <;> simp [coefficientExponent,exponent,h0,h1,h2]
  · have h2 : d 2=2 := by omega
    refine ⟨14,?_⟩; ext j; fin_cases j <;> simp [coefficientExponent,exponent,h0,h1,h2]
  · have h2 : d 2=1 := by omega
    refine ⟨13,?_⟩; ext j; fin_cases j <;> simp [coefficientExponent,exponent,h0,h1,h2]
  · have h2 : d 2=0 := by omega
    refine ⟨3,?_⟩; ext j; fin_cases j <;> simp [coefficientExponent,exponent,h0,h1,h2]
  · have h2 : d 2=2 := by omega
    refine ⟨10,?_⟩; ext j; fin_cases j <;> simp [coefficientExponent,exponent,h0,h1,h2]
  · have h2 : d 2=1 := by omega
    refine ⟨12,?_⟩; ext j; fin_cases j <;> simp [coefficientExponent,exponent,h0,h1,h2]
  · have h2 : d 2=0 := by omega
    refine ⟨9,?_⟩; ext j; fin_cases j <;> simp [coefficientExponent,exponent,h0,h1,h2]
  · have h2 : d 2=1 := by omega
    refine ⟨2,?_⟩; ext j; fin_cases j <;> simp [coefficientExponent,exponent,h0,h1,h2]
  · have h2 : d 2=0 := by omega
    refine ⟨1,?_⟩; ext j; fin_cases j <;> simp [coefficientExponent,exponent,h0,h1,h2]
  · have h2 : d 2=0 := by omega
    refine ⟨0,?_⟩; ext j; fin_cases j <;> simp [coefficientExponent,exponent,h0,h1,h2]

def coefficientCoordinates : Quartic →ₗ[ℚ] (Fin 15 → ℚ) :=
  LinearMap.pi fun i => (lcoeff ℚ (coefficientExponent i)).comp Quartic.subtype

theorem coefficientCoordinates_injective : Function.Injective coefficientCoordinates := by
  intro p q h
  apply Subtype.ext
  apply MvPolynomial.ext
  intro d
  by_cases hd : d.degree=4
  · obtain ⟨i,rfl⟩ := coefficient_complete d hd
    exact congrFun h i
  · rw [p.property.coeff_eq_zero hd,q.property.coeff_eq_zero hd]

def differentialWeight (i : Fin 15) : ℚ := if i.val<9 then 4 else 1

def differentialDirection (i : Fin 15) : Poly :=
  ![X 0*pderiv 0 fermat,
    X 1*pderiv 0 fermat,
    X 2*pderiv 0 fermat,
    X 0*pderiv 1 fermat,
    X 1*pderiv 1 fermat,
    X 2*pderiv 1 fermat,
    X 0*pderiv 2 fermat,
    X 1*pderiv 2 fermat,
    X 2*pderiv 2 fermat,
    monomial (mixedExponent 0) 1,
    monomial (mixedExponent 1) 1,
    monomial (mixedExponent 2) 1,
    monomial (mixedExponent 3) 1,
    monomial (mixedExponent 4) 1,
    monomial (mixedExponent 5) 1] i

theorem gradient_direction_monomial (i j : Fin 3) :
    X j*pderiv i fermat=monomial (Finsupp.single j 1+Finsupp.single i 3) (4:ℚ) := by
  rw [fermat_partial,mul_left_comm]
  change (C (4:ℚ):Poly)*(X j*X i^3)=_
  rw [X,X_pow_eq_monomial,monomial_mul,one_mul,C_mul']
  rw [smul_monomial]
  norm_num

theorem differentialDirection_monomial (i : Fin 15) :
    differentialDirection i=monomial (coefficientExponent i) (differentialWeight i) := by
  fin_cases i <;>
    simp [differentialDirection,coefficientExponent,differentialWeight,
      gradient_direction_monomial,mixedExponent]
  all_goals ext j; fin_cases j <;> simp [exponent]

theorem differentialDirection_homogeneous (i : Fin 15) : differentialDirection i∈Quartic := by
  rw [differentialDirection_monomial]
  exact isHomogeneous_monomial _ (coefficient_degree i)

def coefficientDifferential : Matrix (Fin 15) (Fin 15) ℚ :=
  fun i j => coeff (coefficientExponent i) (differentialDirection j)

theorem coefficientDifferential_diagonal :
    coefficientDifferential=Matrix.diagonal differentialWeight := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [coefficientDifferential,differentialDirection_monomial,coeff_monomial,Matrix.diagonal_apply]
  · simp [h,coefficientDifferential,differentialDirection_monomial,coeff_monomial,
    coefficient_injective.eq_iff,Matrix.diagonal_apply,eq_comm]

theorem coefficientDifferential_det : coefficientDifferential.det=4^9 := by
  rw [coefficientDifferential_diagonal,Matrix.det_diagonal]
  norm_num [differentialWeight,Fin.prod_univ_succ]

/-- The actual sum of nine gradient contractions and six slice directions. -/
def differential : (Fin 15 → ℚ) →ₗ[ℚ] Quartic where
  toFun c := ⟨∑ i : Fin 15, c i • differentialDirection i,
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (differentialDirection_homogeneous i)⟩
  map_add' c d := by
    apply Subtype.ext
    simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a c := by
    apply Subtype.ext
    simp [Pi.smul_apply,smul_smul,Finset.smul_sum]

theorem differential_coordinates (c : Fin 15 → ℚ) (i : Fin 15) :
    coefficientCoordinates (differential c) i=differentialWeight i*c i := by
  change coeff (coefficientExponent i) (∑ j : Fin 15, c j • differentialDirection j)=_
  simp [differentialDirection_monomial,coeff_sum,coeff_smul,coeff_monomial,
    coefficient_injective.eq_iff,mul_comm]

theorem differentialWeight_ne_zero (i : Fin 15) : differentialWeight i≠0 := by
  unfold differentialWeight
  split_ifs <;> norm_num

theorem differential_surjective : Function.Surjective differential := by
  intro p
  refine ⟨fun i => coefficientCoordinates p i/differentialWeight i,?_⟩
  apply coefficientCoordinates_injective
  ext i
  rw [differential_coordinates]
  field_simp [differentialWeight_ne_zero i]

theorem differential_injective : Function.Injective differential := by
  intro c d h
  ext i
  have hh := congrFun (congrArg coefficientCoordinates h) i
  rw [differential_coordinates,differential_coordinates] at hh
  exact mul_left_cancel₀ (differentialWeight_ne_zero i) hh

/-- An actual linear equivalence with the full quartic space. Relating
this differential to an étale coefficient map is a separate geometric step. -/
def differentialEquiv : (Fin 15 → ℚ) ≃ₗ[ℚ] Quartic :=
  LinearEquiv.ofBijective differential ⟨differential_injective,differential_surjective⟩

def orbitMatrix (c : Fin 15 → ℚ) (i j : Fin 3) : ℚ := c ⟨3*i.val+j.val,by omega⟩
def sliceTail (c : Fin 15 → ℚ) (i : Fin 6) : ℚ := c ⟨9+i.val,by omega⟩

theorem differential_split (c : Fin 15 → ℚ) :
    (differential c:Poly)=orbitDirection (orbitMatrix c)+slice (sliceTail c) := by
  simp [differential,differentialDirection,orbitDirection,orbitMatrix,slice,sliceTail,
    Fin.sum_univ_succ,smul_eq_C_mul]
  ring

/-- Surjectivity of the nine genuine coordinate-orbit directions onto
exactly the previously constructed degree-four Jacobian subspace. -/
theorem orbitDirection_surjective (p : Quartic) (hp : p∈jacobianDegreeFour) :
    ∃ A : Fin 3 → Fin 3 → ℚ, orbitDirection A=(p:Poly) := by
  obtain ⟨c,hc⟩ := differential_surjective p
  have hpoly : (p:Poly)=orbitDirection (orbitMatrix c)+slice (sliceTail c) := by
    rw [← hc,differential_split]
  have hslice : slice (sliceTail c)∈jacobian := by
    have hp' := (mem_jacobianDegreeFour p).mp hp
    have hsub := jacobian.sub_mem hp' (orbitDirection_mem (orbitMatrix c))
    rw [hpoly] at hsub
    simpa only [add_sub_cancel_left] using hsub
  have hz := (coordinates_zero_iff ⟨slice (sliceTail c),slice_homogeneous (sliceTail c)⟩).mpr hslice
  have htail : sliceTail c=0 := by simpa only [coordinates_slice] using hz
  refine ⟨orbitMatrix c,?_⟩
  simpa [htail,slice] using hpoly.symm

end ArithCoh.Parshin.IterationThirteen
