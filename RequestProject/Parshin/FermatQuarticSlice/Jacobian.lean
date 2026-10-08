import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.FermatQuarticSlice
open MvPolynomial

abbrev Poly := MvPolynomial (Fin 3) ℚ
abbrev Quartic := homogeneousSubmodule (Fin 3) ℚ 4

def exponent (x y z : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![x,y,z]

/-- Parameter order: a,b,c,d,e,f in the supplied proposal. -/
def mixedExponent (i : Fin 6) : Fin 3 →₀ ℕ :=
  ![exponent 2 2 0, exponent 2 0 2, exponent 0 2 2,
    exponent 2 1 1, exponent 1 2 1, exponent 1 1 2] i

theorem mixed_degree (i : Fin 6) : (mixedExponent i).degree=4 := by
  fin_cases i <;> norm_num [mixedExponent, exponent, Finsupp.degree_eq_sum, Fin.sum_univ_succ]

theorem mixed_bound (i : Fin 6) (j : Fin 3) : mixedExponent i j≤2 := by
  fin_cases i <;> fin_cases j <;> norm_num [mixedExponent, exponent]

theorem mixed_injective : Function.Injective mixedExponent := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [mixedExponent, exponent]

/-- Exhaustive classification, not a count of selected sample monomials. -/
theorem mixed_complete (d : Fin 3 →₀ ℕ) (hd : d.degree=4)
    (hb : ∀ j, d j≤2) : ∃ i, d=mixedExponent i := by
  have hs : d 0+d 1+d 2=4 := by
    simpa [Finsupp.degree_eq_sum, Fin.sum_univ_succ, add_assoc] using hd
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have cases : (d 0=2 ∧ d 1=2 ∧ d 2=0) ∨
    (d 0=2 ∧ d 1=0 ∧ d 2=2) ∨ (d 0=0 ∧ d 1=2 ∧ d 2=2) ∨
    (d 0=2 ∧ d 1=1 ∧ d 2=1) ∨ (d 0=1 ∧ d 1=2 ∧ d 2=1) ∨
    (d 0=1 ∧ d 1=1 ∧ d 2=2) := by omega
  rcases cases with h|h|h|h|h|h
  all_goals obtain ⟨h0,h1,h2⟩ := h
  · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [mixedExponent, exponent, h0,h1,h2]
  · refine ⟨1, ?_⟩; ext j; fin_cases j <;> simp [mixedExponent, exponent, h0,h1,h2]
  · refine ⟨2, ?_⟩; ext j; fin_cases j <;> simp [mixedExponent, exponent, h0,h1,h2]
  · refine ⟨3, ?_⟩; ext j; fin_cases j <;> simp [mixedExponent, exponent, h0,h1,h2]
  · refine ⟨4, ?_⟩; ext j; fin_cases j <;> simp [mixedExponent, exponent, h0,h1,h2]
  · refine ⟨5, ?_⟩; ext j; fin_cases j <;> simp [mixedExponent, exponent, h0,h1,h2]

/-- The monomial ideal (X^3,Y^3,Z^3), over Q. -/
def jacobian : Ideal Poly := Ideal.span
  ((fun d : Fin 3 →₀ ℕ => monomial d (1:ℚ)) ''
    Set.range (fun j : Fin 3 => Finsupp.single j 3))

def coordinates : Quartic →ₗ[ℚ] (Fin 6 → ℚ) :=
  LinearMap.pi fun i => (lcoeff ℚ (mixedExponent i)).comp Quartic.subtype

@[simp] theorem coordinates_apply (p : Quartic) (i : Fin 6) :
    coordinates p i=coeff (mixedExponent i) (p:Poly) := rfl

/-- Actual ideal membership is exactly vanishing of the six coefficients
on the full homogeneous degree-four polynomial space. -/
theorem coordinates_zero_iff (p : Quartic) :
    coordinates p=0 ↔ (p:Poly)∈jacobian := by
  rw [jacobian, mem_ideal_span_monomial_image]
  constructor
  · intro hz d hd
    have hdeg : d.degree=4 := by
      by_contra hn
      exact (mem_support_iff.mp hd) ((p.property).coeff_eq_zero hn)
    have hbig : ∃ j : Fin 3, 3≤d j := by
      by_contra hn
      have hb : ∀ j, d j≤2 := by intro j; have := not_exists.mp hn j; omega
      obtain ⟨i, rfl⟩ := mixed_complete d hdeg hb
      have hc := congrFun hz i
      exact (mem_support_iff.mp hd) hc
    obtain ⟨j,hj⟩ := hbig
    refine ⟨Finsupp.single j 3, ⟨j,rfl⟩, ?_⟩
    simpa only [Finsupp.single_le_iff] using hj
  · intro hp
    ext i
    change coeff (mixedExponent i) (p:Poly)=0
    by_contra hn
    obtain ⟨s,⟨j,rfl⟩,hs⟩ := hp (mixedExponent i) (mem_support_iff.mpr hn)
    have hh : 3≤mixedExponent i j := by simpa only [Finsupp.single_le_iff] using hs
    have hb := mixed_bound i j
    omega

def slice (a : Fin 6 → ℚ) : Poly :=
  ∑ i : Fin 6, a i • monomial (mixedExponent i) 1

theorem slice_homogeneous (a : Fin 6 → ℚ) : slice a ∈ Quartic := by
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  exact isHomogeneous_monomial 1 (mixed_degree i)

theorem coordinates_slice (a : Fin 6 → ℚ) :
    coordinates ⟨slice a, slice_homogeneous a⟩=a := by
  ext i
  simp [coordinates_apply, slice, coeff_sum, coeff_smul, coeff_monomial,
    mixed_injective.eq_iff]

theorem coordinates_surjective : Function.Surjective coordinates := by
  intro a
  exact ⟨⟨slice a, slice_homogeneous a⟩, coordinates_slice a⟩

/-- The actual intersection of the Jacobian ideal with degree four. -/
def jacobianDegreeFour : Submodule ℚ Quartic :=
  (jacobian.restrictScalars ℚ).comap Quartic.subtype

theorem mem_jacobianDegreeFour (p : Quartic) :
    p∈jacobianDegreeFour ↔ (p:Poly)∈jacobian := Iff.rfl

theorem coordinates_ker : LinearMap.ker coordinates=jacobianDegreeFour := by
  ext p
  exact coordinates_zero_iff p

/-- A genuine quotient equivalence gives six independent and spanning
deformation coordinates. Moduli dominance requires an additional bridge. -/
def quotientCoordinates : (Quartic ⧸ jacobianDegreeFour) ≃ₗ[ℚ] (Fin 6 → ℚ) := by
  rw [← coordinates_ker]
  exact coordinates.quotKerEquivOfSurjective coordinates_surjective

theorem quotient_finrank : Module.finrank ℚ (Quartic ⧸ jacobianDegreeFour)=6 := by
  simpa using quotientCoordinates.finrank_eq

def quotientBasis : Module.Basis (Fin 6) ℚ (Quartic ⧸ jacobianDegreeFour) :=
  (Pi.basisFun ℚ (Fin 6)).map quotientCoordinates.symm

end ArithCoh.Parshin.FermatQuarticSlice
