import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace ArithCoh.Parshin.IterationEighteen
variable {R : Type*} [CommRing R]

/-- A relation of homogeneous degree d has no coefficient below d, even
with zero divisors in the coefficient ring. No division by 2 is used. -/
theorem homogeneous_multiple_low_coeff {F : MvPolynomial (Fin 3) R} {d : ℕ}
    (hF : F.IsHomogeneous d) (q : MvPolynomial (Fin 3) R)
    (a : Fin 3 →₀ ℕ) (ha : a.degree<d) : coeff a (F*q)=0 := by
  classical
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro b hb
  have hab : b.1+b.2=a := Finset.mem_antidiagonal.mp hb
  have hdeg : b.1.degree+b.2.degree=a.degree := by
    rw [← map_add,hab]
  have hz : coeff b.1 F=0 := by
    by_contra h
    have hd := hF h
    change Finsupp.weight (fun _ : Fin 3 => (1:ℕ)) b.1=d at hd
    rw [← Finsupp.degree_eq_weight_one] at hd
    omega
  rw [hz,zero_mul]

/-- The actual principal-ideal quotient map is injective on every
homogeneous component strictly below the equation's degree. -/
theorem low_degree_quotient_injective {F : MvPolynomial (Fin 3) R} {d n : ℕ}
    (hF : F.IsHomogeneous d) (hn : n<d) :
    Function.Injective (fun p : homogeneousSubmodule (Fin 3) R n =>
      Ideal.Quotient.mk (Ideal.span {F}) (p: MvPolynomial (Fin 3) R)) := by
  classical
  intro p q hpq
  have hmem : (p: MvPolynomial (Fin 3) R)-(q: MvPolynomial (Fin 3) R)∈Ideal.span {F} :=
    Ideal.Quotient.eq.mp hpq
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hmem
  apply Subtype.ext
  apply sub_eq_zero.mp
  ext b
  by_cases hb : b.degree=n
  · have hz := homogeneous_multiple_low_coeff hF a b (hb ▸ hn)
    rw [← ha] at hz
    simpa using hz
  · have hh : ((p: MvPolynomial (Fin 3) R)-(q: MvPolynomial (Fin 3) R)).IsHomogeneous n :=
      p.property.sub q.property
    by_contra h
    have hne : coeff b ((p: MvPolynomial (Fin 3) R)-(q: MvPolynomial (Fin 3) R))≠0 := by simpa using h
    have hd := hh hne
    change Finsupp.weight (fun _ : Fin 3 => (1:ℕ)) b=n at hd
    rw [← Finsupp.degree_eq_weight_one] at hd
    exact hb hd

abbrev QuarticCoordinateRing (F : MvPolynomial (Fin 3) R) :=
  MvPolynomial (Fin 3) R ⧸ Ideal.span {F}

/-- Genuine symmetric-algebra degree two, pulled back through the basis
isomorphism with the polynomial algebra. This avoids char-two averaging. -/
def symmetricQuadraticSubmodule (R : Type*) [CommRing R] :
    Submodule R (SymmetricAlgebra R (Fin 3 → R)) :=
  (homogeneousSubmodule (Fin 3) R 2).comap
    (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 3))).toLinearMap

/-- Actual multiplication into the quartic homogeneous coordinate ring. -/
def quarticPetri (F : MvPolynomial (Fin 3) R) :
    symmetricQuadraticSubmodule R →ₗ[R] QuarticCoordinateRing F :=
  ((Ideal.Quotient.mkₐ R (Ideal.span {F})).toLinearMap.comp
    (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 3))).toLinearMap).comp
      (symmetricQuadraticSubmodule R).subtype

theorem quartic_petri_injective {F : MvPolynomial (Fin 3) R}
    (hF : F.IsHomogeneous 4) : Function.Injective (quarticPetri F) := by
  intro p q h
  have he :
      (⟨(SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 3))) p.val,p.property⟩ :
        homogeneousSubmodule (Fin 3) R 2)=
      ⟨(SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 3))) q.val,q.property⟩ :=
    low_degree_quotient_injective hF (by decide) h
  apply Subtype.ext
  apply (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 3))).injective
  exact congrArg Subtype.val he

/-- The target is the actual degree-two image in the principal quotient;
projective global sections and dualizing adjunction remain separate. -/
def quarticPetriEquiv {F : MvPolynomial (Fin 3) R} (hF : F.IsHomogeneous 4) :
    symmetricQuadraticSubmodule R ≃ₗ[R] LinearMap.range (quarticPetri F) :=
  LinearEquiv.ofInjective (quarticPetri F) (quartic_petri_injective hF)

end ArithCoh.Parshin.IterationEighteen
