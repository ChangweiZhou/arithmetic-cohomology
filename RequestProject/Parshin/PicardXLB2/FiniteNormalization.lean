import RequestProject.Parshin.PicardXLB2.Syzygies
import RequestProject.Parshin.PicardXLB.Integrality
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.FiniteType

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLB2
open MvPolynomial
variable {B : Type*} [CommRing B]

/-- Universal candidate over a coefficient ring in which C is already a unit.
Coordinates are u,v. The four relations contain both monic cubics. -/
def normalizationRelations (z q y s : B) (c : Bˣ) : Fin 4 → MvPolynomial (Fin 2) B :=
  ![X 0^3-C (z*(c:B)^2),X 1^3-C (q*(↑(c⁻¹):B)^2),
    X 0^2-C (y*(c:B)),X 0*X 1-C s]

def normalizationIdeal (z q y s : B) (c : Bˣ) : Ideal (MvPolynomial (Fin 2) B) :=
  Ideal.span (Set.range (normalizationRelations z q y s c))

abbrev NormalizationAlgebra (z q y s : B) (c : Bˣ) :=
  MvPolynomial (Fin 2) B ⧸ normalizationIdeal z q y s c

def normalizationCoordinate (z q y s : B) (c : Bˣ) (i : Fin 2) :
    NormalizationAlgebra z q y s c := Ideal.Quotient.mk _ (X i)

lemma normalization_relation_zero (z q y s : B) (c : Bˣ) (i : Fin 4) :
    Ideal.Quotient.mk (normalizationIdeal z q y s c)
      (normalizationRelations z q y s c i)=0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_range_self i)

lemma normalization_cubics (z q y s : B) (c : Bˣ) :
    normalizationCoordinate z q y s c 0^3=algebraMap B _ (z*(c:B)^2) ∧
    normalizationCoordinate z q y s c 1^3=algebraMap B _ (q*(↑(c⁻¹):B)^2) := by
  constructor
  · have h := normalization_relation_zero z q y s c 0
    apply sub_eq_zero.mp
    simpa [normalizationRelations,normalizationCoordinate] using h
  · have h := normalization_relation_zero z q y s c 1
    apply sub_eq_zero.mp
    simpa [normalizationRelations,normalizationCoordinate] using h

lemma normalization_integral_coordinate (z q y s : B) (c : Bˣ) (i : Fin 2) :
    IsIntegral B (normalizationCoordinate z q y s c i) := by
  have h := normalization_cubics z q y s c
  fin_cases i
  · exact PicardXLB.integral_cube_root _ _ h.1
  · exact PicardXLB.integral_cube_root _ _ h.2

lemma normalization_integral (z q y s : B) (c : Bˣ) :
    Algebra.IsIntegral B (NormalizationAlgebra z q y s c) := by
  constructor
  intro a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C b => exact isIntegral_algebraMap
  | add p r hp hr => simpa only [map_add] using hp.add hr
  | mul_X p i hp =>
    simpa only [map_mul] using hp.mul (normalization_integral_coordinate z q y s c i)

/-- The actual candidate quotient is a finite module over its source ring.
Normality or equality with integral closure is not part of this theorem. -/
theorem normalization_finite (z q y s : B) (c : Bˣ) :
    Module.Finite B (NormalizationAlgebra z q y s c) := by
  letI := normalization_integral z q y s c
  exact Algebra.IsIntegral.finite

end ArithCoh.Parshin.PicardXLB2
