import RequestProject.Parshin.PicardXLB2.FiniteNormalization
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardTerminalGeometry

/-- Finite integral, normal and birational candidates are identified with the
actual integral closure. Normality and the fraction-field tower remain inputs. -/
theorem finite_normal_isIntegralClosure (B A K : Type*)
    [CommRing B] [CommRing A] [IsDomain A] [Field K]
    [Algebra B A] [Algebra B K] [Algebra A K] [IsScalarTower B A K]
    [Module.Finite B A] [IsIntegrallyClosed A] [IsFractionRing A K] :
    IsIntegralClosure A B K := by
  letI : Algebra.IsIntegral B A := ⟨fun a => IsIntegral.of_finite B a⟩
  letI : IsIntegrallyClosedIn A K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := A) K).mp (inferInstance : IsIntegrallyClosed A)
  exact IsIntegralClosure.of_isIntegrallyClosedIn

/-- Produces an actual algebra equivalence, not merely a normalization label. -/
def finite_normal_closure_equiv (B A K : Type*)
    [CommRing B] [CommRing A] [IsDomain A] [Field K]
    [Algebra B A] [Algebra B K] [Algebra A K] [IsScalarTower B A K]
    [Module.Finite B A] [IsIntegrallyClosed A] [IsFractionRing A K] :
    A ≃ₐ[B] integralClosure B K := by
  letI := finite_normal_isIntegralClosure B A K
  exact IsIntegralClosure.equiv B A K (integralClosure B K)

/-- The previously constructed finite Picard quotient needs no new finiteness
premise. Its normality and birational field identification are still open. -/
theorem picard_candidate_isIntegralClosure {B K : Type*} [CommRing B] [Field K]
    (z q y s : B) (c : Bˣ)
    [IsDomain (PicardXLB2.NormalizationAlgebra z q y s c)]
    [IsIntegrallyClosed (PicardXLB2.NormalizationAlgebra z q y s c)]
    [Algebra B K] [Algebra (PicardXLB2.NormalizationAlgebra z q y s c) K]
    [IsScalarTower B (PicardXLB2.NormalizationAlgebra z q y s c) K]
    [IsFractionRing (PicardXLB2.NormalizationAlgebra z q y s c) K] :
    IsIntegralClosure (PicardXLB2.NormalizationAlgebra z q y s c) B K := by
  letI := PicardXLB2.normalization_finite z q y s c
  exact finite_normal_isIntegralClosure B _ K

end ArithCoh.Parshin.PicardTerminalGeometry
