import FaltingsRRActualSignedTensorScalarReceiver
import FaltingsRRActualPrimeInverseEvaluation
import FaltingsSpecGammaTensor
import RequestProject.Archimedean.ThetaFamily.FamilyRigidification
import RequestProject.ClosedImmersion.LocalFrameQuasicoherent
import RequestProject.ClosedImmersion.AffineQuasicoherent
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointCohomologyInsertion

/-! Source-only literal map applications for the actual signed metric fold.
No new tensor, inverse, Green, or order theory. These maps introduce no norm
fields: the eventual Green coordinates are arguments of these typed receivers
only, and the full signed metric is not asserted here. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.ClosedImmersion ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical TensorProduct
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualScalar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedTensorScalarReceiver
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (q : ComplexRationalPoint C σ)
local notation "PB" => Scheme.Modules.pullback (complexFibreι C σ)
local notation "F[" M "]" => GeometricComplexPointFibre ((PB).obj M) q.val

/-- Expose the existing tensor comparison by cancelling only the final
standard product coordinate in the accepted literal scalar receiver. -/
private def actualRRArithmeticTensorFibreEquiv
    (M N : C.X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (eM : F[M] ≃ₗ[ℂ] ℂ) (eN : F[N] ≃ₗ[ℂ] ℂ) :
    F[sheafTensor M N] ≃ₗ[ℂ] (F[M] ⊗[ℂ] F[N]) :=
  ((actualScalar% actualRRLiteralTensorPointCoordinates_receiver)
    (complexFibreι C σ) q.val M N hM hN eM eN).trans
      ((TensorProduct.congr eM eN).trans (TensorProduct.lid ℂ ℂ)).symm

/-- The same already accepted scalar coordinate, with no new map body. -/
private def actualRRArithmeticTensorPointCoordinates
    (M N : C.X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (eM : F[M] ≃ₗ[ℂ] ℂ) (eN : F[N] ≃ₗ[ℂ] ℂ) :
    F[sheafTensor M N] ≃ₗ[ℂ] ℂ :=
  (actualScalar% actualRRLiteralTensorPointCoordinates_receiver)
    (complexFibreι C σ) q.val M N hM hN eM eN

variable [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (actualLines% actualRRPrime) C)
local notation "Iₚ" => (actualLines% actualRRPrimeNegative) C p
local notation "Pₚ" => (actualLines% actualRRPrimePositive) C hregular hdim p
local notation "hIₚ" => (actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
local notation "hPₚ" => (actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p

/-- The SAME original prime evaluation, after the already fixed tensor
comparison, on the actual two arithmetic geometric fibre carriers. -/
private def actualRRPrimePointEvaluation
    (eI : F[Iₚ] ≃ₗ[ℂ] ℂ) (eP : F[Pₚ] ≃ₗ[ℂ] ℂ) :
    (F[Iₚ] ⊗[ℂ] F[Pₚ]) ≃ₗ[ℂ] ℂ :=
  (actualRRArithmeticTensorFibreEquiv C σ q (Iₚ) (Pₚ) (hIₚ) (hPₚ) eI eP).symm.trans
    (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback q.val).mapIso
        ((PB).mapIso ((actualLines% actualRRPrimeNegativePositiveIso) C hregular hdim p) ≪≫
          pullbackUnitIso (complexFibreι C σ)) ≪≫ pullbackUnitIso q.val) ≪≫
        geometricComplexUnitFibreIso).toLinearEquiv)

/-- The inverse coordinate is forced by that original evaluation. The only
auxiliary positive coordinate is removed by the EXISTING Γ/tensor independence
law; it is not a positive metric and contributes no free scalar. -/
private def actualRRPrimePositivePointCoordinates
    (eI : F[Iₚ] ≃ₗ[ℂ] ℂ) : F[Pₚ] ≃ₗ[ℂ] ℂ :=
  let eP := Classical.choice (geometricFibre_nonempty_linearEquiv ((PB).obj (Pₚ))
    (pullback_locallyRankOne (complexFibreι C σ) (Pₚ) (hPₚ)) q.val)
  (TensorProduct.lid ℂ (F[Pₚ])).symm.trans
    ((TensorProduct.congr eI.symm (LinearEquiv.refl ℂ (F[Pₚ]))).trans
      (actualRRPrimePointEvaluation C σ q hregular hdim p eI eP))

#print axioms actualRRArithmeticTensorFibreEquiv
#print axioms actualRRArithmeticTensorPointCoordinates
#print axioms actualRRPrimePointEvaluation
#print axioms actualRRPrimePositivePointCoordinates
end ArithCoh.Faltings.RiemannRochConstruction
