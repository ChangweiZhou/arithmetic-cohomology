import FaltingsChiInsertion.FaltingsRRActualCompatibleExtensionCohomology
import FaltingsChiInsertion.RequestProject_DRR_ComplexComparison_ExteriorComparison
import RequestProject.DRR.InsertionMaps.ExtensionDeterminant
import FaltingsChiInsertion.RequestProject_DRR_InsertionMaps_BaseChange

/-! CHECKED COMPONENT SOURCE. Original quotient determinant coordinates,
including the actual independently retained integral quotient frame. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh ArithCoh.SerreLambda ArithCoh.FiniteHermitian
open ArithCoh.DRR.ComplexComparison ArithCoh.DRR.InsertionMaps
open ArithCoh.DRR.AcyclicModel
open ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  [Algebra K ℂ] [Algebra R ℂ] [IsScalarTower R K ℂ] [FaithfulSMul R K]
  {Q : Type*} [AddCommGroup Q] [Module R Q]

/-- The original quotient lattice, not a newly selected complex generator. -/
def originalCompatibleQuotientExterior (c : IntegralDeterminantData R K Q) :
    (ℂ ⊗[R] (c.lattice : Submodule R K)) ≃ₗ[ℂ]
      TopExterior (complexTerm (R := R) (K := K) Q) :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ)
    (concentratedLambdaEquiv c.lattice).symm).trans
      ((extensionCoordinateIso c.lattice (zeroDeterminantData (R := R) (K := K)).lattice).trans
        (topCoordinate (complexTermBasis c)).symm)

@[simp] theorem originalCompatibleQuotientExterior_tmul
    (c : IntegralDeterminantData R K Q) (z : ℂ) (b : (c.lattice : Submodule R K)) :
    originalCompatibleQuotientExterior c (z ⊗ₜ[R] b) =
      (z * algebraMap K ℂ (b : K)) • topDetVector (complexTermBasis c) := by
  apply (topCoordinate (complexTermBasis c)).injective
  simp only [originalCompatibleQuotientExterior, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, extensionCoordinateIso_apply, extensionCoordinate_tmul,
    ExtensionModel.concentrated_inverse_coordinate, map_smul,
    topCoordinate_topDetVector, smul_eq_mul, mul_one]


end ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
