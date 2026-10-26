import FaltingsRRActualConeScalarHomData
import RequestProject.DRR.ComplexComparison.TensorData

/- Original twice-extended finite chain map only. The full integral exterior/cone square remains a separate genuine endpoint obligation. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh
open ArithCoh.DRR.ComplexComparison
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  [Algebra K ℂ] [Algebra R ℂ] [IsScalarTower R K ℂ] [FaithfulSMul R K]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}
  (f : TwoTermHom dP dQ)

def originalComplexConeHom : TwoTermHom (complexDifferential (K := K) dP)
    (complexDifferential (K := K) dQ) :=
  originalConeScalarExtensionHom (F := ℂ) (originalConeScalarExtensionHom (F := K) f)

end ArithCoh.Faltings.RiemannRochConstruction
