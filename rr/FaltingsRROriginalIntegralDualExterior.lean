import RequestProject.DRR.ComplexComparison.ExteriorComparison
import RequestProject.SerreLambda.IntegralDualDeterminantCoherence
import FaltingsRRActualCompatibleExtensionCohomology

/-! SOURCE ONLY / UNCOMPILED. The actual integral reversed-dual map in the
original exterior coordinates. Its differential-rank sign is retained as
an equality of maps, before any absolute value is taken. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh ArithCoh.SerreLambda ArithCoh.FiniteHermitian
open ArithCoh.DRR.ComplexComparison
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Algebra K ℂ] [Algebra R ℂ] [IsScalarTower R K ℂ]
  {P0 P1 : Type*}
  [AddCommGroup P0] [Module R P0] [Module.Finite R P0] [Module.Projective R P0]
  [AddCommGroup P1] [Module R P1] [Module.Finite R P1] [Module.Projective R P1]
  (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
  (d : P0 →ₗ[R] P1)

/-- The exterior-coordinate readback of the genuine integral reversal.
This is its proved rank sign, not a chosen comparison scalar. -/
def originalIntegralDualExterior :=
  coordinateDetTransport (complexTermBasis p0) (complexTermBasis p1)
    (complexTermBasis p1.dual) (complexTermBasis p0.dual)
    (Units.mk0 ((-1 : ℂ)^genericDifferentialRank (K := K) d)
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

/-- Both scalar extensions preserve the already proved integral evaluation
coordinate, including the full Koszul correction. -/
theorem originalIntegralDual_exterior_square :
    ((integralDualDeterminant p0 p1 d).baseChange R ℂ _ _).trans
      (integralExteriorCoordinate p1.dual p0.dual) =
    (integralExteriorCoordinate p0 p1).trans (originalIntegralDualExterior p0 p1 d) := by
  have h :
      (extensionCoordinate (F := ℂ) p1.dual.lattice p0.dual.lattice).comp
        ((integralDualDeterminant p0 p1 d).toLinearMap.baseChange ℂ) =
      (LinearMap.mulLeft ℂ ((-1 : ℂ)^genericDifferentialRank (K := K) d)).comp
        (extensionCoordinate p0.lattice p1.lattice) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z x
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
      extensionCoordinate_tmul, LinearMap.mulLeft_apply]
    rw [LinearEquiv.coe_coe, integralDualDeterminant_coordinate, map_mul, map_pow, map_neg, map_one]
    ring
  apply LinearEquiv.ext
  intro x
  apply (detLineCoordinate (complexTermBasis p1.dual) (complexTermBasis p0.dual)).injective
  simp only [LinearEquiv.trans_apply, integralExteriorCoordinate,
    LinearEquiv.apply_symm_apply, originalIntegralDualExterior,
    coordinateDetTransport_square, Units.val_mk0, extensionCoordinateIso_apply]
  exact LinearMap.congr_fun h x

/-- Only exterior-degree congruences surround the exact cochain reversal. -/
def originalIntegralDualTop :
    CohomologyLine (complexTerm (R := R) (K := K) P0)
      (complexTerm (R := R) (K := K) P1) ≃ₗ[ℂ]
    CohomologyLine (complexTerm (R := R) (K := K) (Module.Dual R P1))
      (complexTerm (R := R) (K := K) (Module.Dual R P0)) :=
  (lineDegree (complexTermBasis p0) (complexTermBasis p1)).symm.trans
    ((originalIntegralDualExterior p0 p1 d).trans
      (lineDegree (complexTermBasis p1.dual) (complexTermBasis p0.dual)))

end ArithCoh.Faltings.RiemannRochConstruction
