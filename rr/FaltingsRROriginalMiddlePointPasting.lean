import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatiblePointMaps
import FaltingsRRActualArithmeticPointHelpers06
import FaltingsRROriginalRetainedTransportCore
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorTransportNormalization

/-! Accepted generic pasting of the original middle receiver; actual geometric specialization remains open.
The same original tensor/product map, compatible finite model, point H0/full-H1
maps, and fixed coordinate cores occur on both sides. No isometry, scalar,
or cohomology square is a parameter. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open scoped Classical TensorProduct nonZeroDivisors
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.SerreLambda ArithCoh.FiniteHermitian ArithCoh.DRR.Divisor
open ArithCoh.DRR.ComplexComparison ArithCoh.DRR.InsertionMaps
open ArithCoh.Archimedean.ComplexPointInsertion
local macro "middlePointOwner%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualArithmeticPointHelpers06
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "middlePointTransport%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalRetainedTransportCore
    `ArithCoh.Faltings.RiemannRochConstruction.retainedCohomologyTransport_trans)
namespace ArithCoh.Faltings.RiemannRochConstruction
open OriginalCompatibleExtension
open scoped ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleProductL2
section IntegralCoordinateApply
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
  [Algebra K ℂ] [Algebra R ℂ] [IsScalarTower R K ℂ] [FaithfulSMul R K]
  {P0 P1 : Type} [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1]
  [Module.Projective R P0] [Module.Projective R P1]
  [InnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) P0)]
  [InnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) P1)]
  [FiniteDimensional ℂ (complexTerm (R := R) (K := K) P0)]
  [FiniteDimensional ℂ (complexTerm (R := R) (K := K) P1)]
local instance : NormedAddCommGroup (complexTerm (R := R) (K := K) P0) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    (F := complexTerm (R := R) (K := K) P0)
local instance : NormedAddCommGroup (complexTerm (R := R) (K := K) P1) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    (F := complexTerm (R := R) (K := K) P1)
local instance : InnerProductSpace ℂ (complexTerm (R := R) (K := K) P0) :=
  InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ (complexTerm (R := R) (K := K) P1) :=
  InnerProductSpace.ofCore _
private theorem actualMiddleIntegralCoordinate_apply
    (p0 : IntegralDeterminantData R K P0)
    (p1 : IntegralDeterminantData R K P1) (dP : P0 →ₗ[R] P1)
    (x : ℂ ⊗[R] LambdaLine p0.lattice p1.lattice) :
    originalIntegralCohomologyCoordinate p0 p1 dP x =
      cohomologyContraction (complexDifferential (K := K) dP)
        (originalCompatibleLeftExterior p0 p1 x) := rfl
end IntegralCoordinateApply

section OriginalMiddlePasting
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
  [Algebra K ℂ] [Algebra R ℂ] [IsScalarTower R K ℂ] [FaithfulSMul R K]
  {A0 A1 B0 B1 C0 C1 : Type}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}
  (E : ExactTwoTerm dA dB dC) (M : FiniteProjectiveModel R dA)
  [Module.Projective R (TwoTermH0 dC)]

variable
  [InnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) M.P0)]
  [InnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) M.P1)]
  [InnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) (TwoTermH0 dC))]
  [InnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) (M.P0 × TwoTermH0 dC))]

local instance : NormedAddCommGroup (complexTerm (R := R) (K := K) M.P0) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := complexTerm (R := R) (K := K) M.P0)
local instance : NormedAddCommGroup (complexTerm (R := R) (K := K) M.P1) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := complexTerm (R := R) (K := K) M.P1)
local instance : NormedAddCommGroup (complexTerm (R := R) (K := K) (TwoTermH0 dC)) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := complexTerm (R := R) (K := K) (TwoTermH0 dC))
local instance : NormedAddCommGroup (complexTerm (R := R) (K := K) (M.P0 × TwoTermH0 dC)) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := complexTerm (R := R) (K := K) (M.P0 × TwoTermH0 dC))
local instance : InnerProductSpace ℂ (complexTerm (R := R) (K := K) M.P0) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) M.P0))
local instance : InnerProductSpace ℂ (complexTerm (R := R) (K := K) M.P1) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) M.P1))
local instance : InnerProductSpace ℂ (complexTerm (R := R) (K := K) (TwoTermH0 dC)) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) (TwoTermH0 dC)))
local instance : InnerProductSpace ℂ (complexTerm (R := R) (K := K) (M.P0 × TwoTermH0 dC)) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) (M.P0 × TwoTermH0 dC)))

variable
  [FiniteDimensional ℂ (complexTerm (R := R) (K := K) M.P0)]
  [FiniteDimensional ℂ (complexTerm (R := R) (K := K) M.P1)]
  [FiniteDimensional ℂ (complexTerm (R := R) (K := K) (TwoTermH0 dC))]
  [FiniteDimensional ℂ (complexTerm (R := R) (K := K) (M.P0 × TwoTermH0 dC))]

variable
  (p1 : IntegralDeterminantData R K M.P1)
  (b0 : IntegralDeterminantData R K (M.P0 × TwoTermH0 dC))
  {W0 W1 : Type*} [AddCommGroup W0] [Module ℂ W0]
  [AddCommGroup W1] [Module ℂ W1]
  (eB0 : TwoTermH0 (complexDifferential (R := R) (K := K) (ExtensionModel.differential E M)) ≃ₗ[ℂ] W0)
  (eB1 : TwoTermH1 (complexDifferential (R := R) (K := K) (ExtensionModel.differential E M)) ≃ₗ[ℂ] W1)

/- Same original product contraction followed by arbitrary final cohomology
coordinates. This proves the comparison; no square or map equality is assumed.
The inferred conclusion retains originalIntegralCohomologyCoordinate literally. -/
include E M p1 b0 eB0 eB1 in
theorem originalMiddlePointPasting
    (x : ℂ ⊗[R] LambdaLine b0.lattice p1.lattice) :
    cohomologyExteriorTransport
      ((originalCompatibleProductH0 (R := R) (K := K) E M).trans eB0)
      ((originalCompatibleProductH1 (R := R) (K := K) E M).trans eB1)
      (cohomologyContraction
        (middleDifferential (complexDifferential (R := R) (K := K) M.d)
          (complexDifferential (R := R) (K := K) (ExtensionModel.finiteExtension E M)))
        (originalCompatibleMiddleExterior M p1 b0 x)) =
    cohomologyExteriorTransport eB0 eB1
      (originalIntegralCohomologyCoordinate b0 p1 (ExtensionModel.differential E M) x) := by
  have hprod := LinearEquiv.congr_fun
    (originalCompatibleProduct_contraction (R := R) (K := K) E M)
    (originalCompatibleLeftExterior b0 p1 x)
  simp only [LinearEquiv.trans_apply] at hprod
  have hcoord := actualMiddleIntegralCoordinate_apply
    b0 p1 (ExtensionModel.differential E M) x
  have hpoint := middlePointTransport%
    (originalCompatibleProductH0 (R := R) (K := K) E M)
    (originalCompatibleProductH1 (R := R) (K := K) E M) eB0 eB1
  rw [LinearEquiv.congr_fun hpoint]
  simp only [originalCompatibleMiddleExterior, LinearEquiv.trans_apply]
  rw [hprod, hcoord]
end OriginalMiddlePasting
#check @originalMiddlePointPasting

end ArithCoh.Faltings.RiemannRochConstruction
