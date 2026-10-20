import SourceThetaDataCarrier
import ActualOriginalThetaMarkedPathExistence
import ActualOriginalThetaResidueConstruction
import ActualOriginalThetaDivisionChartGeometric

/-!
# Geometric connectedness of the SAME native ring, and the path with constructed inputs

`GeometricRing h27 D w = (nativeAffine h27 D w).R ⊗[K] PadicAlgCl` is the literal geometric base
change used by the marked-path construction.  Its connectedness was an explicit input of
`ActualOriginalThetaMarkedPathExistence`.  Here it is PROVED:

1. `nativeToDivision : R → DivisionRing` (restriction along the genuine fixed-field inclusion
   of the M-quotient field into the original division field) is injective and `K`-linear;
2. base change along the field extension `PadicAlgCl / K` is flat, so
   `R ⊗[K] PadicAlgCl ↪ DivisionRing ⊗[K] PadicAlgCl`;
3. `DivisionRing ⊗[K] L` is a domain for every field `L` (marked chart,
   `ActualOriginalThetaDivisionChartGeometric.isDomain_divRing_tensor`);
4. hence `GeometricRing` is a (nonzero) domain and `Spec GeometricRing` is connected.

Combining with the constructed residue `originalPointResidue`
(`ActualOriginalThetaResidueConstruction`), the existing path theorem
`exists_pointed_arithmetic_path` is applied at the exact endpoints with NO residue or
connectedness premise.  The only remaining input there is the arithmetic bundle
`A : ArithmeticProjection` (which itself carries etale and tempered surjectivity; nothing here
derives those).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaGeometricConnected
open NumberField CategoryTheory Iut.Anabelian Pi1.Orbifold
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaResidueLocal ActualOriginalThetaResiduePaths
open ActualOriginalThetaConstantCoverPath ActualOriginalThetaMarkedPathWitness
open ActualOriginalThetaMarkedPathExistence ActualOriginalThetaResidueConstruction
open scoped TensorProduct
attribute [local instance low] Classical.propDecidable

variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)
local instance nativePadic : Algebra ℚ_[ActualNonarchPrimeStrip.prime D w] (K h27 D w) :=
  ActualOriginalThetaConstantCoverPath.nativePadic h27 D w
local instance constantsAlgebra : Algebra (K h27 D w)
    (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
  ActualOriginalThetaConstantCoverPath.constantsAlgebra h27 D w

/-- The native-to-division restriction is injective. -/
theorem nativeToDivision_injective : Function.Injective (nativeToDivision h27 D w) := by
  intro a b h
  apply (nativeCoordinateEquiv h27 D w).injective
  exact Subtype.ext (Subtype.ext (congrArg (fun y => y.1.1) h))

/-- The restriction as a `K`-algebra map (constants are preserved literally). -/
def nativeToDivisionAlg : (nativeAffine h27 D w).R →ₐ[K h27 D w] DivisionRing h27 D w :=
  { nativeToDivision h27 D w with commutes' := nativeToDivision_base h27 D w }

/-- The actual division normalization is a domain (it is an integral closure in a field). -/
instance divisionRing_isDomain : IsDomain (DivisionRing h27 D w) :=
  inferInstanceAs (IsDomain (Pi1.Orbifold.CoordRing (K h27 D w)
    (Genuine.xG (E h27 D w)) (DivisionField h27 D w)))

instance nativeR_isDomain : IsDomain (nativeAffine h27 D w).R :=
  (nativeToDivision_injective h27 D w).isDomain (nativeToDivision h27 D w)

/-- **The literal geometric ring is a domain.** -/
theorem isDomain_geometricRing : IsDomain (GeometricRing h27 D w) := by
  letI : IsDomain (DivisionRing h27 D w ⊗[K h27 D w]
      PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
    ActualOriginalThetaDivisionChartGeometric.isDomain_divRing_tensor
      (E h27 D w) (localCurve h27 D w).level (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))
  let f := Algebra.TensorProduct.map (nativeToDivisionAlg h27 D w)
    (AlgHom.id (K h27 D w) (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)))
  have hf : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := PadicAlgCl
      (ActualNonarchPrimeStrip.prime D w)) (nativeToDivisionAlg h27 D w).toLinearMap
      (nativeToDivision_injective h27 D w)
  haveI : Nontrivial (GeometricRing h27 D w) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain (K h27 D w) _ _
      (algebraMap (K h27 D w) (nativeAffine h27 D w).R).injective
      (algebraMap (K h27 D w) (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))).injective
  exact hf.isDomain f.toRingHom

/-- **Geometric connectedness** of the literal original Spec(R ⊗_K PadicAlgCl). -/
instance connectedSpace_geometric :
    ConnectedSpace (AlgebraicGeometry.Spec (.of (GeometricRing h27 D w))) := by
  haveI : IsDomain (CommRingCat.of (GeometricRing h27 D w)) := isDomain_geometricRing h27 D w
  exact @IrreducibleSpace.connectedSpace _ _
    (@AlgebraicGeometry.instIrreducibleSpaceCarrierCarrierCommRingCatSpecOfIsDomainCarrier
      (.of (GeometricRing h27 D w)) this)

variable (A : ConstantRestrictionData h27 D w)
variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)

/-- **The marked path at the exact endpoints with constructed residue and connectedness.**
For every original root `z` and label `j`, at the CONSTRUCTED residue
`originalPointResidue`, there is an actual ALL-cover geometric path with the fixed native
constant pointing and the arithmetic section square.  Remaining premise: `A`. -/
theorem exists_constructed_pointed_arithmetic_path :
    ∃ gamma : GeometricPath h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j),
      IsNativeConstantPointed h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j)
          gamma A ∧
        (A.etaleProjection h27 D w).comp
          (etaleDecomposition h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j)
            gamma) = MonoidHom.id _ :=
  exists_pointed_arithmetic_path h27 D w A htwo hw z j _

end Iut.SourceFaithful.ActualOriginalThetaGeometricConnected
