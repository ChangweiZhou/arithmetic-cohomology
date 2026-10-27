import GateANativeThetaSheetDoubleChain
import GateARootChainToChain
import GateANativeThetaRootKernelBridge

/-!
UNVERIFIED actual formal root-cover construction, using the existing inversion
formal glue datum and its actual adic completed overlaps. No Spec-of-completion
open-immersion inference is made. This retains every integer chart and every
root sheet. It does not construct the original finite-level algebraic model or
identify this with the all-N actualTower.q(2N) source, TempObj, E or hJoint.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateAThetaObjectGlobalCover
open NumberField Iut.LocalConstruct ActualNativeTateBase
open GateANativeThetaSheetDoubleRoot GateARootChainActual GateARootChainGlue
open GateARootChainToChain
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
  {N : ℕ} (hN : 0 < N)

/-- Actual doubled coefficients and squared overlap unit on the retained base. -/
def originalData : ActualRootChainData (Integers D w) (maximalIdeal D w)
    (parameter D w htwo hw) (IsNoetherian.noetherian _) N :=
  doubledRootChainData (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
    (parameter_mem D w htwo hw) hN (IsNoetherian.noetherian _)

/-- A genuine glued formal scheme, not a family of compatible scalar values. -/
def originalCover : FormalScheme.{u} :=
  (originalData D w htwo hw hN).actualRootChainCover
    (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
    (IsNoetherian.noetherian _) (parameter_mem D w htwo hw) hN

/-- The actual chart projections glue into a global morphism to the original chain. -/
def originalProjection : (originalCover D w htwo hw hN).toLocallyRingedSpace ⟶
    (tateChainInv (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
      (parameter_mem D w htwo hw) (IsNoetherian.noetherian _)).toLocallyRingedSpace :=
  GateARootChainToChain.ActualRootChainData.toTateChainInv
    (originalData D w htwo hw hN) (parameter_mem D w htwo hw) hN

/-- Original integer chart labels are retained by the global projection. -/
lemma originalProjection_chart (i : ULift.{u} ℤ) :
    ((originalData D w htwo hw hN).toRootChainData.formalGlueData
      (parameter_mem D w htwo hw) (IsNoetherian.noetherian _) hN).ι i ≫
      originalProjection D w htwo hw hN =
    GateARootChainToChain.ActualRootChainData.chartProj
      (originalData D w htwo hw hN) (parameter_mem D w htwo hw) i :=
  GateARootChainToChain.ActualRootChainData.ι_toTateChainInv
    (originalData D w htwo hw hN) (parameter_mem D w htwo hw) hN i

end Iut.SourceFaithful.GateAThetaObjectGlobalCover
#print axioms Iut.SourceFaithful.GateAThetaObjectGlobalCover.originalCover
#print axioms Iut.SourceFaithful.GateAThetaObjectGlobalCover.originalProjection_chart
