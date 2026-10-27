import GateAThetaObjectGlobalCover
import GateAThetaObjectFormalSection

/-!
UNVERIFIED genuine global root-open construction on the retained formal cover.
The open is the union of the actual formal-chart images of D(xi_i), retaining
all integer charts and finite sheets. Local signed sections are transported by
the actual open-immersion sheaf isomorphism, not ordinary Spec localization.
Their agreement on actual completed overlaps, and hence the global signed
section, is still owed. No finite-level model/TempObj identification is assumed.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry FormalSpectrum Opposite
universe u
namespace Iut.SourceFaithful.GateAThetaObjectGlobalRootOpen
open NumberField Iut.LocalConstruct ActualNativeTateBase
open GateAThetaObjectGlobalCover GateAThetaObjectFormalSection
open GateANativeThetaSheetRootOpen GateARootChainGlue
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
  {N : ℕ} (hN : 0 < N)

/-- The root principal open inside each ACTUAL formal root patch. -/
def patchRootOpen (i : ULift.{u} ℤ) : TopologicalSpace.Opens
    ((originalData D w htwo hw hN).toRootChainData.U i.down) :=
  basicOpen (originalRootIdeal D w htwo hw hN i.down) (xi D w htwo hw hN i.down)

/-- Its actual open image under the formal gluing patch inclusion. -/
def patchRootImage (i : ULift.{u} ℤ) : TopologicalSpace.Opens
    (originalCover D w htwo hw hN).toLocallyRingedSpace :=
  (LocallyRingedSpace.IsOpenImmersion.opensFunctor
    (((originalData D w htwo hw hN).toRootChainData.formalGlueData
      (parameter_mem D w htwo hw) (IsNoetherian.noetherian _) hN).ι i)).obj
    (patchRootOpen D w htwo hw hN i)

/-- The genuine root-open of the global formal cover, without discarding sheets. -/
def globalRootOpen : TopologicalSpace.Opens
    (originalCover D w htwo hw hN).toLocallyRingedSpace :=
  ⨆ i : ULift.{u} ℤ, patchRootImage D w htwo hw hN i

/-- Local signed section on its actual GLOBAL patch image. -/
def patchSignedSection (i : ULift.{u} ℤ) :
    (originalCover D w htwo hw hN).toLocallyRingedSpace.presheaf.obj
      (op (patchRootImage D w htwo hw hN i)) :=
  (LocallyRingedSpace.IsOpenImmersion.invApp
    (((originalData D w htwo hw hN).toRootChainData.formalGlueData
      (parameter_mem D w htwo hw) (IsNoetherian.noetherian _) hN).ι i)
    (patchRootOpen D w htwo hw hN i)).hom
      (signedSection D w htwo hw hN i.down)

end Iut.SourceFaithful.GateAThetaObjectGlobalRootOpen
#print axioms Iut.SourceFaithful.GateAThetaObjectGlobalRootOpen.globalRootOpen
#print axioms Iut.SourceFaithful.GateAThetaObjectGlobalRootOpen.patchSignedSection
