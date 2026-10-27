import GateANativeThetaRootKernelBridge
import GateACuspRootFormalChart
import FormalSchemes.Sections

/-!
UNVERIFIED actual sheaf-section transport. Ordinary root localization is NOT
identified with a formal open: its signed element is first mapped into the
actual adic-completed localization, then through the formal structure-sheaf
basic-open equivalence. Global restriction/transition compatibility and gluing
on the actual root cover remain to be proved; no algebraic model is assumed.
-/
noncomputable section
open AlgebraicGeometry FormalSpectrum Opposite
universe u
namespace Iut.SourceFaithful.GateAThetaObjectFormalSection
open NumberField Iut.LocalConstruct ActualNativeTateBase
open GateACuspRootAlgebra GateACuspRootFormalChart
open GateANativeThetaSheetDoubleRoot GateANativeThetaSheetRootOpen
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
  {N : ℕ} (hN : 0 < N) (i : ℤ)

abbrev originalRootIdeal : Ideal (OriginalRootRing D w htwo hw hN i) :=
  rootIdeal (annulusIdealOfDefinition (Integers D w) (maximalIdeal D w)
    (parameter D w htwo hw))
    (doubledCoeff (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
      (parameter_mem D w htwo hw) hN i) N

/-- The literal signed element after genuine adic completion of its root open. -/
def completedSigned : awayCompletion (originalRootIdeal D w htwo hw hN i)
    (xi D w htwo hw hN i) :=
  algebraMap (RootOpen D w htwo hw hN i)
    (awayCompletion (originalRootIdeal D w htwo hw hN i) (xi D w htwo hw hN i))
      (signedCoordinate D w htwo hw hN i)

/-- A section of the ACTUAL formal structure sheaf on its original root basic open. -/
def signedSection : (structureSheaf (originalRootIdeal D w htwo hw hN i)).presheaf.obj
    (op (basicOpen (originalRootIdeal D w htwo hw hN i) (xi D w htwo hw hN i))) := by
  letI := rootTopology (annulusIdealOfDefinition (Integers D w) (maximalIdeal D w)
    (parameter D w htwo hw))
    (doubledCoeff (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
      (parameter_mem D w htwo hw) hN i) N
  haveI := annulus_isAdicRing (Integers D w) (maximalIdeal D w)
    (parameter D w htwo hw) (IsNoetherian.noetherian _)
  haveI := rootAlg_isAdicRing (annulusIdealOfDefinition (Integers D w) (maximalIdeal D w)
    (parameter D w htwo hw))
    (doubledCoeff (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
      (parameter_mem D w htwo hw) hN i) N hN
  exact (sectionsBasicOpenEquiv (originalRootIdeal D w htwo hw hN i)
    (xi D w htwo hw hN i)).symm (completedSigned D w htwo hw hN i)

end Iut.SourceFaithful.GateAThetaObjectFormalSection
#print axioms Iut.SourceFaithful.GateAThetaObjectFormalSection.completedSigned
#print axioms Iut.SourceFaithful.GateAThetaObjectFormalSection.signedSection
