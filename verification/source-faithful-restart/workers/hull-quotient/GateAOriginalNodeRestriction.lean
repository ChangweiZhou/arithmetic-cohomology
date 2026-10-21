import GateAFormalChartSections
import LocalSourceBindingFormalThetaDomain
/-!
UNVERIFIED DRAFT: actual inverse-sheaf naturality for original node sections.
This contains no overlap-coordinate claim. It is a prerequisite for comparing
the original node coefficients with the literal completed-localization maps.
Compile only after the A-lane handoff, in the corrected inversion context.
-/
noncomputable section
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateAOriginalNodeRestriction
open NumberField Iut.LocalConstruct ActualNativeTateBase ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

local instance : IsAdicRing
    (annulusIdealOfDefinition (Integers D w) (maximalIdeal D w)
      (parameter D w htwo hw)) :=
  annulus_isAdicRing _ _ _ (maximalIdeal_fg D w)

abbrev nodeSpace := FormalSpectrum.locallyRingedSpaceObj
  (annulusIdealOfDefinition (Integers D w) (maximalIdeal D w)
    (parameter D w htwo hw))

/-- Original polynomial as an actual formal-node global section. -/
def polynomialGlobalSection (f : MvPolynomial (Fin 2) (Integers D w)) :=
  (FormalSpectrum.globalSectionsEquiv
    (annulusIdealOfDefinition (Integers D w) (maximalIdeal D w)
      (parameter D w htwo hw))).symm (nodePolynomialMap D w htwo hw f)

/-- The original node section on the image of any actual subopen of its node. -/
def nodeSectionOn (i : ULift.{u} ℤ)
    (U : Opens (nodeSpace D w htwo hw))
    (f : MvPolynomial (Fin 2) (Integers D w)) :=
  (PresheafedSpace.IsOpenImmersion.invApp
    (rootChart D w htwo hw i).toHom U).hom
    (((nodeSpace D w htwo hw).presheaf.map
      (homOfLE (show U ≤ ⊤ from le_top)).op).hom
        (polynomialGlobalSection D w htwo hw f))

/-- Restriction of the literal original nodeSection is exactly its original
inverse-sheaf construction on the image subopen. No coordinate/germ premise. -/
theorem nodeSection_restrict (i : ULift.{u} ℤ)
    (U : Opens (nodeSpace D w htwo hw))
    (f : MvPolynomial (Fin 2) (Integers D w)) :
    ((sourceSpace D w htwo hw).presheaf.map
      ((PresheafedSpace.IsOpenImmersion.opensFunctor
        (rootChart D w htwo hw i).toHom).op.map
        (homOfLE (show U ≤ ⊤ from le_top)).op)).hom
      (nodeSection D w htwo hw i f) =
    nodeSectionOn D w htwo hw i U f := by
  exact (GateAFormalChartSections.invApp_restrict
    (rootChart D w htwo hw i).toHom ⊤ U le_top
      (polynomialGlobalSection D w htwo hw f)).symm

end Iut.SourceFaithful.GateAOriginalNodeRestriction
#print axioms Iut.SourceFaithful.GateAOriginalNodeRestriction.nodeSection_restrict
