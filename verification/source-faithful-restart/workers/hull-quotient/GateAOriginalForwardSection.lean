import GateAFormalForwardSection
import LocalSourceBindingFormalOverlapUnits
/-! Exact forward-section equation on the original native inversion-glued chain.
Its type is inherited from the literal generic chart/sheaf calculation, avoiding
repeated normalization of the original glued carrier in elaboration. -/
noncomputable section
set_option linter.defProp false
open AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateAOriginalForwardSection
open NumberField Iut.LocalConstruct ActualNativeTateBase ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain LocalSourceBindingFormalOverlapUnits
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
local instance : IsAdicRing
    (annulusIdealOfDefinition (Integers D w) (maximalIdeal D w)
      (parameter D w htwo hw)) :=
  annulus_isAdicRing _ _ _ (maximalIdeal_fg D w)

/-- Restriction of the literal original node polynomial section is its literal
forward Laurent section through the same original completed localization. -/
@[irreducible] def original_forward_restriction (i : ULift.{u} ℤ)
    (p : MvPolynomial (Fin 2) (Integers D w)) :=
  @GateAFormalForwardSection.forward_restriction.{u}
    (Integers D w) inferInstance inferInstance (maximalIdeal D w)
    (parameter D w htwo hw) (rootChain D w htwo hw).toLocallyRingedSpace
    (rootChart D w htwo hw i) (rootChart_open D w htwo hw i) p
end Iut.SourceFaithful.GateAOriginalForwardSection
#print axioms Iut.SourceFaithful.GateAOriginalForwardSection.original_forward_restriction
