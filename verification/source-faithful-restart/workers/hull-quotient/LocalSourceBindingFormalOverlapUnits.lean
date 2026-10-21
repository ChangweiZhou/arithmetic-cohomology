import GateAFormalOverlapAdic
noncomputable section
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits
open NumberField Iut.LocalConstruct ActualNativeTateBase ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000


/-- The literal completed-localization overlap mapped into the original chain. -/
def overlapMap (i : ULift.{u} ℤ) :=
  annulusOverlapChart (Integers D w) (maximalIdeal D w) (parameter D w htwo hw) ≫
    rootChart D w htwo hw i

local instance overlapMap_open (i : ULift.{u} ℤ) :
    LocallyRingedSpace.IsOpenImmersion (overlapMap D w htwo hw i) := by
  letI := rootChart_open D w htwo hw i
  letI := isOpenImmersion_annulusOverlapChart (Integers D w) (maximalIdeal D w)
    (parameter D w htwo hw) (maximalIdeal_fg D w)
  exact @LocallyRingedSpace.IsOpenImmersion.comp _ _ _
    (annulusOverlapChart (Integers D w) (maximalIdeal D w) (parameter D w htwo hw))
    (isOpenImmersion_annulusOverlapChart _ _ _ (maximalIdeal_fg D w))
    (rootChart D w htwo hw i) (rootChart_open D w htwo hw i)

/-- This is an actual open in the original chain, retaining its integer sheet. -/
def overlapOpen (i : ULift.{u} ℤ) : Opens (sourceSpace D w htwo hw) :=
  (PresheafedSpace.IsOpenImmersion.opensFunctor
    (overlapMap D w htwo hw i).toHom).obj ⊤


/-- For the actual adjacent integer labels, the completed-localization
open is exactly the intersection of the two original node images. -/
theorem overlapMap_range {i j : ULift.{u} ℤ} (hij : j.down-i.down=1) :
    Set.range (overlapMap D w htwo hw i).base =
      Set.range (rootChart D w htwo hw i).base ∩
        Set.range (rootChart D w htwo hw j).base := by
  have hne : i ≠ j := by intro he; subst j; simp at hij
  calc
    Set.range (overlapMap D w htwo hw i).base =
        Set.range (pairMap D w htwo hw i j).base := by
      symm
      exact Iut.SourceFaithful.GateAOpenImage.range_tate_forward_comp
        (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
        (parameter_mem D w htwo hw) (maximalIdeal_fg D w) hij
        (rootChart D w htwo hw i)
    _ = _ := pairMap_range D w htwo hw i j


/-- Equality of the ACTUAL opens, not only a pointwise overlap model. -/
theorem overlapOpen_eq {i j : ULift.{u} ℤ} (hij : j.down-i.down=1) :
    overlapOpen D w htwo hw i =
      chartOpen D w htwo hw i ⊓ chartOpen D w htwo hw j := by
  apply SetLike.coe_injective
  change Set.image (overlapMap D w htwo hw i).base Set.univ =
    Set.image (rootChart D w htwo hw i).base Set.univ ∩
    Set.image (rootChart D w htwo hw j).base Set.univ
  simpa only [Set.image_univ] using overlapMap_range D w htwo hw hij


/-- Laurent polynomials enter actual sections through completion, the original
localization chart and the original chain structure sheaf. -/
def overlapLaurentSection (i : ULift.{u} ℤ) :
    LaurentPolynomial (Integers D w) →+*
      (sourceSpace D w htwo hw).presheaf.obj (op (overlapOpen D w htwo hw i)) :=
  (PresheafedSpace.IsOpenImmersion.invApp
    (overlapMap D w htwo hw i).toHom ⊤).hom.comp
    ((FormalSpectrum.globalSectionsEquiv (overlapIdeal D w htwo hw)).symm.toRingHom.comp
      ((annulusOverlapChartRingEquiv (Integers D w) (maximalIdeal D w)
        (parameter D w htwo hw) (maximalIdeal_fg D w)).symm.toRingHom.comp
        (algebraMap (LaurentPolynomial (Integers D w))
          (RestrictedLaurentSeries (Integers D w) (maximalIdeal D w)))))

/-- The genuine T² transition, now a section of the original formal structure sheaf. -/
def quadraticTransition (i : ULift.{u} ℤ) :=
  overlapLaurentSection D w htwo hw i (LaurentPolynomial.T 2)

/-- Invertibility is proved in that actual section ring. -/
theorem quadraticTransition_isUnit (i : ULift.{u} ℤ) :
    IsUnit (quadraticTransition D w htwo hw i) :=
  (LaurentPolynomial.isUnit_T 2).map (overlapLaurentSection D w htwo hw i)

/-- The very same T² section transported to the actual node intersection. -/
def intersectionTransition {i j : ULift.{u} ℤ} (hij : j.down-i.down=1) :=
  ((sourceSpace D w htwo hw).presheaf.map
    (eqToHom (congrArg op (overlapOpen_eq D w htwo hw hij)))).hom
      (quadraticTransition D w htwo hw i)

theorem intersectionTransition_isUnit {i j : ULift.{u} ℤ} (hij : j.down-i.down=1) :
    IsUnit (intersectionTransition D w htwo hw hij) :=
  (quadraticTransition_isUnit D w htwo hw i).map
    ((sourceSpace D w htwo hw).presheaf.map
      (eqToHom (congrArg op (overlapOpen_eq D w htwo hw hij)))).hom

/-- Both original local divisor equations, including their coordinate units,
retain the exact transition after passage to the actual formal overlap. -/
theorem original_divisor_transition (i : ULift.{u} ℤ) :
    overlapLaurentSection D w htwo hw i
      (ActualQuadraticThetaDivisor.forward D w htwo hw
        (ActualQuadraticThetaDivisor.localEquation D w htwo hw i.down)) =
    quadraticTransition D w htwo hw i *
      overlapLaurentSection D w htwo hw i
        (ActualQuadraticThetaDivisor.backward D w htwo hw
          (ActualQuadraticThetaDivisor.localEquation D w htwo hw (i.down+1))) := by
  rw [ActualQuadraticThetaDivisor.adjacent_transition, map_mul]
  rfl

end Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits

#print axioms Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits.pairMap_range
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits.triple_node_inter_eq_empty
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits.overlapOpen_eq
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits.overlapLaurentSection
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits.quadraticTransition_isUnit
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits.intersectionTransition_isUnit
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits.original_divisor_transition
