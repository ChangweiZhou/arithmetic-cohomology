import GateAOriginalOverlapRestriction
import GateAFormalBackwardSectionConsumer
import GateAOriginalNeighborMap
/-! Adjacent compatibility of the ORIGINAL quadratic divisor local equations on
the actual inversion-glued formal chain.

On the actual overlap open of the nodes `i` and `j = i+1`, the restriction of
the original node section of `localEquation i` equals the original quadratic
`T²` transition times the restriction of the node section of
`localEquation (i+1)` from the NEIGHBORING node. The neighbor side is computed
through the original inversion gluing (`rootChart_neighbor`) and the checked
backward section restriction; the Laurent identity is the existing
`original_divisor_transition`. Nothing is assumed: this is the sheaf-level
compatibility needed by Oka's `modTwistMk` global-section constructor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateAOriginalDivisorCompatibility
open GateAOriginalOverlapRestriction

section Generic
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (q : R)
local instance : IsAdicRing (annulusIdealOfDefinition R I q) :=
  annulus_isAdicRing _ _ _ (IsNoetherian.noetherian I)
local instance : IsAdicRing
    (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q)) :=
  isAdicRing_awayCompletionIdeal _ _
    (annulusIdealOfDefinition_fg _ _ _ (IsNoetherian.noetherian I))
local instance backwardChart_open : LocallyRingedSpace.IsOpenImmersion
    ((annulusChartTransitionInvSpf R I q (IsNoetherian.noetherian I)).hom ≫
      annulusOverlapChartY R I q) := by
  letI := LocallyRingedSpace.IsOpenImmersion.of_isIso
    (annulusChartTransitionInvSpf R I q (IsNoetherian.noetherian I)).hom
  letI := isOpenImmersion_annulusOverlapChartY R I q (IsNoetherian.noetherian I)
  exact LocallyRingedSpace.IsOpenImmersion.comp _ _
variable {Y : LocallyRingedSpace.{u}}
  (f : locallyRingedSpaceObj (annulusIdealOfDefinition R I q) ⟶ Y)
  [LocallyRingedSpace.IsOpenImmersion f]

theorem genOverlapSectionAlong_apply (m : locallyRingedSpaceObj
      (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q)) ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion m] (x : LaurentPolynomial R) :
    genOverlapSectionAlong R I q m x =
      (PresheafedSpace.IsOpenImmersion.invApp m.toHom ⊤).hom
        ((globalSectionsEquiv (awayCompletionIdeal (annulusIdealOfDefinition R I q)
          (overlapX R I q))).symm
          ((annulusOverlapChartRingEquiv R I q (IsNoetherian.noetherian I)).symm
            (algebraMap (LaurentPolynomial R) (RestrictedLaurentSeries R I) x))) := rfl

omit [LocallyRingedSpace.IsOpenImmersion f] in
theorem backward_comp_toHom :
    (((annulusChartTransitionInvSpf R I q (IsNoetherian.noetherian I)).hom ≫
        annulusOverlapChartY R I q).toHom ≫ f.toHom :
      (locallyRingedSpaceObj (awayCompletionIdeal (annulusIdealOfDefinition R I q)
        (overlapX R I q))).toPresheafedSpace ⟶ Y.toPresheafedSpace) =
      ((annulusChartTransitionInvSpf R I q (IsNoetherian.noetherian I)).hom ≫
        annulusOverlapChartY R I q ≫ f).toHom := by
  rw [← Category.assoc]
  rfl

/-- Generic backward restriction along any open immersion EQUAL to the
inversion-chart composite into the neighboring node. -/
theorem gen_backward_along (m : locallyRingedSpaceObj
      (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q)) ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion m]
    (hm : m = (annulusChartTransitionInvSpf R I q (IsNoetherian.noetherian I)).hom ≫
      annulusOverlapChartY R I q ≫ f)
    (h : (PresheafedSpace.IsOpenImmersion.opensFunctor m.toHom).obj ⊤ ≤
      (PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom).obj ⊤)
    (p : MvPolynomial (Fin 2) R) :
    genOverlapSectionAlong R I q m (GateANodePolynomialBackward.backward R q p) =
      (Y.presheaf.map (homOfLE h).op).hom (genNodeSection R I q f p) := by
  subst hm
  exact (genOverlapSectionAlong_apply R I q _ _).trans
    ((GateAEqualOpenSectionMaps.invApp_eq_of_eq _ _ (backward_comp_toHom R I q f) ⊤ _).symm.trans
      ((congrArg (fun z => (Y.presheaf.map (eqToHom (congrArg op
        (GateAEqualOpenSectionMaps.image_eq_of_eq _ _ (backward_comp_toHom R I q f) ⊤)))).hom z)
        (GateAFormalBackwardSectionConsumer.backward_restriction R I q f p)).trans
        ((presheaf_map_map _ _ _ _ _).trans
          (congrArg (fun z => (Y.presheaf.map (homOfLE h).op).hom z)
            (genNodeSection_apply R I q f p).symm))))
end Generic

open NumberField Iut.LocalConstruct ActualNativeTateBase ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain LocalSourceBindingFormalOverlapUnits
  ActualQuadraticThetaDivisor
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- The actual overlap open lies in the NEIGHBORING node image. -/
theorem overlap_le_next {i j : ULift.{u} ℤ} (hij : j.down - i.down = 1) :
    overlapOpen D w htwo hw i ≤ chartOpen D w htwo hw j := by
  rw [overlapOpen_eq D w htwo hw hij]
  exact inf_le_right

/-- The original backward Laurent branch is literally the generic one. -/
theorem backward_eq :
    ActualQuadraticThetaDivisor.backward D w htwo hw =
      GateANodePolynomialBackward.backward (Integers D w) (parameter D w htwo hw) := rfl

set_option maxHeartbeats 1000000 in
/-- Original backward section equation: the restriction of the NEIGHBORING
node section to the actual overlap open is its backward Laurent section. -/
theorem nodeSection_backward {i j : ULift.{u} ℤ} (hij : j.down - i.down = 1)
    (p : MvPolynomial (Fin 2) (Integers D w)) :
    overlapLaurentSection D w htwo hw i (ActualQuadraticThetaDivisor.backward D w htwo hw p) =
      ((sourceSpace D w htwo hw).presheaf.map
        (homOfLE (overlap_le_next D w htwo hw hij)).op).hom
        (nodeSection D w htwo hw j p) :=
  (congrFun (congrArg DFunLike.coe (overlapLaurentSection_eq D w htwo hw i))
      (ActualQuadraticThetaDivisor.backward D w htwo hw p)).trans
    ((congrArg (@genOverlapSectionAlong (Integers D w) inferInstance inferInstance
        (maximalIdeal D w) (parameter D w htwo hw) (rootChain D w htwo hw).toLocallyRingedSpace
        (overlapMap D w htwo hw i) (overlapMap_isOpenImmersion D w htwo hw i))
        (congrFun (congrArg DFunLike.coe (backward_eq D w htwo hw)) p)).trans
      ((@gen_backward_along (Integers D w) inferInstance inferInstance (maximalIdeal D w)
        (parameter D w htwo hw) (rootChain D w htwo hw).toLocallyRingedSpace
        (rootChart D w htwo hw j) (rootChart_open D w htwo hw j)
        (overlapMap D w htwo hw i) (overlapMap_isOpenImmersion D w htwo hw i)
        (GateAOriginalNeighborMap.rootChart_neighbor D w htwo hw i j hij)
        (overlap_le_next D w htwo hw hij) p).trans
        (congrArg (fun z => ((sourceSpace D w htwo hw).presheaf.map
          (homOfLE (overlap_le_next D w htwo hw hij)).op).hom z)
          (congrFun (congrArg DFunLike.coe (nodeSection_eq D w htwo hw j)) p).symm)))

/-- **Adjacent divisor compatibility on the actual overlap open.** The original
node section of `localEquation i`, restricted to the actual overlap, equals the
original quadratic transition times the restriction of the neighboring node
section of `localEquation (i+1)`. -/
theorem divisor_overlap_compat {i j : ULift.{u} ℤ} (hij : j.down - i.down = 1) :
    ((sourceSpace D w htwo hw).presheaf.map
        (homOfLE (overlap_le_chart D w htwo hw i)).op).hom
        (nodeSection D w htwo hw i (localEquation D w htwo hw i.down)) =
      quadraticTransition D w htwo hw i *
        ((sourceSpace D w htwo hw).presheaf.map
          (homOfLE (overlap_le_next D w htwo hw hij)).op).hom
          (nodeSection D w htwo hw j (localEquation D w htwo hw (i.down + 1))) :=
  (nodeSection_forward D w htwo hw i _).symm.trans
    ((original_divisor_transition D w htwo hw i).trans
      (congrArg (fun z => quadraticTransition D w htwo hw i * z)
        (nodeSection_backward D w htwo hw hij _)))

/-- The same compatibility on the literal intersection of the two original node
images, with the original `intersectionTransition`. -/
theorem divisor_intersection_compat {i j : ULift.{u} ℤ} (hij : j.down - i.down = 1) :
    ((sourceSpace D w htwo hw).presheaf.map
        (homOfLE (inf_le_left : chartOpen D w htwo hw i ⊓ chartOpen D w htwo hw j ≤
          chartOpen D w htwo hw i)).op).hom
        (nodeSection D w htwo hw i (localEquation D w htwo hw i.down)) =
      intersectionTransition D w htwo hw hij *
        ((sourceSpace D w htwo hw).presheaf.map
          (homOfLE (inf_le_right : chartOpen D w htwo hw i ⊓ chartOpen D w htwo hw j ≤
            chartOpen D w htwo hw j)).op).hom
          (nodeSection D w htwo hw j (localEquation D w htwo hw (i.down + 1))) := by
  have h := congrArg (fun z => ((sourceSpace D w htwo hw).presheaf.map
    (eqToHom (congrArg op (overlapOpen_eq D w htwo hw hij)))).hom z)
    (divisor_overlap_compat D w htwo hw hij)
  simp only [map_mul] at h
  rw [presheaf_map_map, presheaf_map_map] at h
  exact h
end Iut.SourceFaithful.GateAOriginalDivisorCompatibility
#print axioms Iut.SourceFaithful.GateAOriginalDivisorCompatibility.gen_backward_along
#print axioms Iut.SourceFaithful.GateAOriginalDivisorCompatibility.nodeSection_backward
#print axioms Iut.SourceFaithful.GateAOriginalDivisorCompatibility.divisor_overlap_compat
#print axioms Iut.SourceFaithful.GateAOriginalDivisorCompatibility.divisor_intersection_compat
