import GateAOriginalForwardSection
import GateAEqualOpenSectionMaps
/-! Original forward section restriction on the actual inversion-glued chain.
The identity is first proved for an ARBITRARY open immersion of the original
completed node (generic sections defined by the very same composites as the
original `overlapLaurentSection`/`nodeSection`), then specialized to the actual
original chart. This avoids normalizing the large glued carrier. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateAOriginalOverlapRestriction

/-- Generic: two successive restriction maps of a presheaf agree with any
single restriction map between the same opens (hom-sets of opens are subsingletons). -/
theorem presheaf_map_map {X : TopCat.{u}} (F : TopCat.Presheaf CommRingCat.{u} X)
    {U V W : Opens X} (f1 : op U ⟶ op V) (f2 : op V ⟶ op W) (f3 : op U ⟶ op W)
    (x : F.obj (op U)) :
    (F.map f2).hom ((F.map f1).hom x) = (F.map f3).hom x := by
  rw [← CommRingCat.comp_apply, ← F.map_comp, Subsingleton.elim (f1 ≫ f2) f3]

section Generic
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (q : R)
local instance : IsAdicRing (annulusIdealOfDefinition R I q) :=
  annulus_isAdicRing _ _ _ (IsNoetherian.noetherian I)
local instance : IsAdicRing
    (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q)) :=
  isAdicRing_awayCompletionIdeal _ _
    (annulusIdealOfDefinition_fg _ _ _ (IsNoetherian.noetherian I))
local instance : LocallyRingedSpace.IsOpenImmersion (annulusOverlapChart R I q) :=
  isOpenImmersion_annulusOverlapChart _ _ _ (IsNoetherian.noetherian I)
variable {Y : LocallyRingedSpace.{u}}
  (f : locallyRingedSpaceObj (annulusIdealOfDefinition R I q) ⟶ Y)
  [LocallyRingedSpace.IsOpenImmersion f]

/-- Generic node sections, the same composite as the original `nodeSection`. -/
def genNodeSection : MvPolynomial (Fin 2) R →+*
    Y.presheaf.obj (op ((PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom).obj ⊤)) :=
  (PresheafedSpace.IsOpenImmersion.invApp f.toHom ⊤).hom.comp
    ((globalSectionsEquiv (annulusIdealOfDefinition R I q)).symm.toRingHom.comp
      (GateANodePolynomialForward.nodePolynomialMap R I q))

/-- Generic overlap sections, the same composite as the original `overlapLaurentSection`. -/
def genOverlapSection : LaurentPolynomial R →+*
    Y.presheaf.obj (op ((PresheafedSpace.IsOpenImmersion.opensFunctor
      (annulusOverlapChart R I q ≫ f).toHom).obj ⊤)) :=
  (PresheafedSpace.IsOpenImmersion.invApp (annulusOverlapChart R I q ≫ f).toHom ⊤).hom.comp
    ((globalSectionsEquiv (awayCompletionIdeal (annulusIdealOfDefinition R I q)
      (overlapX R I q))).symm.toRingHom.comp
      ((annulusOverlapChartRingEquiv R I q (IsNoetherian.noetherian I)).symm.toRingHom.comp
        (algebraMap (LaurentPolynomial R) (RestrictedLaurentSeries R I))))

theorem genOverlap_le :
    (PresheafedSpace.IsOpenImmersion.opensFunctor (annulusOverlapChart R I q ≫ f).toHom).obj ⊤ ≤
      (PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom).obj ⊤ :=
  GateADirectOverlapRestriction.compositeImage_le (annulusOverlapChart R I q).toHom f.toHom

theorem genNodeSection_apply (p : MvPolynomial (Fin 2) R) :
    genNodeSection R I q f p = (PresheafedSpace.IsOpenImmersion.invApp f.toHom ⊤).hom
      ((globalSectionsEquiv (annulusIdealOfDefinition R I q)).symm
        (GateANodePolynomialForward.nodePolynomialMap R I q p)) := rfl

theorem genOverlapSection_apply (x : LaurentPolynomial R) :
    genOverlapSection R I q f x =
      (PresheafedSpace.IsOpenImmersion.invApp (annulusOverlapChart R I q ≫ f).toHom ⊤).hom
        ((globalSectionsEquiv (awayCompletionIdeal (annulusIdealOfDefinition R I q)
          (overlapX R I q))).symm
          ((annulusOverlapChartRingEquiv R I q (IsNoetherian.noetherian I)).symm
            (algebraMap (LaurentPolynomial R) (RestrictedLaurentSeries R I) x))) := rfl

theorem gen_forward (p : MvPolynomial (Fin 2) R) :
    genOverlapSection R I q f (GateANodePolynomialForward.forward R q p) =
      (Y.presheaf.map (homOfLE (genOverlap_le R I q f)).op).hom
        (genNodeSection R I q f p) := by
  have hF := GateAFormalForwardSection.forward_restriction R I q f p
  exact (genOverlapSection_apply R I q f _).trans
    ((GateAEqualOpenSectionMaps.invApp_eq_of_eq
      ((annulusOverlapChart R I q).toHom ≫ f.toHom) (annulusOverlapChart R I q ≫ f).toHom
        rfl ⊤ _).symm.trans
      ((congrArg (fun z => (Y.presheaf.map (eqToHom (congrArg op
        (GateAEqualOpenSectionMaps.image_eq_of_eq
          ((annulusOverlapChart R I q).toHom ≫ f.toHom) (annulusOverlapChart R I q ≫ f).toHom
            rfl ⊤)))).hom z) hF).trans
        ((presheaf_map_map _ _ _ _ _).trans
          (congrArg (fun z => (Y.presheaf.map (homOfLE (genOverlap_le R I q f)).op).hom z)
            (genNodeSection_apply R I q f p).symm))))

/-- Generic overlap sections along an arbitrary open immersion `m` (later the
literal original `overlapMap`), the same composite as `overlapLaurentSection`. -/
def genOverlapSectionAlong (m : locallyRingedSpaceObj
      (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q)) ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion m] : LaurentPolynomial R →+*
    Y.presheaf.obj (op ((PresheafedSpace.IsOpenImmersion.opensFunctor m.toHom).obj ⊤)) :=
  (PresheafedSpace.IsOpenImmersion.invApp m.toHom ⊤).hom.comp
    ((globalSectionsEquiv (awayCompletionIdeal (annulusIdealOfDefinition R I q)
      (overlapX R I q))).symm.toRingHom.comp
      ((annulusOverlapChartRingEquiv R I q (IsNoetherian.noetherian I)).symm.toRingHom.comp
        (algebraMap (LaurentPolynomial R) (RestrictedLaurentSeries R I))))

/-- Generic forward restriction along any open immersion EQUAL to the chart composite. -/
theorem gen_forward_along (m : locallyRingedSpaceObj
      (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q)) ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion m] (hm : m = annulusOverlapChart R I q ≫ f)
    (h : (PresheafedSpace.IsOpenImmersion.opensFunctor m.toHom).obj ⊤ ≤
      (PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom).obj ⊤)
    (p : MvPolynomial (Fin 2) R) :
    genOverlapSectionAlong R I q m (GateANodePolynomialForward.forward R q p) =
      (Y.presheaf.map (homOfLE h).op).hom (genNodeSection R I q f p) := by
  subst hm
  exact gen_forward R I q f p

end Generic

open NumberField Iut.LocalConstruct ActualNativeTateBase ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain LocalSourceBindingFormalOverlapUnits
  ActualQuadraticThetaDivisor
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

theorem overlap_le_chart (i : ULift.{u} ℤ) :
    overlapOpen D w htwo hw i ≤ chartOpen D w htwo hw i := by
  rintro y ⟨z,hz,rfl⟩
  exact ⟨(annulusOverlapChart (Integers D w) (maximalIdeal D w)
    (parameter D w htwo hw)).base z, trivial, rfl⟩

local instance overlapMap_isOpenImmersion (i : ULift.{u} ℤ) :
    LocallyRingedSpace.IsOpenImmersion (overlapMap D w htwo hw i) :=
  @LocallyRingedSpace.IsOpenImmersion.comp _ _ _
    (annulusOverlapChart (Integers D w) (maximalIdeal D w) (parameter D w htwo hw))
    (isOpenImmersion_annulusOverlapChart _ _ _ (maximalIdeal_fg D w))
    (rootChart D w htwo hw i) (rootChart_open D w htwo hw i)

set_option maxHeartbeats 1000000 in
/-- The original overlap section map is literally the generic one along the
original `overlapMap`. -/
theorem overlapLaurentSection_eq (i : ULift.{u} ℤ) : overlapLaurentSection D w htwo hw i =
    @genOverlapSectionAlong (Integers D w) inferInstance inferInstance (maximalIdeal D w)
      (parameter D w htwo hw) (rootChain D w htwo hw).toLocallyRingedSpace
      (overlapMap D w htwo hw i) (overlapMap_isOpenImmersion D w htwo hw i) := rfl

set_option maxHeartbeats 1000000 in
/-- The original node section map is literally the generic one along the original chart. -/
theorem nodeSection_eq (i : ULift.{u} ℤ) :
    nodeSection D w htwo hw i =
      @genNodeSection (Integers D w) inferInstance inferInstance (maximalIdeal D w)
        (parameter D w htwo hw) (rootChain D w htwo hw).toLocallyRingedSpace
        (rootChart D w htwo hw i) (rootChart_open D w htwo hw i) := rfl

/-- The original forward Laurent branch is literally the generic one. -/
theorem forward_eq :
    ActualQuadraticThetaDivisor.forward D w htwo hw =
      GateANodePolynomialForward.forward (Integers D w) (parameter D w htwo hw) := rfl

set_option maxHeartbeats 1000000 in
/-- The checked original forward section equation, expressed entirely using
the original nodeSection, overlapLaurentSection and actual overlapOpen. -/
theorem nodeSection_forward (i : ULift.{u} ℤ)
    (p : MvPolynomial (Fin 2) (Integers D w)) :
    overlapLaurentSection D w htwo hw i (forward D w htwo hw p) =
      ((sourceSpace D w htwo hw).presheaf.map
        (homOfLE (overlap_le_chart D w htwo hw i)).op).hom
        (nodeSection D w htwo hw i p) :=
  (congrFun (congrArg DFunLike.coe (overlapLaurentSection_eq D w htwo hw i))
      (forward D w htwo hw p)).trans
    ((congrArg (@genOverlapSectionAlong (Integers D w) inferInstance inferInstance
        (maximalIdeal D w) (parameter D w htwo hw) (rootChain D w htwo hw).toLocallyRingedSpace
        (overlapMap D w htwo hw i) (overlapMap_isOpenImmersion D w htwo hw i))
        (congrFun (congrArg DFunLike.coe (forward_eq D w htwo hw)) p)).trans
      ((@gen_forward_along (Integers D w) inferInstance inferInstance (maximalIdeal D w)
        (parameter D w htwo hw) (rootChain D w htwo hw).toLocallyRingedSpace
        (rootChart D w htwo hw i) (rootChart_open D w htwo hw i)
        (overlapMap D w htwo hw i) (overlapMap_isOpenImmersion D w htwo hw i) rfl
        (overlap_le_chart D w htwo hw i) p).trans
        (congrArg (fun z => ((sourceSpace D w htwo hw).presheaf.map
          (homOfLE (overlap_le_chart D w htwo hw i)).op).hom z)
          (congrFun (congrArg DFunLike.coe (nodeSection_eq D w htwo hw i)) p).symm)))

end Iut.SourceFaithful.GateAOriginalOverlapRestriction
#print axioms Iut.SourceFaithful.GateAOriginalOverlapRestriction.gen_forward
#print axioms Iut.SourceFaithful.GateAOriginalOverlapRestriction.gen_forward_along
#print axioms Iut.SourceFaithful.GateAOriginalOverlapRestriction.nodeSection_forward
