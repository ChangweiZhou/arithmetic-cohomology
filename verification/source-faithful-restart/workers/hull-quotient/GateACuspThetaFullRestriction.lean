import GateAOriginalDivisorCompatibility
import GateANodeCuspTheta
/-!
# Gate A3: section restriction of ARBITRARY completed node elements (generic)

`GateAOriginalOverlapRestriction`/`GateAOriginalDivisorCompatibility` proved the forward and
backward section restriction equations for POLYNOMIAL node sections. This module proves the
same two equations for ARBITRARY elements of the completed node ring `annulusAlgebra R I q`
(`gen_forward_full`, `gen_backward_full`), along any open immersion equal to the forward chart
composite, respectively to the ORIGINAL inversion-chart composite into the neighbouring node.
It reuses the checked all-element global pullback equations
`GateAFormalSectionCoordinates.global_pullback`, `GateAFormalBackwardSections.global_pullback`
and `GateAFormalDivisorChartMaps.chartEquiv_structural`; nothing is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateACuspThetaFullRestriction
open GateAOriginalOverlapRestriction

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

/-- Node sections of ARBITRARY completed node-ring elements (same composite as `nodeSection`). -/
def genNodeSectionFull : annulusAlgebra R I q →+*
    Y.presheaf.obj (op ((PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom).obj ⊤)) :=
  (PresheafedSpace.IsOpenImmersion.invApp f.toHom ⊤).hom.comp
    (globalSectionsEquiv (annulusIdealOfDefinition R I q)).symm.toRingHom

theorem genNodeSection_eq_full (p : MvPolynomial (Fin 2) R) :
    genNodeSection R I q f p =
      genNodeSectionFull R I q f (GateANodePolynomialForward.nodePolynomialMap R I q p) := rfl

/-- Overlap sections of ARBITRARY restricted Laurent series along `m`
(same composite as `overlapLaurentSection`). -/
def genOverlapSeriesAlong (m : locallyRingedSpaceObj
      (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q)) ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion m] : RestrictedLaurentSeries R I →+*
    Y.presheaf.obj (op ((PresheafedSpace.IsOpenImmersion.opensFunctor m.toHom).obj ⊤)) :=
  (PresheafedSpace.IsOpenImmersion.invApp m.toHom ⊤).hom.comp
    ((globalSectionsEquiv (awayCompletionIdeal (annulusIdealOfDefinition R I q)
      (overlapX R I q))).symm.toRingHom.comp
      (annulusOverlapChartRingEquiv R I q (IsNoetherian.noetherian I)).symm.toRingHom)

theorem genOverlapSectionAlong_eq_series (m : locallyRingedSpaceObj
      (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q)) ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion m] (x : LaurentPolynomial R) :
    genOverlapSectionAlong R I q m x =
      genOverlapSeriesAlong R I q m
        (algebraMap (LaurentPolynomial R) (RestrictedLaurentSeries R I) x) := rfl

theorem genOverlapSeriesAlong_apply (m : locallyRingedSpaceObj
      (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q)) ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion m] (s : RestrictedLaurentSeries R I) :
    genOverlapSeriesAlong R I q m s =
      (PresheafedSpace.IsOpenImmersion.invApp m.toHom ⊤).hom
        ((globalSectionsEquiv (awayCompletionIdeal (annulusIdealOfDefinition R I q)
          (overlapX R I q))).symm
          ((annulusOverlapChartRingEquiv R I q (IsNoetherian.noetherian I)).symm s)) := rfl

theorem genNodeSectionFull_apply (a : annulusAlgebra R I q) :
    genNodeSectionFull R I q f a = (PresheafedSpace.IsOpenImmersion.invApp f.toHom ⊤).hom
      ((globalSectionsEquiv (annulusIdealOfDefinition R I q)).symm a) := rfl

/-- Forward global pullback for an arbitrary completed node element. -/
theorem forward_global_full (a : annulusAlgebra R I q) :
    ((annulusOverlapChart R I q).c.app (op ⊤)).hom
      ((globalSectionsEquiv (annulusIdealOfDefinition R I q)).symm a) =
    (globalSectionsEquiv (awayCompletionIdeal (annulusIdealOfDefinition R I q)
      (overlapX R I q))).symm
      ((annulusOverlapChartRingEquiv R I q (IsNoetherian.noetherian I)).symm
        (overlapQuotHom R I q (IsNoetherian.noetherian I) a)) := by
  have hc := (annulusOverlapChartRingEquiv R I q (IsNoetherian.noetherian I)).eq_symm_apply.mpr
    (GateAFormalDivisorChartMaps.chartEquiv_structural R I q (IsNoetherian.noetherian I) a)
  exact (GateAFormalSectionCoordinates.global_pullback R I q a).trans
    (congrArg (globalSectionsEquiv (awayCompletionIdeal (annulusIdealOfDefinition R I q)
      (overlapX R I q))).symm hc)

/-- **Forward restriction of arbitrary completed node sections** along any open immersion
equal to the chart composite. -/
theorem gen_forward_full (m : locallyRingedSpaceObj
      (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q)) ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion m] (hm : m = annulusOverlapChart R I q ≫ f)
    (h : (PresheafedSpace.IsOpenImmersion.opensFunctor m.toHom).obj ⊤ ≤
      (PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom).obj ⊤)
    (a : annulusAlgebra R I q) :
    genOverlapSeriesAlong R I q m (overlapQuotHom R I q (IsNoetherian.noetherian I) a) =
      (Y.presheaf.map (homOfLE h).op).hom (genNodeSectionFull R I q f a) := by
  subst hm
  have hc := GateADirectOverlapRestriction.restrict_invApp_comp_top
    (annulusOverlapChart R I q).toHom f.toHom
    ((globalSectionsEquiv (annulusIdealOfDefinition R I q)).symm a)
  have hl := congrArg (fun z =>
    (PresheafedSpace.IsOpenImmersion.invApp
      ((annulusOverlapChart R I q).toHom ≫ f.toHom) ⊤).hom z) (forward_global_full R I q a)
  have hF := hl.symm.trans hc
  exact (genOverlapSeriesAlong_apply R I q _ _).trans
    ((GateAEqualOpenSectionMaps.invApp_eq_of_eq
      ((annulusOverlapChart R I q).toHom ≫ f.toHom) (annulusOverlapChart R I q ≫ f).toHom
        rfl ⊤ _).symm.trans
      ((congrArg (fun z => (Y.presheaf.map (eqToHom (congrArg op
        (GateAEqualOpenSectionMaps.image_eq_of_eq
          ((annulusOverlapChart R I q).toHom ≫ f.toHom) (annulusOverlapChart R I q ≫ f).toHom
            rfl ⊤)))).hom z) hF).trans
        ((presheaf_map_map _ _ _ _ _).trans
          (congrArg (fun z => (Y.presheaf.map (homOfLE h).op).hom z)
            (genNodeSectionFull_apply R I q f a).symm))))

/-- **Backward restriction of arbitrary completed node sections** (neighbouring node, through
the ORIGINAL inversion chart) along any open immersion equal to the inversion composite. -/
theorem gen_backward_full (m : locallyRingedSpaceObj
      (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q)) ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion m]
    (hm : m = (annulusChartTransitionInvSpf R I q (IsNoetherian.noetherian I)).hom ≫
      annulusOverlapChartY R I q ≫ f)
    (h : (PresheafedSpace.IsOpenImmersion.opensFunctor m.toHom).obj ⊤ ≤
      (PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom).obj ⊤)
    (a : annulusAlgebra R I q) :
    genOverlapSeriesAlong R I q m
        (GateANodePolynomialBackward.backwardMap R I q (IsNoetherian.noetherian I) a) =
      (Y.presheaf.map (homOfLE h).op).hom (genNodeSectionFull R I q f a) := by
  subst hm
  have hb := GateAFormalBackwardSectionConsumer.restrict_of_pullback
    ((annulusChartTransitionInvSpf R I q (IsNoetherian.noetherian I)).hom ≫
      annulusOverlapChartY R I q) f _ _
    (GateAFormalBackwardSections.global_pullback R I q (IsNoetherian.noetherian I) a)
  exact (genOverlapSeriesAlong_apply R I q _ _).trans
    ((GateAEqualOpenSectionMaps.invApp_eq_of_eq _ _
      (GateAOriginalDivisorCompatibility.backward_comp_toHom R I q f) ⊤ _).symm.trans
      ((congrArg (fun z => (Y.presheaf.map (eqToHom (congrArg op
        (GateAEqualOpenSectionMaps.image_eq_of_eq _ _
          (GateAOriginalDivisorCompatibility.backward_comp_toHom R I q f) ⊤)))).hom z) hb).trans
        ((presheaf_map_map _ _ _ _ _).trans
          (congrArg (fun z => (Y.presheaf.map (homOfLE h).op).hom z)
            (genNodeSectionFull_apply R I q f a).symm))))

omit [IsNoetherianRing R] in
/-- `-T^M` enters the completed overlap ring as `-(X 1)^M`. -/
theorem algebraMap_neg_T (M : ℕ) :
    algebraMap (LaurentPolynomial R) (RestrictedLaurentSeries R I)
        (-LaurentPolynomial.T (M : ℤ)) = -(RestrictedLaurentSeries.X R I 1) ^ M := by
  have hT : (LaurentPolynomial.T (M : ℤ) : LaurentPolynomial R) =
      LaurentPolynomial.T 1 ^ M := by
    rw [LaurentPolynomial.T_pow, mul_one]
  rw [map_neg, hT, map_pow]
  rfl

/-- **Generic sheaf-level cusp theta compatibility.** For node charts `fi`, `fj` whose
overlap open immersion `m` is both the forward chart composite into `fi` and the ORIGINAL
inversion composite into `fj`, the node sections of the SAME cusp theta element satisfy
`res θ_i = (-T^M) · res θ_j`. -/
theorem gen_cusp_compat (fi fj : locallyRingedSpaceObj (annulusIdealOfDefinition R I q) ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion fi] [LocallyRingedSpace.IsOpenImmersion fj]
    (m : locallyRingedSpaceObj
      (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q)) ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion m] (hmi : m = annulusOverlapChart R I q ≫ fi)
    (hmj : m = (annulusChartTransitionInvSpf R I q (IsNoetherian.noetherian I)).hom ≫
      annulusOverlapChartY R I q ≫ fj)
    (hi : (PresheafedSpace.IsOpenImmersion.opensFunctor m.toHom).obj ⊤ ≤
      (PresheafedSpace.IsOpenImmersion.opensFunctor fi.toHom).obj ⊤)
    (hj : (PresheafedSpace.IsOpenImmersion.opensFunctor m.toHom).obj ⊤ ≤
      (PresheafedSpace.IsOpenImmersion.opensFunctor fj.toHom).obj ⊤)
    (hq : q ∈ I) {M : ℕ} (hM : 0 < M) :
    (Y.presheaf.map (homOfLE hi).op).hom
        (genNodeSectionFull R I q fi (GateANodeCuspTheta.nodeCuspTheta R I q hq hM)) =
      genOverlapSectionAlong R I q m (-LaurentPolynomial.T (M : ℤ)) *
        (Y.presheaf.map (homOfLE hj).op).hom
          (genNodeSectionFull R I q fj (GateANodeCuspTheta.nodeCuspTheta R I q hq hM)) := by
  have hF := gen_forward_full R I q fi m hmi hi (GateANodeCuspTheta.nodeCuspTheta R I q hq hM)
  have hB := gen_backward_full R I q fj m hmj hj (GateANodeCuspTheta.nodeCuspTheta R I q hq hM)
  have hT := GateANodeCuspTheta.nodeCuspTheta_transition R I q (IsNoetherian.noetherian I) hq hM
  have hN : genOverlapSectionAlong R I q m (-LaurentPolynomial.T (M : ℤ)) =
      genOverlapSeriesAlong R I q m (-(RestrictedLaurentSeries.X R I 1) ^ M) :=
    (genOverlapSectionAlong_eq_series R I q m _).trans
      (congrArg (genOverlapSeriesAlong R I q m) (algebraMap_neg_T R I M))
  refine hF.symm.trans ?_
  refine (congrArg (genOverlapSeriesAlong R I q m) hT).trans ?_
  refine (map_mul (genOverlapSeriesAlong R I q m) _ _).trans ?_
  exact congrArg₂ (· * ·) hN.symm hB
end Generic
end Iut.SourceFaithful.GateACuspThetaFullRestriction
#print axioms Iut.SourceFaithful.GateACuspThetaFullRestriction.gen_forward_full
#print axioms Iut.SourceFaithful.GateACuspThetaFullRestriction.gen_backward_full
#print axioms Iut.SourceFaithful.GateACuspThetaFullRestriction.gen_cusp_compat
