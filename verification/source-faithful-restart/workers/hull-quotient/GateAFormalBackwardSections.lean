import GateANodePolynomialBackward
import GateAFormalChartSections
import GateACompletionTransport
import FormalSchemes.TateChainStructMapInv

/-! Pullback from the original neighboring node through the genuine inversion
transition, on the literal completed x-chart. This retains all original
completion ideals and computes the same backwardMap used by the polynomial edge. -/
noncomputable section
set_option maxErrors 1
open CategoryTheory Opposite AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateAFormalBackwardSections
variable (R : Type u) [CommRing R] (I : Ideal R) (q : R) (hI : I.FG)

/-- The literal contravariant ring map of the original backward chart composite. -/
def backwardCompletionMap : annulusAlgebra R I q →+*
    awayCompletion (annulusIdealOfDefinition R I q) (overlapX R I q) :=
  (AdicCompletion.congrIdeal (annulusChart_locIdeal_eq R I q)).symm.toRingHom.comp
    ((annulusOverlapInversion R I q hI).symm.toRingHom.comp
      ((AdicCompletion.congrIdeal (annulusChartY_locIdeal_eq R I q)).toRingHom.comp
        (awayCompletionHom (annulusIdealOfDefinition R I q) (overlapY R I q))))

theorem backwardCompletionMap_cont :
    annulusIdealOfDefinition R I q ≤
      (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q)).comap
        (backwardCompletionMap R I q hI) := by
  exact le_comap_comp _ _
    (le_comap_comp _ _
      (le_comap_comp _ _
        (le_comap_awayCompletionHom (annulusIdealOfDefinition R I q) (overlapY R I q))
        (FormalSpectrum.le_comap_congrIdeal (annulusChartY_locIdeal_eq R I q)))
      (annulusOverlapInversion_symm_isAdicHom R I q hI).le_comap)
    (FormalSpectrum.le_comap_congrIdeal_symm (annulusChart_locIdeal_eq R I q))

/-- The actual geometric backward composite is Spf of its literal ring map. -/
theorem backwardMorphism_eq :
    (annulusChartTransitionInvSpf R I q hI).hom ≫ annulusOverlapChartY R I q =
      locallyRingedSpaceMap (annulusIdealOfDefinition R I q)
        (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q))
        (backwardCompletionMap R I q hI) (backwardCompletionMap_cont R I q hI) := by
  have hB := le_comap_comp _ _
    (le_comap_awayCompletionHom (annulusIdealOfDefinition R I q) (overlapY R I q))
    (FormalSpectrum.le_comap_congrIdeal (annulusChartY_locIdeal_eq R I q))
  have hC := le_comap_comp _ _ hB
    (annulusOverlapInversion_symm_isAdicHom R I q hI).le_comap
  have hD := le_comap_comp _ _ hC
    (FormalSpectrum.le_comap_congrIdeal_symm (annulusChart_locIdeal_eq R I q))
  rw [annulusChartTransitionInvSpf, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    annulusChartDomainSpfX, annulusChartDomainSpfY,
    FormalSpectrum.spfCongrIdeal_hom_eq, FormalSpectrum.spfCongrIdeal_inv_eq,
    annulusOverlapInversionSpf_hom_eq, annulusOverlapChartY, FormalSpectrum.basicOpenChart,
    Category.assoc, Category.assoc,
    ← locallyRingedSpaceMap_comp (hIK := hB),
    ← locallyRingedSpaceMap_comp (hIK := hC),
    ← locallyRingedSpaceMap_comp (hIK := hD)]
  rfl

/-- The original chart equivalence is exactly the same ideal-transport composite. -/
theorem chartEquiv_raw_eq :
    annulusOverlapChartRingEquiv R I q hI =
      (AdicCompletion.congrIdeal (annulusChart_locIdeal_eq R I q)).trans
        (overlapEquiv R I q hI) := rfl

/-- Unfolding of the literal backward completion composite at one element.
Only generic rewriting lemmas are used, so the kernel never has to unfold the
concrete completed rings or their ring equivalences. -/
theorem backwardCompletionMap_apply (a : annulusAlgebra R I q) :
    backwardCompletionMap R I q hI a =
      (AdicCompletion.congrIdeal (annulusChart_locIdeal_eq R I q)).symm
        ((annulusOverlapInversion R I q hI).symm
          (AdicCompletion.congrIdeal (annulusChartY_locIdeal_eq R I q)
            (awayCompletionHom (annulusIdealOfDefinition R I q) (overlapY R I q) a))) := by
  rw [backwardCompletionMap, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
  rw [RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, RingHom.coe_coe, RingHom.coe_coe]

/-- Unfolding of the original polynomial-edge backward map at one element. -/
theorem backwardMap_apply (a : annulusAlgebra R I q) :
    GateANodePolynomialBackward.backwardMap R I q hI a =
      overlapEquiv R I q hI ((annulusOverlapInversion R I q hI).symm
        (algebraMap (annulusAlgebra R I q) (annulusOverlapY R I q) a)) := by
  rw [GateANodePolynomialBackward.backwardMap, RingHom.comp_apply, RingHom.comp_apply]
  rw [RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, RingHom.coe_coe]

/-- The exact original backward-coordinate proposition: the original chart
equivalence carries the literal backward completion composite to the backward
Laurent map of the polynomial edge. -/
theorem backwardCompletion_coordinates (a : annulusAlgebra R I q) :
    annulusOverlapChartRingEquiv R I q hI (backwardCompletionMap R I q hI a) =
      GateANodePolynomialBackward.backwardMap R I q hI a := by
  rw [backwardCompletionMap_apply, backwardMap_apply, chartEquiv_raw_eq,
    RingEquiv.trans_apply, RingEquiv.apply_symm_apply,
    GateACompletionTransport.awayCompletionHom_congr]

section Sections
variable [IsNoetherianRing R]
local instance : IsAdicRing (annulusIdealOfDefinition R I q) :=
  annulus_isAdicRing _ _ _ (IsNoetherian.noetherian I)
local instance : IsAdicRing (awayCompletionIdeal (annulusIdealOfDefinition R I q)
    (overlapX R I q)) :=
  isAdicRing_awayCompletionIdeal _ _
    (annulusIdealOfDefinition_fg _ _ _ (IsNoetherian.noetherian I))

/-- Generic: a morphism of formal spectra whose global-sections map is `φ`
pulls back the global section of `a` to the global section of `φ a`. -/
theorem sections_pullback {A S : Type u} [CommRing A] [CommRing S] (J : Ideal A) (K : Ideal S)
    [TopologicalSpace A] [IsAdicRing J] [TopologicalSpace S] [IsAdicRing K]
    (f : locallyRingedSpaceObj K ⟶ locallyRingedSpaceObj J) (φ : A →+* S)
    (hf : globalSectionsMap J K f = φ) (a : A) :
    (f.c.app (op (⊤ : TopologicalSpace.Opens (FormalSpectrum J)))).hom
        ((globalSectionsEquiv J).symm a) = (globalSectionsEquiv K).symm (φ a) := by
  rw [← hf, globalSectionsMap_apply, RingEquiv.symm_apply_apply]

/-- Taking global sections recovers the original backward completion ring map. -/
theorem globalSectionsMap_backward :
    globalSectionsMap (annulusIdealOfDefinition R I q)
      (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q))
      ((annulusChartTransitionInvSpf R I q hI).hom ≫ annulusOverlapChartY R I q) =
        backwardCompletionMap R I q hI := by
  rw [backwardMorphism_eq, globalSectionsMap_locallyRingedSpaceMap]

/-- The actual neighboring-node section pullback, expressed on the original
completed x-chart through its original Laurent equivalence. -/
theorem global_pullback (a : annulusAlgebra R I q) :
    (((annulusChartTransitionInvSpf R I q hI).hom ≫ annulusOverlapChartY R I q).c.app
      (op ⊤)).hom ((globalSectionsEquiv (annulusIdealOfDefinition R I q)).symm a) =
    (globalSectionsEquiv (awayCompletionIdeal (annulusIdealOfDefinition R I q)
      (overlapX R I q))).symm
      ((annulusOverlapChartRingEquiv R I q hI).symm
        (GateANodePolynomialBackward.backwardMap R I q hI a)) := by
  have h := sections_pullback (annulusIdealOfDefinition R I q)
    (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q))
    ((annulusChartTransitionInvSpf R I q hI).hom ≫ annulusOverlapChartY R I q)
    (backwardCompletionMap R I q hI) (globalSectionsMap_backward R I q hI) a
  have hc := (annulusOverlapChartRingEquiv R I q hI).eq_symm_apply.mpr
    (backwardCompletion_coordinates R I q hI a)
  exact h.trans (congrArg (globalSectionsEquiv
    (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q))).symm hc)

end Sections
end Iut.SourceFaithful.GateAFormalBackwardSections
#print axioms Iut.SourceFaithful.GateAFormalBackwardSections.backwardMorphism_eq
#print axioms Iut.SourceFaithful.GateAFormalBackwardSections.backwardCompletion_coordinates
#print axioms Iut.SourceFaithful.GateAFormalBackwardSections.global_pullback
