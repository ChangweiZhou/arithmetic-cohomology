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
/-- Cancellation of the exact coordinate composite, over plain functions.
No structured-ring instance comparison is needed when specializing this identity. -/
theorem function_coordinates {A B C D E L : Type u}
    (e : B → L) (x : B → C) (xi : C → B) (v : E → C)
    (y : D → E) (l : C → L) (f : A → D) (aY : A → E)
    (F : A → B) (G : A → L)
    (he : ∀ b, e b = l (x b))
    (hF : ∀ a, F a = xi (v (y (f a))))
    (hG : ∀ a, G a = l (v (aY a)))
    (hx : ∀ c, x (xi c) = c)
    (a : A) (hy : y (f a) = aY a) : e (F a) = G a := by
  rw [he, hF, hx, hy, hG]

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

set_option linter.defProp false in
/-- Exact y-completion structural identity with its literal inferred proposition. -/
@[irreducible] def yCompletion_function_eq :=
  funext (GateACompletionTransport.awayCompletionHom_congr
    (annulusIdealOfDefinition R I q) (overlapY R I q)
    (annulusChartY_locIdeal_eq R I q))

set_option linter.defProp false in
/-- The exact original backward-coordinate proposition, inferred from the
plain-function computation to avoid repeated nested completion-type synthesis. -/
@[irreducible] def backwardCompletion_coordinates (a : annulusAlgebra R I q) :=
  function_coordinates
    (annulusOverlapChartRingEquiv R I q hI)
    (AdicCompletion.congrIdeal (annulusChart_locIdeal_eq R I q))
    (AdicCompletion.congrIdeal (annulusChart_locIdeal_eq R I q)).symm
    (annulusOverlapInversion R I q hI).symm
    (AdicCompletion.congrIdeal (annulusChartY_locIdeal_eq R I q))
    (overlapEquiv R I q hI)
    (awayCompletionHom (annulusIdealOfDefinition R I q) (overlapY R I q))
    (algebraMap (annulusAlgebra R I q) (annulusOverlapY R I q))
    (backwardCompletionMap R I q hI)
    (GateANodePolynomialBackward.backwardMap R I q hI)
    (fun b => congrArg
      (fun e : awayCompletion (annulusIdealOfDefinition R I q) (overlapX R I q) ≃+*
          RestrictedLaurentSeries R I => e b)
      (chartEquiv_raw_eq R I q hI))
    (fun _ => rfl) (fun _ => rfl)
    (fun c => (AdicCompletion.congrIdeal
      (annulusChart_locIdeal_eq R I q)).apply_symm_apply c) a
    (congrFun (yCompletion_function_eq R I q) a)

#check @backwardCompletion_coordinates

section Sections
variable [IsNoetherianRing R]
local instance : IsAdicRing (annulusIdealOfDefinition R I q) :=
  annulus_isAdicRing _ _ _ (IsNoetherian.noetherian I)
local instance : IsAdicRing (awayCompletionIdeal (annulusIdealOfDefinition R I q)
    (overlapX R I q)) :=
  isAdicRing_awayCompletionIdeal _ _
    (annulusIdealOfDefinition_fg _ _ _ (IsNoetherian.noetherian I))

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
  have hs := (globalSectionsEquiv
    (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q))).eq_symm_apply.mpr
      (RingHom.congr_fun (globalSectionsMap_backward R I q hI) a)
  have hc := (annulusOverlapChartRingEquiv R I q hI).eq_symm_apply.mpr
    (backwardCompletion_coordinates R I q hI a)
  exact hs.trans (congrArg (globalSectionsEquiv
    (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q))).symm hc)

end Sections
end Iut.SourceFaithful.GateAFormalBackwardSections
#print axioms Iut.SourceFaithful.GateAFormalBackwardSections.backwardMorphism_eq
#print axioms Iut.SourceFaithful.GateAFormalBackwardSections.backwardCompletion_coordinates
#print axioms Iut.SourceFaithful.GateAFormalBackwardSections.global_pullback
