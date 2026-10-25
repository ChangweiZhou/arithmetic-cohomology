import GateALevelRootCover
import GateARootChainToChain

/-!
Power maps of the original inversion-glued BASE chains, before theta-root covers.
The only inputs are coefficient-ring maps and the node relation φ(qR)=qS^k.
No source action, cocycle, trivialization or evaluation is supplied as an input.
These maps preserve the original inversion gluing; they do not identify a
finite quotient or silently divide its lattice period.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateASourceEtaBaseChain
open GateALevelNodeMap GateALevelRootCover GateACuspRootFormalChart
  GateARootChainActual GateARootChainToChain
variable {R S : Type u} [CommRing R] [CommRing S]
  [IsNoetherianRing R] [IsNoetherianRing S]
  (I : Ideal R) (J : Ideal S) (φ : R →+* S) (hφ : I.map φ ≤ J)
  (qR : R) (qS : S) (k : ℕ) (hq : φ qR = qS ^ k)

/-- Actual completed-node power morphism, contravariant to nodeLevelMap. -/
def nodeMap : locallyRingedSpaceObj (GateARootChainGlue.J S J qS) ⟶
    locallyRingedSpaceObj (GateARootChainGlue.J R I qR) :=
  locallyRingedSpaceMap _ _ (nodeLevelMap I J φ hφ qR qS k hq)
    (nodeLevelMap_le_comap I J φ hφ qR qS k hq)

def xMap : locallyRingedSpaceObj (GateARootChainGlue.Jx S J qS) ⟶
    locallyRingedSpaceObj (GateARootChainGlue.Jx R I qR) :=
  locallyRingedSpaceMap _ _ (axLevel I J φ hφ qR qS k)
    (axLevel_le_comap I J φ hφ qR qS k hq)

def yMap : locallyRingedSpaceObj (GateARootChainGlue.Jy S J qS) ⟶
    locallyRingedSpaceObj (GateARootChainGlue.Jy R I qR) :=
  locallyRingedSpaceMap _ _ (ayLevel I J φ hφ qR qS k)
    (ayLevel_le_comap I J φ hφ qR qS k hq)

theorem x_square :
    annulusOverlapChart S J qS ≫ nodeMap I J φ hφ qR qS k hq =
      xMap I J φ hφ qR qS k hq ≫ annulusOverlapChart R I qR := by
  unfold annulusOverlapChart basicOpenChart nodeMap xMap
  rw [spf_comp_eq, spf_comp_eq]
  apply locallyRingedSpaceMap_congr
  exact (RingHom.ext (axLevel_jx I J φ hφ qR qS k hq)).symm

theorem y_square :
    annulusOverlapChartY S J qS ≫ nodeMap I J φ hφ qR qS k hq =
      yMap I J φ hφ qR qS k hq ≫ annulusOverlapChartY R I qR := by
  have e : (GateARootChainGlue.jy S J qS).comp
      (nodeLevelMap I J φ hφ qR qS k hq) =
      (ayLevel I J φ hφ qR qS k).comp (GateARootChainGlue.jy R I qR) := by
    apply RingHom.ext
    intro a
    exact (ayLevel_jy I J φ hφ qR qS k hq a).symm
  unfold annulusOverlapChartY basicOpenChart nodeMap yMap
  rw [spf_comp_eq, spf_comp_eq]
  exact locallyRingedSpaceMap_congr _ _ _ _ _ _ e

/-- The original inversion transition commutes with the level map. -/
theorem transition_square :
    xMap I J φ hφ qR qS k hq ≫
        (annulusChartTransitionInvSpf R I qR I.fg_of_isNoetherianRing).hom =
      (annulusChartTransitionInvSpf S J qS J.fg_of_isNoetherianRing).hom ≫
        yMap I J φ hφ qR qS k hq := by
  rw [chainTransitionSpf_eq, chainTransitionSpf_eq]
  unfold xMap yMap
  rw [spf_comp_eq, spf_comp_eq]
  apply locallyRingedSpaceMap_congr
  exact RingHom.ext (axLevel_chainτ I J φ hφ qR qS k)

variable (hR : qR ∈ I) (hS : qS ∈ J)

abbrev chartMap (i : ULift.{u} ℤ) :=
  nodeMap I J φ hφ qR qS k hq ≫ ιT R I qR hR I.fg_of_isNoetherianRing i

/-- Actual adjacent-node compatibility into the ORIGINAL target chain. -/
theorem chart_forward (i : ℤ) :
    annulusOverlapChart S J qS ≫ chartMap I J φ hφ qR qS k hq hR ⟨i⟩ =
      (annulusChartTransitionInvSpf S J qS J.fg_of_isNoetherianRing).hom ≫
        annulusOverlapChartY S J qS ≫ chartMap I J φ hφ qR qS k hq hR ⟨i+1⟩ := by
  unfold chartMap
  calc
    _ = xMap I J φ hφ qR qS k hq ≫ annulusOverlapChart R I qR ≫
        ιT R I qR hR I.fg_of_isNoetherianRing ⟨i⟩ := by
      rw [← Category.assoc, x_square, Category.assoc]
    _ = xMap I J φ hφ qR qS k hq ≫
        (annulusChartTransitionInvSpf R I qR I.fg_of_isNoetherianRing).hom ≫
        annulusOverlapChartY R I qR ≫
        ιT R I qR hR I.fg_of_isNoetherianRing ⟨i+1⟩ := by
      rw [tateInv_chart_glue R I qR hR I.fg_of_isNoetherianRing i]
    _ = (annulusChartTransitionInvSpf S J qS J.fg_of_isNoetherianRing).hom ≫
        yMap I J φ hφ qR qS k hq ≫ annulusOverlapChartY R I qR ≫
        ιT R I qR hR I.fg_of_isNoetherianRing ⟨i+1⟩ := by
      rw [← Category.assoc, ← Category.assoc, transition_square]
      simp only [Category.assoc]
    _ = _ := by
      rw [← Category.assoc (yMap I J φ hφ qR qS k hq)
        (annulusOverlapChartY R I qR)
        (ιT R I qR hR I.fg_of_isNoetherianRing ⟨i+1⟩), ← y_square]
      simp only [Category.assoc]

/-- Glue criterion for the original inversion chain: adjacent squares suffice. -/
theorem glue_compat {X : LocallyRingedSpace.{u}}
    (f : ∀ i : ULift.{u} ℤ, locallyRingedSpaceObj (annulusIdealOfDefinition S J qS) ⟶ X)
    (hf : ∀ i : ℤ, annulusOverlapChart S J qS ≫ f ⟨i⟩ =
      (annulusChartTransitionInvSpf S J qS J.fg_of_isNoetherianRing).hom ≫
        annulusOverlapChartY S J qS ≫ f ⟨i+1⟩)
    (i j : ULift.{u} ℤ) :
    (tateChainInvFormalGlueData S J qS hS J.fg_of_isNoetherianRing).toLocallyRingedSpaceGlueData.toGlueData.f i j ≫ f i =
      (tateChainInvFormalGlueData S J qS hS J.fg_of_isNoetherianRing).toLocallyRingedSpaceGlueData.toGlueData.t i j ≫
        (tateChainInvFormalGlueData S J qS hS J.fg_of_isNoetherianRing).toLocallyRingedSpaceGlueData.toGlueData.f j i ≫ f j := by
  refine CategoryTheory.GlueData.ofGlueData'_f_comp
    (tateChainInvGlueData' S J qS hS J.fg_of_isNoetherianRing) f ?_ i j
  intro i j _
  simp only [tateChainInvGlueData']
  rcases i with ⟨i⟩
  rcases j with ⟨j⟩
  by_cases h1 : j - i = 1
  · obtain rfl : j = i + 1 := by omega
    rw [tateF_forward S J qS h1, tateTInv_forward S J qS J.fg_of_isNoetherianRing h1,
      tateF_backward S J qS (show (⟨i⟩ : ULift.{u} ℤ).down -
        (⟨i+1⟩ : ULift.{u} ℤ).down = -1 by simp)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg
      (fun a => (eqToHom (tateV_forward S J qS (i := ⟨i⟩) (j := ⟨i+1⟩) h1)) ≫ a) (hf i)
  · by_cases h2 : j - i = -1
    · obtain rfl : i = j + 1 := by omega
      rw [tateF_backward S J qS h2, tateTInv_backward S J qS J.fg_of_isNoetherianRing h2,
        tateF_forward S J qS (show (⟨j+1⟩ : ULift.{u} ℤ).down -
          (⟨j⟩ : ULift.{u} ℤ).down = 1 by simp)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [hf j, Iso.inv_hom_id_assoc]
    · haveI : IsEmpty (tateV S J qS ⟨i⟩ ⟨j⟩) := (tateV_far S J qS h1 h2) ▸ inferInstance
      exact (LocallyRingedSpace.isInitialOfIsEmpty (X := tateV S J qS ⟨i⟩ ⟨j⟩)).hom_ext _ _

/-- Constructed base-chain morphism from checked node maps and original inversion gluing. -/
def levelMap : (tateChainInv S J qS hS J.fg_of_isNoetherianRing).toLocallyRingedSpace ⟶
    (tateChainInv R I qR hR I.fg_of_isNoetherianRing).toLocallyRingedSpace :=
  (tateChainInvFormalGlueData S J qS hS J.fg_of_isNoetherianRing).glueMorphisms
    (chartMap I J φ hφ qR qS k hq hR)
    (glue_compat J qS hS _ (chart_forward I J φ hφ qR qS k hq hR))

end Iut.SourceFaithful.GateASourceEtaBaseChain

#print axioms Iut.SourceFaithful.GateASourceEtaBaseChain.levelMap

#print axioms Iut.SourceFaithful.GateASourceEtaBaseChain.x_square

#print axioms Iut.SourceFaithful.GateASourceEtaBaseChain.y_square

#print axioms Iut.SourceFaithful.GateASourceEtaBaseChain.transition_square

#print axioms Iut.SourceFaithful.GateASourceEtaBaseChain.chart_forward

#print axioms Iut.SourceFaithful.GateASourceEtaBaseChain.glue_compat
