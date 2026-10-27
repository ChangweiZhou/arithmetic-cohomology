import GateARootDeck
import GateASourceEtaBaseChain
/-! Source draft. Genuine geometric deck map on the SAME inversion-glued
base chain, built from existing node/overlap ring maps. Parameter d is not an
H-to-deck map; extracting the original marked deck parameter remains separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateACanonicalActionDeckChain
open GateANodeDeck GateARootDeck GateARootChainGlue GateARootChainToChain
  GateARootChainCuspCoeff GateANodeCuspTheta GateARootChainActual GateACuspRootFormalChart
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) (q : R) (hq : q ∈ I) (d : DeckRoot R)

def nodeSpf := locallyRingedSpaceMap (J R I q) (J R I q)
  (nodeDeckMap I q d) (nodeDeckMap_le_comap I q d)
def xSpf := locallyRingedSpaceMap (Jx R I q) (Jx R I q)
  (axDeck I q d) (axDeck_le_comap I q d)
def ySpf := locallyRingedSpaceMap (Jy R I q) (Jy R I q)
  (ayDeck I q d) (ayDeck_le_comap I q d)

theorem x_square : annulusOverlapChart R I q ≫ nodeSpf I q d =
    xSpf I q d ≫ annulusOverlapChart R I q := by
  unfold annulusOverlapChart basicOpenChart nodeSpf xSpf
  rw [spf_comp_eq, spf_comp_eq]
  apply locallyRingedSpaceMap_congr
  exact (RingHom.ext (axDeck_jx I q d)).symm

theorem y_square : annulusOverlapChartY R I q ≫ nodeSpf I q d =
    ySpf I q d ≫ annulusOverlapChartY R I q := by
  have e : (jy R I q).comp (nodeDeckMap I q d) =
      (ayDeck I q d).comp (jy R I q) :=
    RingHom.ext fun a ↦ (ayDeck_jy I q d a).symm
  unfold annulusOverlapChartY basicOpenChart nodeSpf ySpf
  rw [spf_comp_eq, spf_comp_eq]
  exact locallyRingedSpaceMap_congr _ _ _ _ _ _ e

theorem inversion_square :
    xSpf I q d ≫ (annulusChartTransitionInvSpf R I q I.fg_of_isNoetherianRing).hom =
      (annulusChartTransitionInvSpf R I q I.fg_of_isNoetherianRing).hom ≫ ySpf I q d := by
  rw [chainTransitionSpf_eq]
  have e : (axDeck I q d).comp (chainτ R I q I.fg_of_isNoetherianRing) =
      (chainτ R I q I.fg_of_isNoetherianRing).comp (ayDeck I q d) :=
    RingHom.ext (axDeck_chainτ I q d)
  unfold xSpf ySpf
  rw [spf_comp_eq, spf_comp_eq]
  exact locallyRingedSpaceMap_congr _ _ _ _ _ _ e

def chartMap (i : ULift.{u} ℤ) :=
  nodeSpf I q d ≫ ιT R I q hq I.fg_of_isNoetherianRing i

private theorem chart_forward (i : ℤ) :
    annulusOverlapChart R I q ≫ chartMap I q hq d ⟨i⟩ =
      (annulusChartTransitionInvSpf R I q I.fg_of_isNoetherianRing).hom ≫
        annulusOverlapChartY R I q ≫ chartMap I q hq d ⟨i+1⟩ := by
  unfold chartMap
  calc
    _ = xSpf I q d ≫ annulusOverlapChart R I q ≫
        ιT R I q hq I.fg_of_isNoetherianRing ⟨i⟩ := by
      rw [← Category.assoc, x_square, Category.assoc]
    _ = xSpf I q d ≫
        (annulusChartTransitionInvSpf R I q I.fg_of_isNoetherianRing).hom ≫
        annulusOverlapChartY R I q ≫ ιT R I q hq I.fg_of_isNoetherianRing ⟨i+1⟩ := by
      rw [tateInv_chart_glue R I q hq I.fg_of_isNoetherianRing i]
    _ = (annulusChartTransitionInvSpf R I q I.fg_of_isNoetherianRing).hom ≫
        ySpf I q d ≫ annulusOverlapChartY R I q ≫
        ιT R I q hq I.fg_of_isNoetherianRing ⟨i+1⟩ := by
      rw [← Category.assoc, ← Category.assoc, inversion_square]
      simp only [Category.assoc]
    _ = _ := by
      rw [← Category.assoc (ySpf I q d) (annulusOverlapChartY R I q)
        (ιT R I q hq I.fg_of_isNoetherianRing ⟨i+1⟩), ← y_square]
      simp only [Category.assoc]

/-- Global base deck map, using the original glue datum; no deck action is
supplied as a hypothesis and no geometric parameter is discarded. -/
def deckChainMap :
    (tateChainInv R I q hq I.fg_of_isNoetherianRing).toLocallyRingedSpace ⟶
      (tateChainInv R I q hq I.fg_of_isNoetherianRing).toLocallyRingedSpace :=
  (tateChainInvFormalGlueData R I q hq I.fg_of_isNoetherianRing).glueMorphisms
    (chartMap I q hq d) (GateASourceEtaBaseChain.glue_compat I q hq _ (chart_forward I q hq d))

theorem deckChainMap_node (i : ULift.{u} ℤ) :
    ιT R I q hq I.fg_of_isNoetherianRing i ≫ deckChainMap I q hq d =
      nodeSpf I q d ≫ ιT R I q hq I.fg_of_isNoetherianRing i :=
  (tateChainInvFormalGlueData R I q hq I.fg_of_isNoetherianRing).ι_glueMorphisms _ _ i
end Iut.SourceFaithful.GateACanonicalActionDeckChain
#print axioms Iut.SourceFaithful.GateACanonicalActionDeckChain.x_square
#print axioms Iut.SourceFaithful.GateACanonicalActionDeckChain.y_square
#print axioms Iut.SourceFaithful.GateACanonicalActionDeckChain.inversion_square
#print axioms Iut.SourceFaithful.GateACanonicalActionDeckChain.deckChainMap
#print axioms Iut.SourceFaithful.GateACanonicalActionDeckChain.deckChainMap_node
