import GateACanonicalActionDeckChain
import GateADeckLaws
/-! Source draft. Group laws for the CONSTRUCTED base-chain geometric deck
maps, from accepted ring deck laws and original glue uniqueness. No original
H-to-deck homomorphism or root-cover identification is supplied or concluded. -/
noncomputable section
open CategoryTheory AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateACanonicalActionDeckChainLaws
open GateANodeDeck GateARootDeck GateADeckLaws GateACanonicalActionDeckChain
  GateACuspRootFormalChart GateARootChainToChain
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) (q : R) (hq : q ∈ I)
local instance nodeAdic : IsAdicRing (annulusIdealOfDefinition R I q) :=
  annulus_isAdicRing R I q I.fg_of_isNoetherianRing

theorem nodeSpf_mul (d₁ d₂ : DeckRoot R) :
    nodeSpf I q d₁ ≫ nodeSpf I q d₂ = nodeSpf I q (deckMul d₁ d₂) := by
  unfold nodeSpf
  rw [spf_comp_eq]
  apply locallyRingedSpaceMap_congr
  exact nodeDeckMap_comp I q d₁ d₂

theorem nodeSpf_one_of (d : DeckRoot R) (h : d.ζ=1) (h' : d.ζinv=1) :
    nodeSpf I q d = 𝟙 _ := by
  exact (locallyRingedSpaceMap_congr _ _ _ _ _ _
    (nodeDeckMap_one_of I q h h')).trans (locallyRingedSpaceMap_id _)

theorem deckChainMap_mul (d₁ d₂ : DeckRoot R) :
    deckChainMap I q hq d₁ ≫ deckChainMap I q hq d₂ =
      deckChainMap I q hq (deckMul d₁ d₂) :=
  (tateChainInvFormalGlueData R I q hq I.fg_of_isNoetherianRing).hom_ext fun i => by
    rw [← Category.assoc, deckChainMap_node, Category.assoc, deckChainMap_node,
      ← Category.assoc, nodeSpf_mul, deckChainMap_node]

theorem deckChainMap_one_of (d : DeckRoot R) (h : d.ζ=1) (h' : d.ζinv=1) :
    deckChainMap I q hq d = 𝟙 _ :=
  (tateChainInvFormalGlueData R I q hq I.fg_of_isNoetherianRing).hom_ext fun i => by
    rw [deckChainMap_node, nodeSpf_one_of I q d h h', Category.id_comp, Category.comp_id]

def deckChainIso (d : DeckRoot R) :
    (tateChainInv R I q hq I.fg_of_isNoetherianRing).toLocallyRingedSpace ≅
      (tateChainInv R I q hq I.fg_of_isNoetherianRing).toLocallyRingedSpace where
  hom := deckChainMap I q hq d
  inv := deckChainMap I q hq (deckInv d)
  hom_inv_id := by
    rw [deckChainMap_mul]
    apply deckChainMap_one_of
    · exact d.mul_inv
    · change d.ζinv*d.ζ=1
      rw [mul_comm]
      exact d.mul_inv
  inv_hom_id := by
    rw [deckChainMap_mul]
    apply deckChainMap_one_of
    · change d.ζinv*d.ζ=1
      rw [mul_comm]
      exact d.mul_inv
    · exact d.mul_inv
end Iut.SourceFaithful.GateACanonicalActionDeckChainLaws
#print axioms Iut.SourceFaithful.GateACanonicalActionDeckChainLaws.nodeSpf_mul
#print axioms Iut.SourceFaithful.GateACanonicalActionDeckChainLaws.nodeSpf_one_of
#print axioms Iut.SourceFaithful.GateACanonicalActionDeckChainLaws.deckChainMap_mul
#print axioms Iut.SourceFaithful.GateACanonicalActionDeckChainLaws.deckChainMap_one_of
#print axioms Iut.SourceFaithful.GateACanonicalActionDeckChainLaws.deckChainIso
