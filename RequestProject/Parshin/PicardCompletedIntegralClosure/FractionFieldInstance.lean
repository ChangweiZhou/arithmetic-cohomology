import RequestProject.Parshin.PicardCompletedIntegralClosure.FractionFieldBridge
import RequestProject.Parshin.PicardCompletedCharacters.CoverInjection
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Actual fraction-field instance for the completed Picard cubic normalization

Unlike a bare "every element has denominators" statement, this produces
Mathlib's genuine `IsFractionRing` interface for the entire completed cover
and toric target. It uses the already checked finite source map,
character-projector injection, and universal s⁴-conductor.

The missing normality of the target is deliberately NOT assumed or proved.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardCompletedIntegralClosure

open PicardToricIntegration PicardInvariantNormalization

/-- A genuinely injected finite source with a single nonzero common
denominator has the *entire fraction field* of its target. This constructs
the actual localization interface, not merely a representation lemma. -/
theorem fractionRing_of_common_denominator
    {A S : Type*} [CommRing A] [CommRing S] [IsDomain S]
    (f : A →+* S) (hf : Function.Injective f)
    (d : A) (hd : f d ≠ 0)
    (hc : ∀ x : S, ∃ b : A, f b = f d * x) :
    letI : Algebra A (FractionRing S) :=
      ((algebraMap S (FractionRing S)).comp f).toAlgebra
    IsFractionRing A (FractionRing S) := by
  letI : Algebra A (FractionRing S) :=
    ((algebraMap S (FractionRing S)).comp f).toAlgebra
  have hmap (a : A) :
      algebraMap A (FractionRing S) a =
        algebraMap S (FractionRing S) (f a) := rfl
  have hinj : Function.Injective (algebraMap A (FractionRing S)) := by
    intro a b hab
    apply hf
    apply IsFractionRing.injective S (FractionRing S)
    simpa only [hmap] using hab
  letI : FaithfulSMul A (FractionRing S) :=
    (faithfulSMul_iff_algebraMap_injective A (FractionRing S)).mpr hinj
  apply IsFractionRing.of_field A (FractionRing S)
  intro z
  obtain ⟨a,b,hb,hz⟩ := field_fractions_of_common_denominator f d hd hc z
  refine ⟨a,b,?_⟩
  simpa only [hmap] using hz

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
  [IsPrincipalIdealRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]

/-- The actual, concrete completed cubic cover has the fraction field of
the actual toric node, with the algebra structure induced by its constructed
monic-cover homomorphism. No normality typeclass is supplied for the node. -/
theorem completed_cover_fractionRing_instance
    (s : R) (hs : s ≠ 0) (hm : s ∈ IsLocalRing.maximalIdeal R)
    (hchar : (2 : R) ≠ 0)
    (c : SeriesNode (s^3)) (gamma : (SeriesNode (s^3))ˣ)
    (hg : ((gamma.map (completedBaseMap s).toMonoidHom : (SeriesNode s)ˣ) :
      SeriesNode s)^3 = completedBaseMap s c) :
    letI : IsDomain (SeriesNode s) :=
      PicardNodeWeierstrass.completed_node_domain_complete_local_pid s hs hm hchar
    letI : Algebra (CompletedCover s c) (FractionRing (SeriesNode s)) :=
      ((algebraMap (SeriesNode s) (FractionRing (SeriesNode s))).comp
        (completedCoverMap s c (gamma.map (completedBaseMap s).toMonoidHom) hg)).toAlgebra
    IsFractionRing (CompletedCover s c) (FractionRing (SeriesNode s)) := by
  letI : IsDomain (SeriesNode s) :=
    PicardNodeWeierstrass.completed_node_domain_complete_local_pid s hs hm hchar
  let g := gamma.map (completedBaseMap s).toMonoidHom
  let f := completedCoverMap s c g hg
  letI : Algebra (CompletedCover s c) (FractionRing (SeriesNode s)) :=
    ((algebraMap (SeriesNode s) (FractionRing (SeriesNode s))).comp f).toAlgebra
  have hf : Function.Injective f :=
    PicardCompletedCharacters.domain_completed_cover_injective s hs c gamma hg
  have hsr : IsLeftRegular (algebraMap R (SeriesNode s) s) := by
    rw [←series_node_relation s]
    have hr : IsLeftRegular s := fun _ _ h => mul_left_cancel₀ hs h
    exact (PicardInvariantNormalization2.seriesU_regular s hr).mul
      (PicardInvariantNormalization2.seriesV_regular s hr)
  have hsn : algebraMap R (SeriesNode s) s ≠ 0 := by
    intro h
    have he : (0 : SeriesNode s) = 1 := hsr (by simp [h])
    exact zero_ne_one he
  let d : CompletedCover s c :=
    algebraMap (SeriesNode (s^3)) (CompletedCover s c)
      ((algebraMap R (SeriesNode (s^3)) s)^4)
  have hd : f d = (algebraMap R (SeriesNode s) s)^4 := by
    change completedCoverMap s c g hg
      (algebraMap (SeriesNode (s^3)) (CompletedCover s c)
        ((algebraMap R (SeriesNode (s^3)) s)^4)) =
      (algebraMap R (SeriesNode s) s)^4
    rw [completedCoverMap_base, map_pow, completedBaseMap_scalar]
  have hdne : f d ≠ 0 := by rw [hd]; exact pow_ne_zero _ hsn
  have hc : ∀ x : SeriesNode s, ∃ b : CompletedCover s c, f b = f d * x := by
    intro x
    obtain ⟨b, hb⟩ := completed_cover_conductor s c gamma hg x
    refine ⟨b, ?_⟩
    rw [hd]
    exact hb
  exact fractionRing_of_common_denominator f hf d hdne hc

end ArithCoh.Parshin.PicardCompletedIntegralClosure
