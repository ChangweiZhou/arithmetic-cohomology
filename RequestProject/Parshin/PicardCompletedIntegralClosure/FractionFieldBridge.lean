import RequestProject.Parshin.PicardCompletedIntegralClosure.DomainBirational
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The full fraction field of the actual completed Picard cubic cover

A common nonzero conductor denominator clears *every* element of the target,
including all infinite formal series. The generic algebraic lemma below then
identifies the rational functions of the target with fractions from the source.

No normality typeclass for the completed node is assumed or asserted.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardCompletedIntegralClosure

open PicardToricIntegration PicardInvariantNormalization

/-- Rational fractions over the target admit source numerator and denominator
whenever one fixed nonzero image denominator clears the entire target. -/
theorem field_fractions_of_common_denominator
    {A S : Type*} [CommRing A] [CommRing S] [IsDomain S]
    (f : A →+* S) (d : A) (hd : f d ≠ 0)
    (hc : ∀ x : S, ∃ b : A, f b = f d * x) :
    ∀ z : FractionRing S, ∃ a b : A, f b ≠ 0 ∧
      z = algebraMap S (FractionRing S) (f a) /
        algebraMap S (FractionRing S) (f b) := by
  intro z
  obtain ⟨x, y, hy, hz⟩ := IsFractionRing.div_surjective (A := S) z
  obtain ⟨a, ha⟩ := hc x
  obtain ⟨b, hb⟩ := hc y
  have hyne : y ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
  have hbne : f b ≠ 0 := by
    rw [hb]
    exact mul_ne_zero hd hyne
  refine ⟨a, b, hbne, ?_⟩
  have hdF : algebraMap S (FractionRing S) (f d) ≠ 0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective S (FractionRing S)).ne hd
  have hyF : algebraMap S (FractionRing S) y ≠ 0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective S (FractionRing S)).ne hyne
  calc
    z = algebraMap S (FractionRing S) x /
          algebraMap S (FractionRing S) y := hz.symm
    _ = (algebraMap S (FractionRing S) (f d) *
          algebraMap S (FractionRing S) x) /
        (algebraMap S (FractionRing S) (f d) *
          algebraMap S (FractionRing S) y) := by
            field_simp
    _ = algebraMap S (FractionRing S) (f a) /
          algebraMap S (FractionRing S) (f b) := by
            rw [ha, hb, map_mul, map_mul]

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
  [IsPrincipalIdealRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]

/-- Every rational function in the completed toric node is a fraction of
images from the *actual monic completed cubic cover*.

The denominator is proved nonzero, and neither the normality of the target
nor any abstract fraction-field assumption is imported. -/
theorem completed_cover_fraction_surjective
    (s : R) (hs : s ≠ 0) (hm : s ∈ IsLocalRing.maximalIdeal R)
    (hchar : (2 : R) ≠ 0)
    (c : SeriesNode (s^3)) (gamma : (SeriesNode (s^3))ˣ)
    (hg : ((gamma.map (completedBaseMap s).toMonoidHom : (SeriesNode s)ˣ) :
      SeriesNode s)^3 = completedBaseMap s c) :
    letI : IsDomain (SeriesNode s) :=
      PicardNodeWeierstrass.completed_node_domain_complete_local_pid s hs hm hchar
    ∀ z : FractionRing (SeriesNode s),
      ∃ a b : CompletedCover s c,
        completedCoverMap s c (gamma.map (completedBaseMap s).toMonoidHom) hg b ≠ 0 ∧
        z = algebraMap (SeriesNode s) (FractionRing (SeriesNode s))
              (completedCoverMap s c
                (gamma.map (completedBaseMap s).toMonoidHom) hg a) /
            algebraMap (SeriesNode s) (FractionRing (SeriesNode s))
              (completedCoverMap s c
                (gamma.map (completedBaseMap s).toMonoidHom) hg b) := by
  letI : IsDomain (SeriesNode s) :=
    PicardNodeWeierstrass.completed_node_domain_complete_local_pid s hs hm hchar
  let g := gamma.map (completedBaseMap s).toMonoidHom
  let f := completedCoverMap s c g hg
  have hrs : IsLeftRegular s := fun _ _ h => mul_left_cancel₀ hs h
  have hu := PicardInvariantNormalization2.seriesU_regular s hrs
  have hv := PicardInvariantNormalization2.seriesV_regular s hrs
  have hsr : IsLeftRegular (algebraMap R (SeriesNode s) s) := by
    rw [← series_node_relation s]
    exact hu.mul hv
  have hsne : algebraMap R (SeriesNode s) s ≠ 0 := by
    intro he
    have hh : (0 : SeriesNode s) = 1 := hsr (by simp [he])
    exact zero_ne_one hh
  let d : CompletedCover s c :=
    algebraMap (SeriesNode (s^3)) (CompletedCover s c)
      ((algebraMap R (SeriesNode (s^3)) s)^4)
  have hd : f d = (algebraMap R (SeriesNode s) s)^4 := by
    change completedCoverMap s c g hg
      (algebraMap (SeriesNode (s^3)) (CompletedCover s c)
        ((algebraMap R (SeriesNode (s^3)) s)^4)) =
      (algebraMap R (SeriesNode s) s)^4
    rw [completedCoverMap_base, map_pow, completedBaseMap_scalar]
  have hdne : f d ≠ 0 := by
    rw [hd]
    exact pow_ne_zero _ hsne
  have hc : ∀ x : SeriesNode s, ∃ b : CompletedCover s c, f b = f d * x := by
    intro x
    obtain ⟨b, hb⟩ := completed_cover_conductor s c gamma hg x
    refine ⟨b, ?_⟩
    rw [hd]
    exact hb
  exact field_fractions_of_common_denominator f d hdne hc
end ArithCoh.Parshin.PicardCompletedIntegralClosure
