import RequestProject.Parshin.PicardCompletedCharacters.CoverInjection
import RequestProject.Parshin.PicardCompletedIntegralClosure.CoverImage
import RequestProject.Parshin.PicardNodeWeierstrass.Completeness

/-!
# Picard completed cubic cover: actual source domain and birational fractions

The source is the already constructed monic cubic `CompletedCover`, not an
abstractly postulated integral domain.  Its concrete map to `SeriesNode s`
is proved injective by character projectors, and the target's domain instance
is supplied by the previously checked Weierstrass argument.

The denominator theorem says that every target element is a fraction of two
elements from the actual source, with a nonzero denominator in the target.
It uses the *proved* conductor `s^4`, for all formal series.

No target normality, scheme/completion identification or geometry is claimed.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardCompletedIntegralClosure

open PicardToricIntegration PicardInvariantNormalization

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
  [IsPrincipalIdealRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]

/-- The actual source of the completed cubic Picard cover is a domain.
Neither a source-domain hypothesis nor normality of the target is assumed. -/
theorem completed_cover_domain_complete_local_pid
    (s : R) (hs : s ≠ 0) (hm : s ∈ IsLocalRing.maximalIdeal R)
    (hchar : (2 : R) ≠ 0)
    (c : SeriesNode (s^3)) (gamma : (SeriesNode (s^3))ˣ)
    (hg : ((gamma.map (completedBaseMap s).toMonoidHom : (SeriesNode s)ˣ) :
      SeriesNode s)^3 = completedBaseMap s c) :
    IsDomain (CompletedCover s c) := by
  letI : IsDomain (SeriesNode s) :=
    PicardNodeWeierstrass.completed_node_domain_complete_local_pid s hs hm hchar
  exact (PicardCompletedCharacters.domain_completed_cover_injective s hs c gamma hg).isDomain _

/-- A concrete denominator witness for *every* target formal series:
the completed cubic source and its toric target have the same rational
function field. The statement is made as a denominator criterion and does
not rely on an unproved abstract `IsFractionRing` instance.

The denominator is the image of `s^4` in the source; it is nonzero because
the target is a domain and multiplication by `s` is regular. -/
theorem completed_cover_birational_denominators
    (s : R) (hs : s ≠ 0) (hm : s ∈ IsLocalRing.maximalIdeal R)
    (hchar : (2 : R) ≠ 0)
    (c : SeriesNode (s^3)) (gamma : (SeriesNode (s^3))ˣ)
    (hg : ((gamma.map (completedBaseMap s).toMonoidHom : (SeriesNode s)ˣ) :
      SeriesNode s)^3 = completedBaseMap s c) :
    ∀ x : SeriesNode s, ∃ a b : CompletedCover s c,
      completedCoverMap s c (gamma.map (completedBaseMap s).toMonoidHom) hg a ≠ 0 ∧
      completedCoverMap s c (gamma.map (completedBaseMap s).toMonoidHom) hg a * x =
        completedCoverMap s c (gamma.map (completedBaseMap s).toMonoidHom) hg b := by
  letI : IsDomain (SeriesNode s) :=
    PicardNodeWeierstrass.completed_node_domain_complete_local_pid s hs hm hchar
  let g := gamma.map (completedBaseMap s).toMonoidHom
  let f := completedCoverMap s c g hg
  have hrs : IsLeftRegular s := fun _ _ h => mul_left_cancel₀ hs h
  have hsu := PicardInvariantNormalization2.seriesU_regular s hrs
  have hsv := PicardInvariantNormalization2.seriesV_regular s hrs
  have hsm : IsLeftRegular (algebraMap R (SeriesNode s) s) := by
    rw [← series_node_relation s]
    exact hsu.mul hsv
  have hsn : algebraMap R (SeriesNode s) s ≠ 0 := by
    intro h0
    have he : (0 : SeriesNode s) = 1 := hsm (by simp [h0])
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
  intro x
  obtain ⟨b, hb⟩ := completed_cover_conductor s c gamma hg x
  refine ⟨d, b, ?_, ?_⟩
  · change f d ≠ 0
    rw [hd]
    exact pow_ne_zero _ hsn
  · change f d * x = f b
    rw [hd]
    exact hb.symm

end ArithCoh.Parshin.PicardCompletedIntegralClosure
