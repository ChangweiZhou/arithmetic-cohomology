import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-! Actual faithfully-flat descent of a cleared-denominator regularity
certificate. No completion or global sheaf is manufactured by an interface. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardTheoremBFromStableModel
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Module.FaithfullyFlat R S]

theorem denominator_divisibility_descends (a b : R)
    (h : ∃ y : S,algebraMap R S a=algebraMap R S b*y) :
    ∃ c : R,a=b*c := by
  have hm : algebraMap R S a∈(Ideal.span {b}).map (algebraMap R S) := by
    rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
    exact h
  have ha : a∈((Ideal.span {b}).map (algebraMap R S)).comap (algebraMap R S) := hm
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat] at ha
  exact Ideal.mem_span_singleton.mp ha

/-- A rational coefficient whose denominator divides after faithfully-flat
base change already has an actual integral coefficient in the source ring. -/
theorem fraction_regular_descends [IsDomain R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] (a b : R) (hb : b≠0)
    (h : ∃ y : S,algebraMap R S a=algebraMap R S b*y) :
    ∃ c : R,algebraMap R K a/algebraMap R K b=algebraMap R K c := by
  obtain ⟨c,hc⟩ := denominator_divisibility_descends a b h
  refine ⟨c,?_⟩
  have hbK : algebraMap R K b≠0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb
  rw [hc,map_mul]
  field_simp
end ArithCoh.Parshin.PicardTheoremBFromStableModel
