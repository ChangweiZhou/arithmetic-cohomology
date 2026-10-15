module

public import RequestProject.ProjectiveTwists.CoordinateRatios

/-!
# Actual nonvanishing loci of the standard coordinate fractions

The section `coordinateSection R N j i` is `X_i / X_j` on the actual
standard chart `U_j`. Its structure-sheaf basic open is precisely `U_j ∩ U_i`.
The restriction theorem allows denominator clearing on arbitrary subopens,
without requiring the numerator coordinate to be invertible everywhere.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MvPolynomial HomogeneousLocalization ArithCoh.Geom

namespace ArithCoh.Projective
variable (R : Type) [CommRing R] (N : ℕ)

/-- The germ of `X_i / X_j` is a unit exactly where `X_i` does not vanish. -/
lemma coordinateSection_isUnit_germ (j i : Fin (N + 1))
    (p : space R N) (hj : p ∈ standardOpen R N j) :
    IsUnit ((space R N).presheaf.germ (standardOpen R N j) p hj
      (coordinateSection R N j i)) ↔ p ∈ standardOpen R N i := by
  rw [← isUnit_map_iff (Proj.stalkIso' (grading R N) p)]
  change IsUnit ((Proj.stalkIso' (grading R N) p)
    ((ProjectiveSpectrum.Proj.structureSheaf (grading R N)).presheaf.germ (standardOpen R N j) p hj
      (coordinateSection R N j i))) ↔ p ∈ standardOpen R N i
  rw [Proj.stalkIso'_germ, ← HomogeneousLocalization.isUnit_iff_isUnit_val]
  have hv := coordinateSection_val R N j i le_rfl ⟨p, hj⟩
  rw [resO_refl] at hv
  rw [hv, Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff]
  rfl

/-- The genuine structure-sheaf basic open of `X_i / X_j` is `U_j ∩ U_i`. -/
theorem coordinateSection_basicOpen (j i : Fin (N + 1)) :
    (space R N).basicOpen (coordinateSection R N j i) =
      standardOpen R N j ⊓ standardOpen R N i := by
  ext p
  change (∃ (hj : p ∈ standardOpen R N j),
    IsUnit ((space R N).presheaf.germ (standardOpen R N j) p hj
      (coordinateSection R N j i))) ↔
    p ∈ standardOpen R N j ∧ p ∈ standardOpen R N i
  constructor
  · rintro ⟨hj, h⟩
    exact ⟨hj, (coordinateSection_isUnit_germ R N j i p hj).mp h⟩
  · rintro ⟨hj, hi⟩
    exact ⟨hj, (coordinateSection_isUnit_germ R N j i p hj).mpr hi⟩

/-- After restriction to any subopen of `U_j`, the nonvanishing locus is its
intersection with `U_i`. This is an equality of actual scheme opens. -/
theorem coordinateSection_basicOpen_res (j i : Fin (N + 1))
    {W : (space R N).Opens} (hj : W ≤ standardOpen R N j) :
    (space R N).basicOpen (resO hj (coordinateSection R N j i)) =
      W ⊓ standardOpen R N i := by
  change (space R N).basicOpen
    ((space R N).presheaf.map (homOfLE hj).op (coordinateSection R N j i)) = _
  rw [Scheme.basicOpen_res, coordinateSection_basicOpen,
    ← inf_assoc, inf_eq_left.mpr hj]

/-- In particular the coordinate basic open on `U_j ∩ U_k` is the genuine
triple chart intersection. -/
theorem coordinateSection_basicOpen_overlap (j k i : Fin (N + 1)) :
    (space R N).basicOpen
      (resO (show standardOpen R N j ⊓ standardOpen R N k ≤ standardOpen R N j
        from inf_le_left) (coordinateSection R N j i)) =
      (standardOpen R N j ⊓ standardOpen R N k) ⊓ standardOpen R N i :=
  coordinateSection_basicOpen_res R N j i inf_le_left

/-- The ratio product identity only requires the two denominator coordinates
invertible; the numerator coordinate may vanish. -/
theorem coordinateSection_comp_of_le (j k i : Fin (N + 1))
    {W : (space R N).Opens} (hj : W ≤ standardOpen R N j)
    (hk : W ≤ standardOpen R N k) :
    resO hj (coordinateSection R N j k) * resO hk (coordinateSection R N k i) =
      resO hj (coordinateSection R N j i) := by
  apply Subtype.ext
  funext p
  apply HomogeneousLocalization.val_injective
  change (((resO hj (coordinateSection R N j k)).1 p) *
    ((resO hk (coordinateSection R N k i)).1 p)).val =
      ((resO hj (coordinateSection R N j i)).1 p).val
  rw [HomogeneousLocalization.val_mul, coordinateSection_val, coordinateSection_val,
    coordinateSection_val, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
  ring

/-- Natural powers of the denominator-clearing functions obey the same product
identity on every common subopen of the two denominator charts. -/
theorem coordinateSection_pow_comp_of_le (j k i : Fin (N + 1)) (m : ℕ)
    {W : (space R N).Opens} (hj : W ≤ standardOpen R N j)
    (hk : W ≤ standardOpen R N k) :
    resO hj (coordinateSection R N j k) ^ m *
      resO hk (coordinateSection R N k i) ^ m =
        resO hj (coordinateSection R N j i) ^ m := by
  rw [← mul_pow, coordinateSection_comp_of_le R N j k i hj hk]

end ArithCoh.Projective
