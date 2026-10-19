module

public import RequestProject.ProjectiveTwists.BasicSectionLocalization
public import RequestProject.ProjectiveTwists.IntersectionFrame

/-!
# Coordinate overlap identities before twisting-sheaf assembly

The coordinate-ratio unit is identified with its actual homogeneous fraction.
Its integer powers relate the two genuine frames in the full localization at
`X_i * X_j`. All statements here are independent of `PNTwist`.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MvPolynomial HomogeneousLocalization ArithCoh.Geom ArithCoh.ProjectiveTwists
namespace ArithCoh.Projective
variable (R : Type) [CommRing R] (N : ℕ)

/-- The actual structure-function identification on the pairwise coordinate intersection. -/
abbrev pairSectionRingEquiv (i j : Fin (N + 1)) :=
  basicSectionRingEquiv R N (X i * X j)
    (SetLike.mul_mem_graded (coordinate_mem R N i) (coordinate_mem R N j)) (by omega)

lemma pairBasicOpen_eq (i j : Fin (N + 1)) :
    Proj.basicOpen (grading R N) (X i * X j) = standardOpen R N i ⊓ standardOpen R N j :=
  Proj.basicOpen_mul (grading R N) (X i) (X j)

/-- The actual geometric ratio unit, expressed in the actual degree-zero localization
of the pairwise intersection. -/
def pairRatioUnit (i j : Fin (N + 1)) : (Away (grading R N) (X i * X j))ˣ :=
  Units.map (((pairSectionRingEquiv R N i j).toRingHom.comp
    (resO (pairBasicOpen_eq R N i j).le)).toMonoidHom) (coordinateRatioUnit R N i j)

lemma pairRatioUnit_val (i j : Fin (N + 1)) :
    (pairRatioUnit R N i j : Away (grading R N) (X i * X j)) =
      HomogeneousLocalization.awayMap (grading R N) (coordinate_mem R N j) rfl
        (coordinateFraction R N i j) := by
  change pairSectionRingEquiv R N i j
    (resO (pairBasicOpen_eq R N i j).le (coordinateRatio R N i j)) = _
  simp only [coordinateRatio, resO_resO]
  rw [basicSectionRingEquiv_restrict R N i (coordinate_mem R N j) rfl]
  congr 1
  change basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos
    ((basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos).symm
      (coordinateFraction R N i j)) = coordinateFraction R N i j
  exact RingEquiv.apply_symm_apply _ _

/-- Before further localization, Xi times the actual fraction Xj/Xi is Xj. -/
lemma coordinateUnit_mul_fraction (i j : Fin (N + 1)) :
    (coordinateUnit (X (R := R) i) : Localization.Away (X (R := R) i)) *
      (coordinateFraction R N i j).val =
        algebraMap (MvPolynomial (Fin (N + 1)) R) (Localization.Away (X i)) (X j) := by
  change algebraMap (MvPolynomial (Fin (N + 1)) R) (Localization.Away (X i)) (X i) *
    Localization.mk (X j) ⟨X i ^ 1, _⟩ =
      algebraMap (MvPolynomial (Fin (N + 1)) R) (Localization.Away (X i)) (X j)
  rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, pow_one]

/-- The degree-one coordinate frame is the canonical image of its coordinate. -/
lemma coordinatePowerAtProduct_one_val
    {f g x : MvPolynomial (Fin (N + 1)) R} (hx : x = f * g) :
    (coordinatePowerAtProduct hx 1 : Localization.Away x) =
      algebraMap (MvPolynomial (Fin (N + 1)) R) (Localization.Away x) f := by
  simp only [coordinatePowerAtProduct, zpow_one, Units.coe_map]
  exact awayLocalizationMap_algebraMap _ f

/-- The exact n=1 unit identity in the ACTUAL full localization at Xi*Xj. -/
lemma pairFrame_mul_ratio_one (i j : Fin (N + 1)) :
    coordinatePowerAtProduct (f := X (R := R) i) (g := X j) rfl 1 *
      Units.map (algebraMap (Away (grading R N) (X i * X j))
        (Localization.Away (X i * X j))).toMonoidHom (pairRatioUnit R N i j) =
    coordinatePowerAtProduct (f := X j) (g := X i) (mul_comm (X i) (X j)) 1 := by
  apply Units.ext
  rw [Units.val_mul, coordinatePowerAtProduct_one_val, coordinatePowerAtProduct_one_val,
    Units.coe_map]
  change algebraMap (MvPolynomial (Fin (N + 1)) R) (Localization.Away (X i * X j)) (X i) *
    (pairRatioUnit R N i j : Away (grading R N) (X i * X j)).val =
      algebraMap (MvPolynomial (Fin (N + 1)) R) (Localization.Away (X i * X j)) (X j)
  rw [pairRatioUnit_val]
  have h := congrArg (awayLocalizationMap
      (show X (R := R) i ∣ X i * X j from ⟨X j, rfl⟩))
    (coordinateUnit_mul_fraction R N i j)
  rw [map_mul, awayLocalizationMap_val (grading R N) (coordinate_mem R N j) rfl] at h
  simpa only [coordinateUnit, awayLocalizationMap_algebraMap] using h

lemma coordinatePowerAtProduct_eq_zpow_one
    {f g x : MvPolynomial (Fin (N + 1)) R} (hx : x = f * g) (n : ℤ) :
    coordinatePowerAtProduct hx n = coordinatePowerAtProduct hx 1 ^ n := by
  simp only [coordinatePowerAtProduct, zpow_one, map_zpow]

/-- All integer frame powers satisfy Xi^n (Xj/Xi)^n = Xj^n, including negative n. -/
lemma pairFrame_mul_ratio (n : ℤ) (i j : Fin (N + 1)) :
    coordinatePowerAtProduct (f := X (R := R) i) (g := X j) rfl n *
      Units.map (algebraMap (Away (grading R N) (X i * X j))
        (Localization.Away (X i * X j))).toMonoidHom (pairRatioUnit R N i j ^ n) =
    coordinatePowerAtProduct (f := X j) (g := X i) (mul_comm (X i) (X j)) n := by
  rw [map_zpow, coordinatePowerAtProduct_eq_zpow_one R N rfl n,
    coordinatePowerAtProduct_eq_zpow_one R N (mul_comm (X i) (X j)) n,
    ← mul_zpow, pairFrame_mul_ratio_one]

lemma pairSectionRingEquiv_ratio_power (n : ℤ) (i j : Fin (N + 1)) :
    pairSectionRingEquiv R N i j
      (resO (pairBasicOpen_eq R N i j).le (↑(coordinateRatioUnit R N i j ^ n))) =
      (↑(pairRatioUnit R N i j ^ n) : Away (grading R N) (X i * X j)) :=
  congrArg Units.val (map_zpow
    (Units.map (((pairSectionRingEquiv R N i j).toRingHom.comp
      (resO (pairBasicOpen_eq R N i j).le)).toMonoidHom)) (coordinateRatioUnit R N i j) n)

/-- The all-integer triple cocycle as an equality of actual units on any common
subopen, independent of the cocycle structure used for gluing. -/
lemma coordinateRatioUnitOn_zpow_comp (n : ℤ) (i j k : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i)
    (hj : W ≤ standardOpen R N j) (hk : W ≤ standardOpen R N k) :
    coordinateRatioUnitOn R N i j hi hj ^ n *
      coordinateRatioUnitOn R N j k hj hk ^ n =
        coordinateRatioUnitOn R N i k hi hk ^ n := by
  rw [← mul_zpow, coordinateRatioUnitOn_comp]

/-- The same genuine ratio unit in the actual degree-zero localization of an
arbitrary positive-degree basic open contained in both coordinate charts. -/
def basicRatioUnit (f : MvPolynomial (Fin (N + 1)) R) {d : ℕ}
    (hf : f ∈ grading R N d) (hd : 0 < d) (i j : Fin (N + 1))
    (hi : Proj.basicOpen (grading R N) f ≤ standardOpen R N i)
    (hj : Proj.basicOpen (grading R N) f ≤ standardOpen R N j) :
    (Away (grading R N) f)ˣ :=
  Units.map (basicSectionRingEquiv R N f hf hd).toRingHom.toMonoidHom
    (coordinateRatioUnitOn R N i j hi hj)

/-- The integer-power triple cocycle holds in one actual homogeneous-localization
ring, for example the localization at `X_i * X_j * X_k`. -/
lemma basicRatioUnit_zpow_comp (f : MvPolynomial (Fin (N + 1)) R) {d : ℕ}
    (hf : f ∈ grading R N d) (hd : 0 < d) (n : ℤ) (i j k : Fin (N + 1))
    (hi : Proj.basicOpen (grading R N) f ≤ standardOpen R N i)
    (hj : Proj.basicOpen (grading R N) f ≤ standardOpen R N j)
    (hk : Proj.basicOpen (grading R N) f ≤ standardOpen R N k) :
    basicRatioUnit R N f hf hd i j hi hj ^ n *
      basicRatioUnit R N f hf hd j k hj hk ^ n =
        basicRatioUnit R N f hf hd i k hi hk ^ n := by
  simpa only [basicRatioUnit, map_zpow, map_mul] using
    congrArg (Units.map (basicSectionRingEquiv R N f hf hd).toRingHom.toMonoidHom)
      (coordinateRatioUnitOn_zpow_comp R N n i j k hi hj hk)

/-- The degree-zero regression of the actual localized frame identity. -/
lemma pairFrame_mul_ratio_zero (i j : Fin (N + 1)) :
    coordinatePowerAtProduct (f := X (R := R) i) (g := X j) rfl 0 *
      Units.map (algebraMap (Away (grading R N) (X i * X j))
        (Localization.Away (X i * X j))).toMonoidHom (pairRatioUnit R N i j ^ (0 : ℤ)) =
    coordinatePowerAtProduct (f := X j) (g := X i) (mul_comm (X i) (X j)) 0 :=
  pairFrame_mul_ratio R N 0 i j

/-- The negative-one regression uses the genuine inverse ratio unit and inverse
coordinate frames in the full pairwise localization. -/
lemma pairFrame_mul_ratio_neg_one (i j : Fin (N + 1)) :
    coordinatePowerAtProduct (f := X (R := R) i) (g := X j) rfl (-1) *
      Units.map (algebraMap (Away (grading R N) (X i * X j))
        (Localization.Away (X i * X j))).toMonoidHom ((pairRatioUnit R N i j)⁻¹) =
    coordinatePowerAtProduct (f := X j) (g := X i) (mul_comm (X i) (X j)) (-1) := by
  simpa only [zpow_neg_one] using pairFrame_mul_ratio R N (-1) i j

end ArithCoh.Projective
