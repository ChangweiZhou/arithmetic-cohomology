module

public import RequestProject.Round4E.ProjectiveSpaceCover
public import RequestProject.ProjectiveTwists.FiniteChartGluing

/-! Genuine coordinate-ratio sections on Mathlib Proj,
proved coherent by their values in the prime localizations. No domain hypothesis. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MvPolynomial HomogeneousLocalization ArithCoh.Geom

namespace ArithCoh.Projective
variable (R : Type) [CommRing R] (N : ℕ)

/-- The actual homogeneous fraction `X_j / X_i` in `(R[X]_Xi)₀`. -/
def coordinateFraction (i j : Fin (N + 1)) : Away (grading R N) (X i) :=
  Away.mk (grading R N) (coordinate_mem R N i) 1 (X j)
    (by simpa only [one_smul] using coordinate_mem R N j)

/-- The corresponding actual structure-sheaf section on `D₊(X_i)`. -/
def coordinateSection (i j : Fin (N + 1)) : Γ(space R N, standardOpen R N i) :=
  (Proj.awayToSection (grading R N) (X i)).hom (coordinateFraction R N i j)

/-- Evaluation at a point is the genuine fraction in the prime localization.
The section construction and its restriction unfold to `mapId` of the homogeneous fraction. -/
lemma coordinateSection_val (i j : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i) (p : W) :
    ((resO hi (coordinateSection R N i j)).1 p).val =
      Localization.mk (X j)
        (⟨X i, hi p.2⟩ : p.1.asHomogeneousIdeal.toIdeal.primeCompl) := by
  change Localization.mk (X j)
    (⟨X i ^ 1, _⟩ : p.1.asHomogeneousIdeal.toIdeal.primeCompl) = _
  congr 1
  apply Subtype.ext
  exact pow_one _

/-- The diagonal coordinate ratio equals one on every subopen. -/
lemma coordinateSection_self (i : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i) :
    resO hi (coordinateSection R N i i) = 1 := by
  apply Subtype.ext
  funext p
  apply HomogeneousLocalization.val_injective
  simp only [Proj.one_apply, HomogeneousLocalization.val_one]
  rw [coordinateSection_val]
  exact Localization.mk_self (⟨X i, hi p.2⟩ : p.1.asHomogeneousIdeal.toIdeal.primeCompl)

/-- The exact ratio cocycle on every common subopen, proved pointwise in actual localizations. -/
lemma coordinateSection_comp (i j k : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i)
    (hj : W ≤ standardOpen R N j) (hk : W ≤ standardOpen R N k) :
    resO hi (coordinateSection R N i j) * resO hj (coordinateSection R N j k) =
      resO hi (coordinateSection R N i k) := by
  apply Subtype.ext
  funext p
  apply HomogeneousLocalization.val_injective
  change (((resO hi (coordinateSection R N i j)).1 p) *
    ((resO hj (coordinateSection R N j k)).1 p)).val =
      ((resO hi (coordinateSection R N i k)).1 p).val
  rw [HomogeneousLocalization.val_mul, coordinateSection_val, coordinateSection_val,
    coordinateSection_val, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
  ring

/-- Actual section `X_j/X_i` on the chart intersection. -/
def coordinateRatio (i j : Fin (N + 1)) :
    Γ(space R N, standardOpen R N i ⊓ standardOpen R N j) :=
  resO inf_le_left (coordinateSection R N i j)

lemma coordinateRatio_restrict (i j : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i)
    (hj : W ≤ standardOpen R N j) :
    resO (le_inf hi hj) (coordinateRatio R N i j) =
      resO hi (coordinateSection R N i j) := by
  simp only [coordinateRatio, resO_resO]

/-- The inverse is the other actual coordinate fraction, restricted to the same open. -/
def coordinateRatioUnit (i j : Fin (N + 1)) :
    Γ(space R N, standardOpen R N i ⊓ standardOpen R N j)ˣ where
  val := coordinateRatio R N i j
  inv := resO inf_le_right (coordinateSection R N j i)
  val_inv := by
    change resO inf_le_left (coordinateSection R N i j) *
      resO inf_le_right (coordinateSection R N j i) = 1
    rw [coordinateSection_comp R N i j i inf_le_left inf_le_right inf_le_left,
      coordinateSection_self]
  inv_val := by
    change resO inf_le_right (coordinateSection R N j i) *
      resO inf_le_left (coordinateSection R N i j) = 1
    rw [coordinateSection_comp R N j i j inf_le_right inf_le_left inf_le_right,
      coordinateSection_self]

/-- Pull the actual ratio unit to any common subopen. -/
def coordinateRatioUnitOn (i j : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i)
    (hj : W ≤ standardOpen R N j) : Γ(space R N, W)ˣ :=
  Units.map (resO (le_inf hi hj)).toMonoidHom (coordinateRatioUnit R N i j)

@[simp] lemma coordinateRatioUnitOn_val (i j : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i)
    (hj : W ≤ standardOpen R N j) :
    (coordinateRatioUnitOn R N i j hi hj : Γ(space R N, W)) =
      resO hi (coordinateSection R N i j) := by
  exact coordinateRatio_restrict R N i j hi hj

lemma coordinateRatioUnitOn_self (i : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i) :
    coordinateRatioUnitOn R N i i hi hi = 1 := by
  apply Units.ext
  rw [coordinateRatioUnitOn_val, Units.val_one, coordinateSection_self]

lemma coordinateRatioUnitOn_comp (i j k : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i)
    (hj : W ≤ standardOpen R N j) (hk : W ≤ standardOpen R N k) :
    coordinateRatioUnitOn R N i j hi hj * coordinateRatioUnitOn R N j k hj hk =
      coordinateRatioUnitOn R N i k hi hk := by
  apply Units.ext
  simp only [Units.val_mul, coordinateRatioUnitOn_val]
  exact coordinateSection_comp R N i j k hi hj hk

/-- Restriction respects integer powers of genuine units even though the ambient ring
need not have a division operation. -/
lemma resO_unit_zpow {X : Scheme} {W W' : X.Opens} (h : W' ≤ W)
    (a : Γ(X, W)ˣ) (n : ℤ) :
    resO h (↑(a ^ n) : Γ(X, W)) =
      (↑((Units.map (resO h).toMonoidHom a) ^ n) : Γ(X, W')) :=
  congrArg Units.val (map_zpow (Units.map (resO h).toMonoidHom) a n)

/-- Integer-power ratio cocycle on every common subopen, before constructing the gluing data. -/
lemma coordinateRatioPower_comp (n : ℤ) (i j k : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i)
    (hj : W ≤ standardOpen R N j) (hk : W ≤ standardOpen R N k) :
    resO (le_inf hi hj) (↑(coordinateRatioUnit R N i j ^ n)) *
      resO (le_inf hj hk) (↑(coordinateRatioUnit R N j k ^ n)) =
        resO (le_inf hi hk) (↑(coordinateRatioUnit R N i k ^ n)) := by
  rw [resO_unit_zpow, resO_unit_zpow, resO_unit_zpow]
  change (↑(coordinateRatioUnitOn R N i j hi hj ^ n) : Γ(space R N, W)) *
    ↑(coordinateRatioUnitOn R N j k hj hk ^ n) =
      ↑(coordinateRatioUnitOn R N i k hi hk ^ n)
  rw [← Units.val_mul, ← mul_zpow, coordinateRatioUnitOn_comp]

/-- Actual transition cocycle `(X_j/X_i)^n` for every integer n. -/
def coordinatePowerCocycle (n : ℤ) : ChartCocycle (standardOpen R N) where
  transition i j := ↑(coordinateRatioUnit R N i j ^ n)
  identity i W hi := by
    rw [resO_unit_zpow]
    change (↑(coordinateRatioUnitOn R N i i hi hi ^ n) : Γ(space R N, W)) = 1
    rw [coordinateRatioUnitOn_self, one_zpow, Units.val_one]
  composition i j k W hi hj hk := coordinateRatioPower_comp R N n i j k hi hj hk

@[simp] lemma coordinatePowerCocycle_zero (i j : Fin (N + 1)) :
    (coordinatePowerCocycle R N 0).transition i j = 1 := by
  simp only [coordinatePowerCocycle, zpow_zero, Units.val_one]

@[simp] lemma coordinatePowerCocycle_one (i j : Fin (N + 1)) :
    (coordinatePowerCocycle R N 1).transition i j = coordinateRatio R N i j := by
  simp only [coordinatePowerCocycle, zpow_one]
  rfl

@[simp] lemma coordinatePowerCocycle_neg_one (i j : Fin (N + 1)) :
    (coordinatePowerCocycle R N (-1)).transition i j =
      resO inf_le_right (coordinateSection R N j i) := by
  simp only [coordinatePowerCocycle, zpow_neg_one]
  rfl

end ArithCoh.Projective
