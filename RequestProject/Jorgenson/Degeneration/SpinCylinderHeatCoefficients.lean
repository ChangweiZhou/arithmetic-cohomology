module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatPointVectors

/-! # Original cylinder heat coefficients and genuine point-vector semigroup -/
@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)

theorem cylinderHeat_isSelfAdjoint (t : ℝ) : IsSelfAdjoint (cylinderHeatPositiveTime ℓ hℓ t) :=
  cfc_predicate (R := ℝ) (p := IsSelfAdjoint) _ _

theorem cylinderHeat_inner (t : ℝ) (u v : CylinderL2) :
    inner ℂ (cylinderHeatPositiveTime ℓ hℓ t u) v = inner ℂ u (cylinderHeatPositiveTime ℓ hℓ t v) :=
  (cylinderHeat_isSelfAdjoint ℓ hℓ t).isSymmetric u v

/-- Actual original angular integral coefficients of the SAME full heat. -/
theorem cylinderHeat_coefficient {t : ℝ} (ht : 0 < t) (u : CylinderL2) (n : ℤ) :
    cylinderCoefficientL2 n (cylinderHeatPositiveTime ℓ hℓ t u) =
      radialModeHeat ℓ hℓ n t (cylinderCoefficientL2 n u) := by
  apply ext_inner_left ℂ
  intro f
  calc
    _ = inner ℂ (cylinderModeEmbedding n f) (cylinderHeatPositiveTime ℓ hℓ t u) :=
      (cylinderCoefficient_pairing n f _).symm
    _ = inner ℂ (cylinderHeatPositiveTime ℓ hℓ t (cylinderModeEmbedding n f)) u :=
      (cylinderHeat_inner ℓ hℓ t _ _).symm
    _ = inner ℂ (cylinderModeEmbedding n (radialModeHeat ℓ hℓ n t f)) u := by
      rw [cylinderHeat_preserves_spin_mode ℓ hℓ n ht f]
    _ = inner ℂ (radialModeHeat ℓ hℓ n t f) (cylinderCoefficientL2 n u) :=
      cylinderCoefficient_pairing n _ _
    _ = _ := radialModeHeat_inner ℓ hℓ n t _ _

theorem cylinderHeatPointRiesz_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (p : CylinderCoordinates) :
    cylinderHeatPointRiesz ℓ hℓ (add_pos hs ht) p =
      cylinderHeatPositiveTime ℓ hℓ t (cylinderHeatPointRiesz ℓ hℓ hs p) := by
  apply cylinderSeparationUnitary.symm.injective
  apply lp.ext
  funext n
  rw [cylinderSeparationUnitary_symm_apply,cylinderSeparationUnitary_symm_apply,
    cylinderHeat_coefficient ℓ hℓ ht,cylinderHeatPointRiesz_coefficient,
    cylinderHeatPointRiesz_coefficient]
  change star (cylinderModeWeight n p) • radialModeHeatPointRiesz ℓ hℓ n (add_pos hs ht) p.1 =
    radialModeHeat ℓ hℓ n t (star (cylinderModeWeight n p) • radialModeHeatPointRiesz ℓ hℓ n hs p.1)
  rw [map_smul,radialModeHeatPointRiesz_add ℓ hℓ n hs ht]

end ArithCoh.Jorgenson.Degeneration.Spin
