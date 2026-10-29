module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatKernelSeries

/-! # Actual square-summable point-evaluation vectors on the original cylinder -/
@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)

theorem radialModeHeatPointRiesz_summable_norm_sq (r : ℝ) :
    Summable (fun n : ℤ => ‖radialModeHeatPointRiesz ℓ hℓ n ht r‖ ^ 2) := by
  let m := Nat.ceil |r|
  have hr : |r| ≤ radialScale m := by
    have hh := Nat.le_ceil |r|
    dsimp only [radialScale]
    linarith
  have hs := summable_half_frequency_inv_sq.mul_left
    (radialWindowPointCoefficient m t * (2 * warp ℓ (2 * radialScale m) ^ 2))
  apply hs.of_norm_bounded
  intro n
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hh := radialModeHeatPointRiesz_window_norm_sq ℓ hℓ n ht m hr
  rw [div_div_eq_mul_div] at hh
  simpa only [div_eq_mul_inv,one_mul] using hh

def cylinderHeatPointRadialCoefficient (p : CylinderCoordinates) (n : ℤ) : RadialL2 :=
  star (cylinderModeWeight n p) • radialModeHeatPointRiesz ℓ hℓ n ht p.1

theorem cylinderHeatPointRadialCoefficient_summable (p : CylinderCoordinates) :
    Summable (fun n : ℤ => ‖cylinderHeatPointRadialCoefficient ℓ hℓ ht p n‖ ^ 2) := by
  simpa only [cylinderHeatPointRadialCoefficient,norm_smul,norm_star,cylinderModeWeight_norm,one_mul]
    using radialModeHeatPointRiesz_summable_norm_sq ℓ hℓ ht p.1

def cylinderHeatPointCoefficientVector (p : CylinderCoordinates) : lp (fun _ : ℤ => RadialL2) 2 :=
  ⟨cylinderHeatPointRadialCoefficient ℓ hℓ ht p,by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      cylinderHeatPointRadialCoefficient_summable ℓ hℓ ht p⟩

def cylinderHeatPointRiesz (p : CylinderCoordinates) : CylinderL2 :=
  cylinderSeparationUnitary (cylinderHeatPointCoefficientVector ℓ hℓ ht p)

theorem cylinderHeatPointRiesz_coefficient (p : CylinderCoordinates) (n : ℤ) :
    cylinderCoefficientL2 n (cylinderHeatPointRiesz ℓ hℓ ht p) =
      cylinderHeatPointRadialCoefficient ℓ hℓ ht p n := by
  rw [← cylinderSeparationUnitary_symm_apply]
  exact congrArg (fun v : lp (fun _ : ℤ => RadialL2) 2 => v n)
    (cylinderSeparationUnitary.symm_apply_apply _)

theorem cylinderHeatPoint_inner_mode (p : CylinderCoordinates) (u : CylinderL2) (n : ℤ) :
    inner ℂ (cylinderHeatPointCoefficientVector ℓ hℓ ht p n)
      (cylinderSeparationUnitary.symm u n) =
    cylinderModeWeight n p *
      radialModeHeatBounded ℓ hℓ n ht (cylinderCoefficientL2 n u) p.1 := by
  rw [cylinderSeparationUnitary_symm_apply]
  change inner ℂ (star (cylinderModeWeight n p) • radialModeHeatPointRiesz ℓ hℓ n ht p.1)
    (cylinderCoefficientL2 n u) = _
  simp only [inner_smul_left,starRingEnd_apply,star_star,radialModeHeatPointRiesz_inner]

/-- A genuine original cylinder L2 vector represents the absolutely convergent
pointwise separated heat sum. No point evaluation of arbitrary L2 is assumed. -/
theorem cylinderHeatPointRiesz_inner_hasSum (p : CylinderCoordinates) (u : CylinderL2) :
    HasSum (fun n : ℤ => cylinderModeWeight n p *
      radialModeHeatBounded ℓ hℓ n ht (cylinderCoefficientL2 n u) p.1)
      (inner ℂ (cylinderHeatPointRiesz ℓ hℓ ht p) u) := by
  have hh := lp.hasSum_inner (𝕜 := ℂ) (cylinderHeatPointCoefficientVector ℓ hℓ ht p)
    (cylinderSeparationUnitary.symm u)
  have he := cylinderSeparationUnitary.inner_map_map (cylinderHeatPointCoefficientVector ℓ hℓ ht p)
    (cylinderSeparationUnitary.symm u)
  rw [cylinderSeparationUnitary.apply_symm_apply] at he
  rw [← he] at hh
  simpa only [cylinderHeatPoint_inner_mode] using hh

end ArithCoh.Jorgenson.Degeneration.Spin
