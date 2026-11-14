module
public import RequestProject.Jorgenson.Degeneration.SpinRadialFreeHeatDerivative
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatCoefficients

/-! Actual radial differentiation of the FULL original cylinder spin heat.
All modes are reconstructed in the genuine product Hilbert space, with a
constant independent of mode, neck length and radial position. -/
@[expose] public noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)

theorem modeRadialHeatDerivative_memℓp (f : CylinderModeL2) :
    Memℓp (fun n => radialModeHeatFreeDerivative ℓ hℓ n ht (f n)) 2 := by
  apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
  have hs := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hs ⊢
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => radialModeHeatFreeDerivative_energy ℓ hℓ n ht (f n))
    (hs.mul_left (Real.exp (-1) / t + 1 / 2))

def modeRadialHeatDerivativeLinear : CylinderModeL2 →ₗ[ℂ] CylinderModeL2 where
  toFun f := ⟨fun n => radialModeHeatFreeDerivative ℓ hℓ n ht (f n),modeRadialHeatDerivative_memℓp ℓ hℓ ht f⟩
  map_add' f g := by
    apply lp.ext
    funext n
    exact (radialModeHeatFreeDerivative ℓ hℓ n ht).map_add (f n) (g n)
  map_smul' c f := by
    apply lp.ext
    funext n
    exact (radialModeHeatFreeDerivative ℓ hℓ n ht).map_smul c (f n)

theorem modeRadialHeatDerivativeLinear_norm_sq (f : CylinderModeL2) :
    ‖modeRadialHeatDerivativeLinear ℓ hℓ ht f‖ ^ 2 ≤ (Real.exp (-1) / t + 1 / 2) * ‖f‖ ^ 2 := by
  have ho := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (modeRadialHeatDerivativeLinear ℓ hℓ ht f)
  have hi := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at ho hi
  rw [ho,hi,← tsum_mul_left]
  apply Summable.tsum_le_tsum
  · intro n
    exact radialModeHeatFreeDerivative_energy ℓ hℓ n ht (f n)
  · have hs := (lp.memℓp (modeRadialHeatDerivativeLinear ℓ hℓ ht f)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hs
  · have hs := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hs.mul_left (Real.exp (-1) / t + 1 / 2)

theorem modeRadialHeatDerivativeLinear_norm (f : CylinderModeL2) :
    ‖modeRadialHeatDerivativeLinear ℓ hℓ ht f‖ ≤ Real.sqrt (Real.exp (-1) / t + 1 / 2) * ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ Real.exp (-1) / t + 1 / 2)]
  exact modeRadialHeatDerivativeLinear_norm_sq ℓ hℓ ht f

def modeRadialHeatDerivative : CylinderModeL2 →L[ℂ] CylinderModeL2 :=
  (modeRadialHeatDerivativeLinear ℓ hℓ ht).mkContinuous (Real.sqrt (Real.exp (-1) / t + 1 / 2))
    (modeRadialHeatDerivativeLinear_norm ℓ hℓ ht)

def cylinderRadialHeatDerivative : CylinderL2 →L[ℂ] CylinderL2 :=
  cylinderSeparationUnitary.toLinearIsometry.toContinuousLinearMap.comp
    ((modeRadialHeatDerivative ℓ hℓ ht).comp cylinderSeparationUnitary.symm.toLinearIsometry.toContinuousLinearMap)

theorem cylinderRadialHeatDerivative_coefficient (u : CylinderL2) (n : ℤ) :
    cylinderCoefficientL2 n (cylinderRadialHeatDerivative ℓ hℓ ht u) =
      radialModeHeatFreeDerivative ℓ hℓ n ht (cylinderCoefficientL2 n u) := by
  rw [← cylinderSeparationUnitary_symm_apply]
  change cylinderSeparationUnitary.symm
    (cylinderSeparationUnitary (modeRadialHeatDerivative ℓ hℓ ht (cylinderSeparationUnitary.symm u))) n = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  change radialModeHeatFreeDerivative ℓ hℓ n ht (cylinderSeparationUnitary.symm u n) = _
  rw [cylinderSeparationUnitary_symm_apply]

theorem cylinderRadialHeatDerivative_original_graph (u : CylinderL2) (n : ℤ) :
    (cylinderCoefficientL2 n (cylinderHeatPositiveTime ℓ hℓ t u),
      cylinderCoefficientL2 n (cylinderRadialHeatDerivative ℓ hℓ ht u)) ∈ (closedFactor ℓ 0 hℓ).graph := by
  rw [cylinderHeat_coefficient ℓ hℓ ht,cylinderRadialHeatDerivative_coefficient]
  exact radialModeHeatFreeDerivative_graph ℓ hℓ n ht (cylinderCoefficientL2 n u)

theorem cylinderRadialHeatDerivative_norm (u : CylinderL2) :
    ‖cylinderRadialHeatDerivative ℓ hℓ ht u‖ ≤ Real.sqrt (Real.exp (-1) / t + 1 / 2) * ‖u‖ := by
  change ‖cylinderSeparationUnitary (modeRadialHeatDerivative ℓ hℓ ht (cylinderSeparationUnitary.symm u))‖ ≤ _
  rw [cylinderSeparationUnitary.norm_map]
  have hh := modeRadialHeatDerivativeLinear_norm ℓ hℓ ht (cylinderSeparationUnitary.symm u)
  simpa only [cylinderSeparationUnitary.symm.norm_map] using hh

theorem cylinderRadialHeatDerivative_opNorm :
    ‖cylinderRadialHeatDerivative ℓ hℓ ht‖ ≤ Real.sqrt (Real.exp (-1) / t + 1 / 2) :=
  (cylinderRadialHeatDerivative ℓ hℓ ht).opNorm_le_bound (Real.sqrt_nonneg _) (cylinderRadialHeatDerivative_norm ℓ hℓ ht)

end ArithCoh.Jorgenson.Degeneration.Spin
