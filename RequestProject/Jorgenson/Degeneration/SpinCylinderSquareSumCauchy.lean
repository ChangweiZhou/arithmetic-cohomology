module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderCutoffDerivativeEnergy

/-! Hölder for actual square-summable Hilbert vectors, used for native heat energy sums. -/
@[expose] public noncomputable section
open scoped ENNReal
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinderSquareSum_norm_product {ι : Type*} (f g : ι → CylinderL2)
    (hf : Summable (fun i => ‖f i‖ ^ 2)) (hg : Summable (fun i => ‖g i‖ ^ 2)) :
    Summable (fun i => ‖f i‖ * ‖g i‖) ∧
      (∑' i, ‖f i‖ * ‖g i‖) ≤
        Real.sqrt (∑' i, ‖f i‖ ^ 2) * Real.sqrt (∑' i, ‖g i‖ ^ 2) := by
  have hfm : Memℓp f 2 := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hf)
  have hgm : Memℓp g 2 := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hg)
  let F : lp (fun _ : ι => CylinderL2) 2 := ⟨f,hfm⟩
  let G : lp (fun _ : ι => CylinderL2) 2 := ⟨g,hgm⟩
  have hF := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) F
  have hG := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) G
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hF hG
  have hFN : Real.sqrt (∑' i, ‖f i‖ ^ 2) = ‖F‖ := by
    rw [← hF,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hGN : Real.sqrt (∑' i, ‖g i‖ ^ 2) = ‖G‖ := by
    rw [← hG,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  rw [hFN,hGN]
  exact lp.tsum_mul_le_mul_norm (p := 2) (q := 2)
    (by simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two) F G

end ArithCoh.Jorgenson.Degeneration.Spin
