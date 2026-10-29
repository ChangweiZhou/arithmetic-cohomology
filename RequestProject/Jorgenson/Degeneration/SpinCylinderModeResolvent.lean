module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderReconstruction
public import RequestProject.Jorgenson.Degeneration.SpinRadialWeakResolvent

/-! # The actual spin radial resolvents on the full cylinder mode space -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace ENNReal

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

abbrev CylinderModeL2 := lp (fun _ : ℤ => RadialL2) 2

/-- The actual radial weak resolvent at the spin half-mode frequency. -/
def spinModeResolvent (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) : RadialL2 →L[ℂ] RadialL2 :=
  weakResolvent ℓ (frequency n (1 / 2)) hℓ

theorem spinModeResolvent_norm_le (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) (f : RadialL2) :
    ‖spinModeResolvent ℓ hℓ n f‖ ≤ ‖f‖ :=
  weakResolvent_norm_le ℓ (frequency n (1 / 2)) hℓ f

theorem modeResolvent_memℓp (ℓ : ℝ) (hℓ : ℓ ≠ 0) (f : CylinderModeL2) :
    Memℓp (fun n => spinModeResolvent ℓ hℓ n (f n)) 2 := by
  apply memℓp_gen
  have hf := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  apply Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (norm_nonneg _) _) _ hf
  intro n
  exact Real.rpow_le_rpow (norm_nonneg _) (spinModeResolvent_norm_le ℓ hℓ n (f n))
    (by norm_num)

/-- The bounded diagonal resolvent, constructed on all square-summable actual modes. -/
def modeResolventLinear (ℓ : ℝ) (hℓ : ℓ ≠ 0) : CylinderModeL2 →ₗ[ℂ] CylinderModeL2 where
  toFun f := ⟨fun n => spinModeResolvent ℓ hℓ n (f n), modeResolvent_memℓp ℓ hℓ f⟩
  map_add' f g := by
    apply lp.ext
    funext n
    exact (spinModeResolvent ℓ hℓ n).map_add (f n) (g n)
  map_smul' c f := by
    apply lp.ext
    funext n
    exact (spinModeResolvent ℓ hℓ n).map_smul c (f n)

theorem modeResolventLinear_apply (ℓ : ℝ) (hℓ : ℓ ≠ 0) (f : CylinderModeL2) (n : ℤ) :
    modeResolventLinear ℓ hℓ f n = spinModeResolvent ℓ hℓ n (f n) := rfl

theorem modeResolventLinear_norm_le (ℓ : ℝ) (hℓ : ℓ ≠ 0) (f : CylinderModeL2) :
    ‖modeResolventLinear ℓ hℓ f‖ ≤ ‖f‖ := by
  apply lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg f)
  rw [lp.norm_rpow_eq_tsum (by norm_num)]
  apply Summable.tsum_le_tsum
  · intro n
    exact Real.rpow_le_rpow (norm_nonneg _) (spinModeResolvent_norm_le ℓ hℓ n (f n))
      (by norm_num)
  · exact (lp.memℓp (modeResolventLinear ℓ hℓ f)).summable (by norm_num)
  · exact (lp.memℓp f).summable (by norm_num)

/-- Uniformly contractive full-mode resolvent; no mode cutoff is imposed. -/
def modeResolvent (ℓ : ℝ) (hℓ : ℓ ≠ 0) : CylinderModeL2 →L[ℂ] CylinderModeL2 :=
  (modeResolventLinear ℓ hℓ).mkContinuous 1 (fun f => by
    simpa only [one_mul] using modeResolventLinear_norm_le ℓ hℓ f)

theorem modeResolvent_apply (ℓ : ℝ) (hℓ : ℓ ≠ 0) (f : CylinderModeL2) (n : ℤ) :
    modeResolvent ℓ hℓ f n = spinModeResolvent ℓ hℓ n (f n) := rfl

end ArithCoh.Jorgenson.Degeneration.Spin
