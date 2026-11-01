module
public import RequestProject.Jorgenson.Degeneration.SpinRadialResidualEnvelope
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Produced finite subdivisions into the genuine local spin-kernel interval -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialKernelPatchCount (ℓ k t : ℝ) : ℕ :=
  Nat.ceil (t / spinRadialResidualTime ℓ k) + 1

def radialKernelPatchStep (ℓ k t : ℝ) : ℝ :=
  t / (radialKernelPatchCount ℓ k t : ℝ)

theorem radialKernelPatchCount_pos (ℓ k t : ℝ) : 0 < radialKernelPatchCount ℓ k t := by
  exact Nat.succ_pos _

theorem radialKernelPatchCount_real_pos (ℓ k t : ℝ) : 0 < (radialKernelPatchCount ℓ k t : ℝ) := by
  exact_mod_cast radialKernelPatchCount_pos ℓ k t

theorem radialKernelPatchStep_pos (ℓ k : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < radialKernelPatchStep ℓ k t :=
  div_pos ht (radialKernelPatchCount_real_pos ℓ k t)

theorem radialKernelPatchStep_lt (ℓ k : ℝ) (t : ℝ) :
    radialKernelPatchStep ℓ k t < spinRadialResidualTime ℓ k := by
  have hT := spinRadialResidualTime_pos ℓ k
  have hn := radialKernelPatchCount_real_pos ℓ k t
  have hc := Nat.le_ceil (t / spinRadialResidualTime ℓ k)
  have hratio : t / spinRadialResidualTime ℓ k < (radialKernelPatchCount ℓ k t : ℝ) := by
    simp only [radialKernelPatchCount, Nat.cast_add, Nat.cast_one]
    linarith
  apply (div_lt_iff₀ hn).mpr
  simpa only [mul_comm] using (div_lt_iff₀ hT).mp hratio

theorem radialKernelPatchStep_total (ℓ k t : ℝ) :
    (radialKernelPatchCount ℓ k t : ℝ) * radialKernelPatchStep ℓ k t = t := by
  have hn := (radialKernelPatchCount_real_pos ℓ k t).ne'
  unfold radialKernelPatchStep
  field_simp

end ArithCoh.Jorgenson.Degeneration.Spin
