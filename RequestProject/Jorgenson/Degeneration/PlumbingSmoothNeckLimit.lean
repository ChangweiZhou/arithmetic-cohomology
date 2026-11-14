module

public import RequestProject.Jorgenson.Degeneration.PlumbingSmoothCuspModel

/-! # Joint smooth extension of the actual neck density at the limiting cusp -/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

def regularNeckDensity (a : ℝ) (z : ℂ) : ℝ :=
  regularCollarLam a (Real.log ‖z‖) ^ 2 / ‖z‖ ^ 2

theorem regularNeckDensity_zero (z : ℂ) : regularNeckDensity 0 z = cuspDensity z := by
  rw [regularNeckDensity, regularCollarLam_zero]
  unfold cuspDensity
  ring

theorem neckModelDensity_eq_regular (τ : Parameter) {z : ℂ}
    (hz : z ≠ 0) (hz1 : ‖z‖ < 1) :
    neckModelDensity τ z = regularNeckDensity (Real.pi / τ.logLength) z := by
  unfold neckModelDensity modelDensity regularNeckDensity
  rw [collarLam_eq_regular (div_ne_zero Real.pi_ne_zero τ.logLength_pos.ne')
    (Real.log_neg (norm_pos_iff.mpr hz) hz1).ne]

/-- This smoothness is joint in the actual parameter scale and original complex coordinate. -/
theorem regularNeckDensity_joint_contDiffAt {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => regularNeckDensity p.1 p.2) (0, z) := by
  have hn : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => ‖p.2‖) (0, z) :=
    contDiffAt_snd.norm ℂ hz
  have hl := hn.log (norm_ne_zero_iff.mpr hz)
  have hp := contDiffAt_fst.prodMk hl
  exact ((regularCollarDensity_joint_contDiffAt
    (Real.log_neg (norm_pos_iff.mpr hz) hz1).ne).comp (0, z) hp).div (hn.pow 2)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))

/-- Every full joint differential has its genuine cusp limit at each fixed coordinate point. -/
theorem regularNeckDensity_iteratedFDeriv_tendsto {α : Type*} {F : Filter α}
    {a : α → ℝ} (ha : Tendsto a F (𝓝 0)) {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1) (n : ℕ) :
    Tendsto (fun t => iteratedFDeriv ℝ n
      (fun p : ℝ × ℂ => regularNeckDensity p.1 p.2) (a t, z)) F
      (𝓝 (iteratedFDeriv ℝ n (fun p : ℝ × ℂ => regularNeckDensity p.1 p.2) (0, z))) := by
  exact ((regularNeckDensity_joint_contDiffAt hz hz1).continuousAt_iteratedFDeriv
    (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).tendsto.comp (ha.prodMk_nhds tendsto_const_nhds)

end ArithCoh.Jorgenson.Degeneration.Plumbing
