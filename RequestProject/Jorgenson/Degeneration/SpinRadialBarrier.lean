module

public import RequestProject.Jorgenson.Degeneration.SpinRadialEnergy

/-! # Uniform spin-mode barriers on bounded Fermi windows

Completing the square controls the signed spin potential by k²/(2f²)−1/2.
For half-integral modes, k²≥π². This gives an explicit growing collar barrier
as the circumference shrinks, without confusing it with the scalar potential.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

theorem radialPotential_square_remainder {ℓ : ℝ} (hℓ : ℓ ≠ 0) (k r : ℝ) :
    radialPotential ℓ k r - (k ^ 2 / (2 * warp ℓ r ^ 2) - 1 / 2) =
      ((k - ℓ * Real.sinh r) ^ 2 + ℓ ^ 2) / (2 * warp ℓ r ^ 2) := by
  have hf : warp ℓ r ≠ 0 := mul_ne_zero hℓ (Real.cosh_pos r).ne'
  unfold radialPotential
  field_simp
  unfold warp
  nlinarith [cosh_sq_sub_sinh_sq r]

theorem radialPotential_lower {ℓ : ℝ} (hℓ : ℓ ≠ 0) (k r : ℝ) :
    k ^ 2 / (2 * warp ℓ r ^ 2) - 1 / 2 ≤ radialPotential ℓ k r := by
  have h : 0 ≤ ((k - ℓ * Real.sinh r) ^ 2 + ℓ ^ 2) / (2 * warp ℓ r ^ 2) :=
    div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
  rw [← radialPotential_square_remainder hℓ k r] at h
  linarith

/-- A half-mode lower barrier, uniform for |r|≤R. -/
theorem half_mode_potential_window {ℓ : ℝ} (hℓ : ℓ ≠ 0) (R r : ℝ) (n : ℤ)
    (hr : |r| ≤ R) :
    Real.pi ^ 2 / (2 * warp ℓ R ^ 2) - 1 / 2 ≤
      radialPotential ℓ (frequency n (1 / 2)) r := by
  have hc : Real.cosh r ≤ Real.cosh R :=
    Real.cosh_le_cosh.mpr (hr.trans (le_abs_self R))
  have hwarp : warp ℓ r ^ 2 ≤ warp ℓ R ^ 2 := by
    unfold warp
    rw [mul_pow, mul_pow]
    gcongr
  calc
    _ ≤ frequency n (1 / 2) ^ 2 / (2 * warp ℓ r ^ 2) - 1 / 2 := by
      have hd : 0 < 2 * warp ℓ r ^ 2 :=
        mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero hℓ (Real.cosh_pos r).ne'))
      exact sub_le_sub_right (div_le_div₀ (sq_nonneg _) (half_frequency_sq n) hd
        (mul_le_mul_of_nonneg_left hwarp (by norm_num))) _
    _ ≤ _ := radialPotential_lower hℓ _ r

/-- Explicit half-mode Dirichlet form bound on a bounded Fermi window. -/
theorem half_mode_dirichlet_barrier {ℓ : ℝ} (hℓ : ℓ ≠ 0) (R : ℝ) (n : ℤ)
    (hR : 0 ≤ R) (v v₁ : ℝ → ℝ) (hv : ∀ r, HasDerivAt v (v₁ r) r)
    (hv₁ : Continuous v₁) (hp : v (-R) = 0) (hq : v R = 0) :
    (Real.pi ^ 2 / (2 * warp ℓ R ^ 2) - 1 / 2) * (∫ r in (-R)..R, v r ^ 2) ≤
      ∫ r in (-R)..R, radialFactor ℓ (frequency n (1 / 2)) v r ^ 2 := by
  let k := frequency n (1 / 2)
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun r => (hv r).continuousAt
  have hfactor : Continuous (radialFactor ℓ k v) := by
    have he : radialFactor ℓ k v = fun r => v₁ r - superpotential ℓ k r * v r := by
      funext r
      rw [radialFactor, (hv r).deriv]
    rw [he]
    exact hv₁.sub ((superpotential_continuous hℓ k).mul hvc)
  have hD := radialFluxD_continuous hℓ k v v₁ hvc hv₁
  have hE : Continuous (fun r => v₁ r ^ 2 + radialPotential ℓ k r * v r ^ 2) :=
    ((hfactor.pow 2).add hD).congr (fun r => (radialEnergy_identity ℓ k v v₁ hv r).symm)
  have he := radialEnergy_integral hℓ k (-R) R v v₁ hv hv₁
  simp only [radialFlux, hp, hq, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_self, add_zero] at he
  change _ ≤ ∫ r in (-R)..R, radialFactor ℓ k v r ^ 2
  rw [← he, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith)
    ((continuous_const.mul (hvc.pow 2)).intervalIntegrable (-R) R) (hE.intervalIntegrable (-R) R)
  intro r hr
  have hb := half_mode_potential_window hℓ R r n (abs_le.mpr hr)
  change (Real.pi ^ 2 / (2 * warp ℓ R ^ 2) - 1 / 2) * v r ^ 2 ≤
    v₁ r ^ 2 + radialPotential ℓ (frequency n (1 / 2)) r * v r ^ 2
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (v r)), sq_nonneg (v₁ r)]

end ArithCoh.Jorgenson.Degeneration.Spin
