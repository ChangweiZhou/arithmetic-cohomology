module

public import RequestProject.Jorgenson.Degeneration.CylinderRadialOperator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dirichlet energy of separated cylinder modes

The actual weighted energy is conjugated to the Schrödinger energy plus an
explicit boundary term. For Dirichlet boundary values the boundary term
vanishes. This proves a 1/4 lower bound on every finite radial interval,
uniformly in the circumference and mode. This is a quadratic-form estimate,
not yet a spectral or heat-kernel theorem on a completed spinor bundle.
-/

@[expose] public noncomputable section

open intervalIntegral

namespace ArithCoh.Jorgenson.Degeneration.Cylinder

/-- Radial energy density with respect to cosh(r) dr. The constant ℓ in the
full volume form cancels in the Rayleigh quotient. -/
def modeEnergy (ℓ k : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.cosh r * (deriv u r ^ 2 + (k / (ℓ * Real.cosh r)) ^ 2 * u r ^ 2)

/-- Boundary flux introduced by half-density conjugation. -/
def boundaryFlux (v : ℝ → ℝ) (r : ℝ) : ℝ := drift r * v r ^ 2 / 2

/-- Derivative of the boundary flux. -/
def boundaryFluxD (v v₁ : ℝ → ℝ) (r : ℝ) : ℝ :=
  v r ^ 2 / (2 * Real.cosh r ^ 2) + drift r * v r * v₁ r

theorem boundaryFlux_deriv (v v₁ : ℝ → ℝ)
    (hv : ∀ r, HasDerivAt v (v₁ r) r) (r : ℝ) :
    HasDerivAt (boundaryFlux v) (boundaryFluxD v v₁ r) r := by
  convert ((drift_deriv r).mul ((hv r).pow 2)).div_const 2 using 1
  simp only [boundaryFluxD, Pi.pow_apply]
  ring

/-- Pointwise integration-by-parts identity with the actual first derivative. -/
theorem modeEnergy_conjugation (ℓ k : ℝ) (v v₁ : ℝ → ℝ)
    (hv : ∀ r, HasDerivAt v (v₁ r) r) (r : ℝ) :
    modeEnergy ℓ k (fun s => densityWeight s * v s) r =
      v₁ r ^ 2 + potential ℓ k r * v r ^ 2 - boundaryFluxD v v₁ r := by
  have hn (a : ℝ) : Real.cosh r * (densityWeight r * a) ^ 2 = a ^ 2 := by
    calc
      _ = (densityWeight r ^ 2 * Real.cosh r) * a ^ 2 := by ring
      _ = a ^ 2 := by rw [densityWeight_isometry]; ring
  have hd := ((densityWeight_deriv r).mul (hv r)).deriv
  change deriv (fun s => densityWeight s * v s) r = _ at hd
  have he : modeEnergy ℓ k (fun s => densityWeight s * v s) r =
      (v₁ r - drift r / 2 * v r) ^ 2 + (k / (ℓ * Real.cosh r)) ^ 2 * v r ^ 2 := by
    unfold modeEnergy
    rw [hd]
    calc
      _ = Real.cosh r * (densityWeight r * (v₁ r - drift r / 2 * v r)) ^ 2 +
          (k / (ℓ * Real.cosh r)) ^ 2 * (Real.cosh r * (densityWeight r * v r) ^ 2) := by
        ring
      _ = _ := by rw [hn, hn]
  rw [he]
  unfold potential boundaryFluxD
  rw [div_mul_eq_div_div, div_pow]
  linear_combination v r ^ 2 / 4 * drift_sq r

theorem drift_continuous : Continuous drift :=
  Real.continuous_sinh.div Real.continuous_cosh (fun r => (Real.cosh_pos r).ne')

theorem potential_continuous (ℓ k : ℝ) : Continuous (potential ℓ k) := by
  unfold potential
  exact continuous_const.add (continuous_const.div (Real.continuous_cosh.pow 2)
    (fun r => pow_ne_zero _ (Real.cosh_pos r).ne'))

theorem boundaryFluxD_continuous (v v₁ : ℝ → ℝ)
    (hv : Continuous v) (hv₁ : Continuous v₁) : Continuous (boundaryFluxD v v₁) := by
  unfold boundaryFluxD
  exact ((hv.pow 2).div (continuous_const.mul (Real.continuous_cosh.pow 2))
    (fun r => mul_ne_zero (by norm_num) (pow_ne_zero _ (Real.cosh_pos r).ne'))).add
      (((drift_continuous.mul hv).mul hv₁))

/-- Integrated energy identity, retaining both endpoint fluxes. -/
theorem modeEnergy_integral (ℓ k a b : ℝ) (v v₁ : ℝ → ℝ)
    (hv : ∀ r, HasDerivAt v (v₁ r) r) (hv₁ : Continuous v₁) :
    (∫ r in a..b, modeEnergy ℓ k (fun s => densityWeight s * v s) r) =
      (∫ r in a..b, v₁ r ^ 2 + potential ℓ k r * v r ^ 2) -
        (boundaryFlux v b - boundaryFlux v a) := by
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun r => (hv r).continuousAt
  have hE : Continuous (fun r => v₁ r ^ 2 + potential ℓ k r * v r ^ 2) :=
    (hv₁.pow 2).add ((potential_continuous ℓ k).mul (hvc.pow 2))
  have hB := boundaryFluxD_continuous v v₁ hvc hv₁
  have heq : (fun r => modeEnergy ℓ k (fun s => densityWeight s * v s) r) =
      fun r => (v₁ r ^ 2 + potential ℓ k r * v r ^ 2) - boundaryFluxD v v₁ r :=
    funext fun r => modeEnergy_conjugation ℓ k v v₁ hv r
  rw [heq, integral_sub (hE.intervalIntegrable a b) (hB.intervalIntegrable a b),
    integral_eq_sub_of_hasDerivAt (fun r _ => boundaryFlux_deriv v v₁ hv r) (hB.intervalIntegrable a b)]

/-- Dirichlet energy lower bound from a pointwise potential bound. -/
theorem dirichlet_energy_ge (ℓ k a b m : ℝ) (hab : a ≤ b)
    (v v₁ : ℝ → ℝ) (hv : ∀ r, HasDerivAt v (v₁ r) r)
    (hv₁ : Continuous v₁) (ha : v a = 0) (hb : v b = 0)
    (hV : ∀ r ∈ Set.Icc a b, m ≤ potential ℓ k r) :
    m * (∫ r in a..b, v r ^ 2) ≤
      ∫ r in a..b, modeEnergy ℓ k (fun s => densityWeight s * v s) r := by
  rw [modeEnergy_integral ℓ k a b v v₁ hv hv₁]
  simp only [boundaryFlux, ha, hb, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div,
    sub_self, sub_zero]
  rw [← integral_const_mul]
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun r => (hv r).continuousAt
  apply integral_mono_on hab
    ((continuous_const.mul (hvc.pow 2)).intervalIntegrable a b)
    (((hv₁.pow 2).add ((potential_continuous ℓ k).mul (hvc.pow 2))).intervalIntegrable a b)
  intro r hr
  change m * v r ^ 2 ≤ v₁ r ^ 2 + potential ℓ k r * v r ^ 2
  nlinarith [mul_le_mul_of_nonneg_right (hV r hr) (sq_nonneg (v r)),
    sq_nonneg (v₁ r)]

/-- Dirichlet quadratic-form lower bound, uniform in ℓ, k, and the interval. -/
theorem dirichlet_energy_ge_quarter (ℓ k a b : ℝ) (hab : a ≤ b)
    (v v₁ : ℝ → ℝ) (hv : ∀ r, HasDerivAt v (v₁ r) r)
    (hv₁ : Continuous v₁) (ha : v a = 0) (hb : v b = 0) :
    (1 / 4 : ℝ) * (∫ r in a..b, v r ^ 2) ≤
      ∫ r in a..b, modeEnergy ℓ k (fun s => densityWeight s * v s) r :=
  dirichlet_energy_ge ℓ k a b (1 / 4) hab v v₁ hv hv₁ ha hb
    (fun r _ => potential_ge_quarter ℓ k r)

/-- Explicit shrinking-circumference barrier for half modes on [-R,R]. -/
theorem half_mode_dirichlet_energy (ℓ R : ℝ) (n : ℤ) (hR : 0 ≤ R)
    (v v₁ : ℝ → ℝ) (hv : ∀ r, HasDerivAt v (v₁ r) r)
    (hv₁ : Continuous v₁) (ha : v (-R) = 0) (hb : v R = 0) :
    (1 / 4 + (1 / 4 + (Real.pi / ℓ) ^ 2) / Real.cosh R ^ 2) *
      (∫ r in (-R)..R, v r ^ 2) ≤
        ∫ r in (-R)..R, modeEnergy ℓ (frequency n (1 / 2))
          (fun s => densityWeight s * v s) r := by
  apply dirichlet_energy_ge ℓ (frequency n (1 / 2)) (-R) R _ (by linarith)
    v v₁ hv hv₁ ha hb
  intro r hr
  exact half_mode_window ℓ R r n (abs_le.mpr hr)

end ArithCoh.Jorgenson.Degeneration.Cylinder
