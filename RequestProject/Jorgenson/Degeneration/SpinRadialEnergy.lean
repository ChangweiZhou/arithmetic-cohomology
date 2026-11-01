module

public import RequestProject.Jorgenson.Degeneration.SpinRadialOperator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integrated energy of the derived spin radial expression

The actual factor from the collar Dolbeault energy gives a boundary-flux
identity. With Dirichlet endpoint values it proves that the separated spin
Schrödinger quadratic form is nonnegative, despite its signed potential.
This is an interval quadratic form, not a claim about a completed operator.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder intervalIntegral

def radialFlux (ℓ k : ℝ) (v : ℝ → ℝ) (r : ℝ) : ℝ :=
  superpotential ℓ k r * v r ^ 2

def radialFluxD (ℓ k : ℝ) (v v₁ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (-(k * (ℓ * Real.sinh r)) / warp ℓ r ^ 2) * v r ^ 2 +
    2 * superpotential ℓ k r * v r * v₁ r

theorem radialFlux_deriv {ℓ : ℝ} (hℓ : ℓ ≠ 0) (k : ℝ) (v v₁ : ℝ → ℝ)
    (hv : ∀ r, HasDerivAt v (v₁ r) r) (r : ℝ) :
    HasDerivAt (radialFlux ℓ k v) (radialFluxD ℓ k v v₁ r) r := by
  convert (superpotential_deriv hℓ k r).mul ((hv r).pow 2) using 1
  simp only [radialFluxD, Pi.pow_apply]
  ring

/-- The exact boundary-flux identity for the actual spin radial expression. -/
theorem radialEnergy_identity (ℓ k : ℝ) (v v₁ : ℝ → ℝ)
    (hv : ∀ r, HasDerivAt v (v₁ r) r) (r : ℝ) :
    v₁ r ^ 2 + radialPotential ℓ k r * v r ^ 2 =
      radialFactor ℓ k v r ^ 2 + radialFluxD ℓ k v v₁ r := by
  rw [radialFactor, (hv r).deriv]
  unfold radialPotential radialFluxD superpotential
  ring

theorem superpotential_continuous {ℓ : ℝ} (hℓ : ℓ ≠ 0) (k : ℝ) :
    Continuous (superpotential ℓ k) :=
  continuous_const.div (continuous_const.mul Real.continuous_cosh)
    (fun r => mul_ne_zero hℓ (Real.cosh_pos r).ne')

theorem radialFluxD_continuous {ℓ : ℝ} (hℓ : ℓ ≠ 0) (k : ℝ) (v v₁ : ℝ → ℝ)
    (hv : Continuous v) (hv₁ : Continuous v₁) : Continuous (radialFluxD ℓ k v v₁) := by
  have hf : Continuous (warp ℓ) := continuous_const.mul Real.continuous_cosh
  have hn : ∀ r, warp ℓ r ^ 2 ≠ 0 :=
    fun r => pow_ne_zero _ (mul_ne_zero hℓ (Real.cosh_pos r).ne')
  have hD : Continuous (fun r => -(k * (ℓ * Real.sinh r)) / warp ℓ r ^ 2) :=
    (continuous_const.mul (continuous_const.mul Real.continuous_sinh)).neg.div (hf.pow 2) hn
  exact (hD.mul (hv.pow 2)).add
    (((continuous_const.mul (superpotential_continuous hℓ k)).mul hv).mul hv₁)

/-- Integrated identity with the endpoint flux retained. -/
theorem radialEnergy_integral {ℓ : ℝ} (hℓ : ℓ ≠ 0) (k p q : ℝ)
    (v v₁ : ℝ → ℝ) (hv : ∀ r, HasDerivAt v (v₁ r) r) (hv₁ : Continuous v₁) :
    (∫ r in p..q, v₁ r ^ 2 + radialPotential ℓ k r * v r ^ 2) =
      (∫ r in p..q, radialFactor ℓ k v r ^ 2) + (radialFlux ℓ k v q - radialFlux ℓ k v p) := by
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun r => (hv r).continuousAt
  have hfactor : Continuous (radialFactor ℓ k v) := by
    have he : radialFactor ℓ k v = fun r => v₁ r - superpotential ℓ k r * v r := by
      funext r
      rw [radialFactor, (hv r).deriv]
    rw [he]
    exact hv₁.sub ((superpotential_continuous hℓ k).mul hvc)
  have hD := radialFluxD_continuous hℓ k v v₁ hvc hv₁
  have heq : (fun r => v₁ r ^ 2 + radialPotential ℓ k r * v r ^ 2) =
      fun r => radialFactor ℓ k v r ^ 2 + radialFluxD ℓ k v v₁ r :=
    funext fun r => radialEnergy_identity ℓ k v v₁ hv r
  rw [heq, integral_add ((hfactor.pow 2).intervalIntegrable p q) (hD.intervalIntegrable p q),
    integral_eq_sub_of_hasDerivAt (fun r _ => radialFlux_deriv hℓ k v v₁ hv r)
      (hD.intervalIntegrable p q)]

/-- Uniform Dirichlet quadratic-form lower bound for the derived spin operator. -/
theorem radialEnergy_dirichlet_nonneg {ℓ : ℝ} (hℓ : ℓ ≠ 0) (k p q : ℝ) (hpq : p ≤ q)
    (v v₁ : ℝ → ℝ) (hv : ∀ r, HasDerivAt v (v₁ r) r) (hv₁ : Continuous v₁)
    (hp : v p = 0) (hq : v q = 0) :
    0 ≤ ∫ r in p..q, v₁ r ^ 2 + radialPotential ℓ k r * v r ^ 2 := by
  rw [radialEnergy_integral hℓ k p q v v₁ hv hv₁]
  simp only [radialFlux, hp, hq, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_self, add_zero]
  exact integral_nonneg_of_forall hpq (fun r => sq_nonneg _)

end ArithCoh.Jorgenson.Degeneration.Spin
