module

public import RequestProject.Jorgenson.ForwardKroneckerRowExpressionCore
public import RequestProject.Jorgenson.ForwardKroneckerGammaFactor
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Actual zeta/Gamma pole term in the square Epstein decomposition

The row continuum factor is the genuine Gamma quotient
  R(s) = 2*sqrt(pi)*Gamma(s-1/2)/Gamma(s)
with R(1)=2*pi and R'(1)=-4*pi*log 2.

This module combines those actual derivatives with Mathlib's genuine
Riemann-zeta Laurent constant at 1. The resulting limit is:
  R(s)*zeta(2s-1)-pi/(s-1) -> 2*pi*EulerGamma-2*pi*log 2.

No free Laurent coefficient, zeta derivative, Epstein continuation or
eta constant is supplied. The missing global attachment is the original
square Epstein-lattice decomposition into this pole term plus the
renormalized real rows, not the value of this genuine pole factor.

Uncompiled source-level proof candidate; no Lean/CI run.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardKronecker

/-- The map s -> 2s-1 preserves the one-sided limit at s=1. -/
theorem kronecker_double_arg_tendsto_one :
    Tendsto (fun s : ℝ => 2 * s - 1)
      (𝓝[>] (1 : ℝ)) (𝓝[>] (1 : ℝ)) := by
  have hc : Tendsto (fun s : ℝ => 2 * s - 1)
      (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    have h : ContinuousAt (fun s : ℝ => 2 * s - 1) 1 := by fun_prop
    convert h.tendsto.mono_left nhdsWithin_le_nhds using 1 <;> ring
  have he : ∀ᶠ s in 𝓝[>] (1 : ℝ), 2 * s - 1 ∈ Ioi (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    change (1 : ℝ) < s at hs
    change (1 : ℝ) < 2 * s - 1
    linarith
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc he

/-- Mathlib's actual Laurent constant for zeta, composed with the
original Epstein row's argument 2s-1. -/
theorem kronecker_real_zeta_regular_tendsto :
    Tendsto
      (fun s : ℝ =>
        riemannZeta ((2 * s - 1 : ℝ) : ℂ) -
          1 / (((2 * s - 1 : ℝ) : ℂ) - 1))
      (𝓝[>] (1 : ℝ))
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
  exact ZetaAsymptotics.tendsto_riemannZeta_sub_one_div_nhds_right.comp
    kronecker_double_arg_tendsto_one

/-- True (one-sided) derivative limit for the ACTUAL Gamma quotient.
The quotient by s-1 is a limit of difference quotients, not a
specified numerical constant. -/
theorem kronecker_gamma_factor_slope_tendsto :
    Tendsto
      (fun s : ℝ => (rowGammaFactor s - rowGammaFactor 1) / (s - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 (-4 * Real.pi * Real.log 2)) := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp
    rowGammaFactor_hasDerivAt_one).2
  have he : slope rowGammaFactor 1 =
      (fun s : ℝ => (rowGammaFactor s - rowGammaFactor 1) / (s - 1)) := by
    funext s
    exact slope_def_field rowGammaFactor 1 s
  rw [he] at h
  exact h

/-- A literal cancellation of the first-order pole, valid for real s≠1.
It does not presume that either factor has a separately assigned value
at its pole. -/
theorem originalKroneckerZetaPoleTerm_subtraction (s : ℝ)
    (hs : s ≠ 1) :
    originalKroneckerZetaPoleTerm s -
      (Real.pi : ℂ) / ((s : ℂ) - 1) =
      (rowGammaFactor s : ℂ) *
        (riemannZeta ((2 * s - 1 : ℝ) : ℂ) -
          1 / (((2 * s - 1 : ℝ) : ℂ) - 1)) +
      (((rowGammaFactor s - rowGammaFactor 1) / (s - 1) / 2 : ℝ) : ℂ) := by
  have hd : ((s : ℂ) - 1) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr hs : s - (1 : ℝ) ≠ 0)
  have htwo : (((2 * s - 1 : ℝ) : ℂ) - 1) = 2 * ((s : ℂ) - 1) := by
    push_cast
    ring
  unfold originalKroneckerZetaPoleTerm
  rw [rowGammaFactor_one]
  rw [htwo]
  push_cast
  field_simp [hd]
  ring

/-- The ACTUAL Riemann-zeta/Gamma contribution to the Kronecker
finite part. The constant -2*pi*log 2 is a derivative of the actual
Gamma quotient, not a postulated normalization. -/
theorem originalKroneckerZetaPoleTerm_finitePart :
    Tendsto
      (fun s : ℝ => originalKroneckerZetaPoleTerm s -
        (Real.pi : ℂ) / ((s : ℂ) - 1))
      (𝓝[>] (1 : ℝ))
      (𝓝 ((2 * Real.pi * Real.eulerMascheroniConstant -
        2 * Real.pi * Real.log 2 : ℝ) : ℂ)) := by
  have hR : Tendsto (fun s : ℝ => (rowGammaFactor s : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (2 * Real.pi : ℂ)) := by
    have h := rowGammaFactor_hasDerivAt_one.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : (𝓝[>] (1 : ℝ)) ≤ 𝓝 (1 : ℝ))
    have h' := (Complex.continuous_ofReal.tendsto (rowGammaFactor 1)).comp h
    simpa only [rowGammaFactor_one, Complex.ofReal_mul, Complex.ofReal_ofNat] using h'
  have hz := kronecker_real_zeta_regular_tendsto
  have hdiff : Tendsto
      (fun s : ℝ =>
        (((rowGammaFactor s - rowGammaFactor 1) / (s - 1) / 2 : ℝ) : ℂ))
      (𝓝[>] (1 : ℝ))
      (𝓝 ((-2 * Real.pi * Real.log 2 : ℝ) : ℂ)) := by
    have h := (kronecker_gamma_factor_slope_tendsto.div_const 2)
    have hh := (Complex.continuous_ofReal.tendsto (-4 * Real.pi * Real.log 2 / 2)).comp h
    convert hh using 1 <;> push_cast <;> ring
  have htotal := (hR.mul hz).add hdiff
  have hident : ∀ᶠ s in 𝓝[>] (1 : ℝ),
      (rowGammaFactor s : ℂ) *
        (riemannZeta ((2 * s - 1 : ℝ) : ℂ) -
          1 / (((2 * s - 1 : ℝ) : ℂ) - 1)) +
        (((rowGammaFactor s - rowGammaFactor 1) / (s - 1) / 2 : ℝ) : ℂ) =
      originalKroneckerZetaPoleTerm s -
        (Real.pi : ℂ) / ((s : ℂ) - 1) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (originalKroneckerZetaPoleTerm_subtraction s (ne_of_gt hs)).symm
  have h := htotal.congr' hident
  convert h using 1 <;> push_cast <;> ring

end ArithCoh.Jorgenson.ForwardKronecker
