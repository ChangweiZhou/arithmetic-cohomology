module

public import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinRowExpressionCore

/- Compatibility facade: this entire module is explicitly uncompiled.
The extracted declarations are checked in the imported Core; this does not validate the remaining code. -/

public import RequestProject.Jorgenson.ForwardKroneckerZetaPoleGamma
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Genuine arbitrary-imaginary-period Gamma/Riemann-zeta Laurent constant

This evaluates the actual continuum term in the original general
elliptic Epstein row decomposition, for each b>0:

  P_b(s) = b^(1-2s) * G(s) * zeta_R(2s-1),
  G(s) = 2*sqrt(pi)*Gamma(s-1/2)/Gamma(s).

The b-dependence is essential. The genuine pole is pi/b/(s-1),
not pi/(s-1), and the finite part is

  (2*pi/b)*(EulerGamma - log 2 - log b).

The new -2*pi*log b/b contribution is derived by differentiating
b^(1-2s) at s=1, while the old source independently supplies the
Riemann-zeta pole and actual Gamma quotient derivative. There is
no free Laurent coefficient or postulated eta/Quillen value.

Uncompiled Lean proof candidate; no CI/Lake/Lean.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker


/-- The true scale function, including its derivative at one.
Differentiating b^(1-2s) produces the otherwise missing log b. -/
theorem originalKroneckerScale_hasDerivAt_one
    (b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun s : ℝ => b ^ (1 - 2*s))
      (-2 * Real.log b / b) 1 := by
  have hlinear :
      HasDerivAt (fun s : ℝ => 1 - 2*s) (-2) 1 := by
    convert (hasDerivAt_const (1 : ℝ)).sub
      ((hasDerivAt_id (1 : ℝ)).const_mul 2) using 1 <;> ring
  have hpow := hlinear.const_rpow hb
  convert hpow using 1
  · norm_num
  · rw [show (1 - 2*(1:ℝ)) = -1 by norm_num,
      Real.rpow_neg_one]
    ring

/-- Exact pole cancellation for every s!=1. This equality is
algebraic and retains the full genuine Gamma/zeta source. -/
theorem originalScaledKroneckerPoleTerm_subtraction
    (b s : ℝ) (hb : 0 < b) (hs : s ≠ 1) :
    originalScaledKroneckerPoleTerm b s -
        (((Real.pi / b : ℝ) : ℂ) / ((s : ℂ)-1)) =
      ((b ^ (1 - 2*s) : ℝ) : ℂ) *
        (originalKroneckerZetaPoleTerm s -
          (Real.pi : ℂ) / ((s : ℂ)-1)) +
        ((((b ^ (1 - 2*s) - 1/b)/(s-1) * Real.pi : ℝ)) : ℂ) := by
  have hsC : ((s : ℂ) - 1) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr hs : s - (1 : ℝ) ≠ 0)
  unfold originalScaledKroneckerPoleTerm
  push_cast
  field_simp [hsC,hb.ne']
  ring

/-- The genuine b-dependent scale derivative quotient at s=1,
not an asymptotic constant passed in as a theorem hypothesis. -/
theorem originalKroneckerScale_slope_tendsto
    (b : ℝ) (hb : 0 < b) :
    Tendsto
      (fun s : ℝ => (b ^ (1-2*s) - 1/b)/(s-1))
      (𝓝[>] (1 : ℝ))
      (𝓝 (-2 * Real.log b / b)) := by
  have hder := originalKroneckerScale_hasDerivAt_one b hb
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hder).2
  simpa only [slope_def_field, Real.rpow_neg_one,
    show (1 : ℝ) - 2*1 = -1 by norm_num] using h

/-- The actual continuum scaling factor tends to b^(-1)
with the correct original euclidean-area convention. -/
theorem originalKroneckerScale_tendsto_one
    (b : ℝ) (hb : 0 < b) :
    Tendsto (fun s : ℝ => ((b ^ (1-2*s) : ℝ) : ℂ))
      (𝓝[>] (1 : ℝ))
      (𝓝 (((1/b : ℝ) : ℂ))) := by
  have h := (originalKroneckerScale_hasDerivAt_one b hb).
    continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds :
        (𝓝[>] (1 : ℝ)) ≤ 𝓝 (1 : ℝ))
  have hc := Complex.continuous_ofReal.tendsto.comp h
  convert hc using 1 <;> simp [Real.rpow_neg_one]

/-- The ORIGINAL general-period Gamma/zeta factor has precisely
the Kronecker first-limit constant (with no theta/eta input).
The pole subtraction uses pi/b, not pi. -/
theorem originalScaledKroneckerPoleTerm_finitePart
    (b : ℝ) (hb : 0 < b) :
    Tendsto
      (fun s : ℝ =>
        originalScaledKroneckerPoleTerm b s -
          (((Real.pi / b : ℝ) : ℂ) / ((s : ℂ)-1)))
      (𝓝[>] (1 : ℝ))
      (𝓝 (((2*Real.pi/b) *
        (Real.eulerMascheroniConstant -
          Real.log 2 - Real.log b) : ℝ) : ℂ)) := by
  have hscale := originalKroneckerScale_tendsto_one b hb
  have hbase := originalKroneckerZetaPoleTerm_finitePart
  have hslope := originalKroneckerScale_slope_tendsto b hb
  have hscaled :
      Tendsto
        (fun s : ℝ =>
          (((b^(1-2*s) : ℝ) : ℂ)) *
            (originalKroneckerZetaPoleTerm s -
              (Real.pi : ℂ)/((s : ℂ)-1)))
        (𝓝[>] (1 : ℝ))
        (𝓝 (((1/b : ℝ) : ℂ) *
          ((2*Real.pi*Real.eulerMascheroniConstant -
            2*Real.pi*Real.log 2 : ℝ) : ℂ))) :=
    hscale.mul hbase
  have hderiv :
      Tendsto
        (fun s : ℝ =>
          ((((b^(1-2*s)-1/b)/(s-1) * Real.pi : ℝ)) : ℂ))
        (𝓝[>] (1 : ℝ))
        (𝓝 (((-2*Real.log b/b)*Real.pi : ℝ) : ℂ)) := by
    have h := (hslope.mul_const Real.pi)
    exact Complex.continuous_ofReal.tendsto.comp h
  have hsum := hscaled.add hderiv
  have heq :
      (fun s : ℝ =>
        originalScaledKroneckerPoleTerm b s -
          (((Real.pi / b : ℝ) : ℂ) / ((s : ℂ)-1))) =ᶠ[𝓝[>] (1 : ℝ)]
      (fun s : ℝ =>
        ((b^(1-2*s) : ℝ) : ℂ) *
          (originalKroneckerZetaPoleTerm s -
            (Real.pi : ℂ)/((s : ℂ)-1)) +
        ((((b^(1-2*s)-1/b)/(s-1)*Real.pi : ℝ)) : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact originalScaledKroneckerPoleTerm_subtraction
      b s hb (ne_of_gt hs)
  have htotal := hsum.congr' heq.symm
  convert htotal using 1
  push_cast
  have hb0 := hb.ne'
  field_simp [hb0]
  ring

end ArithCoh.Jorgenson.ForwardElliptic
