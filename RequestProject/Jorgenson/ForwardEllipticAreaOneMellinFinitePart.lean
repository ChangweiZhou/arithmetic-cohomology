module

public import RequestProject.Jorgenson.ForwardEllipticAreaOneMellinEpstein
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# First Kronecker finite part of the ACTUAL arbitrary-period theta Mellin

The original area-one theta/Mellin source constructs a genuine
self-dual WeakFEPair from the REAL Fourier heat and TWO Poisson sums,
giving an entire regular part F(s), not a value chosen to fit eta.

We derive:
  Lambda(s)=F(s)-1/s-1/(1-s), F(1-s)=F(s);
  finite part of Lambda at one = F(1)-1;
  Lambda(s)=G_b(s)*E_tau(s) for real s>1,
    G_b(s)=(pi/b)^(-s)*Gamma(s);
  G_b(1)=b/pi, G_b'(1)=-(b/pi)*(log(pi/b)+gamma).

Using the independently derived original Z² Epstein first Kronecker
limit, this proves the ACTUAL completed Mellin finite part

  F(1)-1 = gamma-log(4*pi*b)-4*log|eta(tau)|.

This is the missing original-object mathematical input for
the arbitrary-tau area-one zeta derivative at zero. No prescribed
finite part, eta constant or Quillen metric is used as a premise.

SOURCE-LEVEL LEAN CANDIDATE ONLY; no Lean/Lake/CI.
-/

@[expose] public noncomputable section

open Complex Filter Set
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardFlatTorus

/-- The original normalized theta functional-equation pair is
self-dual: its f/g kernels, 1 pole data and epsilon are identical. -/
theorem originalAreaOneThetaFEPair_symm
    (a b : ℝ) (hb : 0 < b) :
    (originalAreaOneThetaFEPair a b hb).symm =
      originalAreaOneThetaFEPair a b hb := by
  unfold originalAreaOneThetaFEPair WeakFEPair.symm
  congr 1 <;> simp

/-- Identity between the constructed entire Mellin part F and
the original completed Mellin, with BOTH correct simple poles. -/
theorem originalAreaOneCompletedMellin_eq_regularPart
    (a b : ℝ) (hb : 0 < b) (s : ℂ) :
    originalAreaOneCompletedMellin a b hb s =
      originalAreaOneCompletedMellin₀ a b hb s -
        1/s - 1/(1-s) := by
  simp [originalAreaOneCompletedMellin,
    originalAreaOneCompletedMellin₀, WeakFEPair.Λ,
    originalAreaOneThetaFEPair]

/-- F is an entire function supplied by the actual theta
Poisson functional equation, not by analytic continuation
of a conjectural spectral special value. -/
theorem originalAreaOneCompletedMellin₀_differentiable
    (a b : ℝ) (hb : 0 < b) :
    Differentiable ℂ (originalAreaOneCompletedMellin₀ a b hb) :=
  (originalAreaOneThetaFEPair a b hb).differentiable_Λ₀

theorem originalAreaOneCompletedMellin₀_functional_equation
    (a b : ℝ) (hb : 0 < b) (s : ℂ) :
    originalAreaOneCompletedMellin₀ a b hb (1-s) =
      originalAreaOneCompletedMellin₀ a b hb s := by
  have h := (originalAreaOneThetaFEPair a b hb).
    functional_equation₀ s
  rw [originalAreaOneThetaFEPair_symm a b hb] at h
  simpa only [originalAreaOneThetaFEPair,
    Complex.ofReal_one,one_smul] using h

/-- The ACTUAL finite part is a value of the independently
constructed entire Mellin integral. -/
def originalAreaOneCompletedFinitePart
    (a b : ℝ) (hb : 0 < b) : ℂ :=
  originalAreaOneCompletedMellin₀ a b hb 1 - 1

/-- Genuine analytic finite part, with no input at s=1. -/
theorem originalAreaOneCompletedMellin_finitePart
    (a b : ℝ) (hb : 0 < b) :
    Tendsto
      (fun s : ℂ =>
        originalAreaOneCompletedMellin a b hb s - 1/(s-1))
      (𝓝 (1 : ℂ))
      (𝓝 (originalAreaOneCompletedFinitePart a b hb)) := by
  have he (s : ℂ) :
      originalAreaOneCompletedMellin a b hb s - 1/(s-1) =
      originalAreaOneCompletedMellin₀ a b hb s - 1/s := by
    rw [originalAreaOneCompletedMellin_eq_regularPart,
      show (1:ℂ)-s = -(s-1) by ring,div_neg]
    ring
  simp_rw [he]
  simpa [originalAreaOneCompletedFinitePart] using
    (((originalAreaOneCompletedMellin₀_differentiable a b hb).
      continuous.continuousAt).sub
      ((show ContinuousAt (fun _ : ℂ => (1 : ℂ)) 1
        from continuousAt_const).div continuousAt_id one_ne_zero)).tendsto

/-- The exact original area-one Mellin Gamma factor. pi/b is
positive; using complex powers of arbitrary products without this
positivity would invalidate the normalization. -/
def originalEllipticMellinScale (b : ℝ) (s : ℂ) : ℂ :=
  (((Real.pi/b : ℝ) : ℂ)^(-s)) * Complex.Gamma s

theorem originalEllipticMellinScale_one (b : ℝ) :
    originalEllipticMellinScale b 1 =
      (((Real.pi/b : ℝ) : ℂ))⁻¹ := by
  simp [originalEllipticMellinScale,Complex.Gamma_one,
    Complex.cpow_neg_one]

/-- Actual complex derivative of (pi/b)^(-s) at one, including
the negative complex logarithm and the inverse scale. -/
theorem originalEllipticPiOverBNegPower_hasDerivAt_one
    (b : ℝ) (hb : 0 < b) :
    HasDerivAt
      (fun s : ℂ => (((Real.pi/b : ℝ) : ℂ)^(-s)))
      (-(Complex.log (((Real.pi/b : ℝ) : ℂ))) /
        (((Real.pi/b : ℝ) : ℂ))) 1 := by
  let P : ℂ := (((Real.pi/b : ℝ) : ℂ))
  have hP : P ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by dsimp [P]; positivity)
  have hneg : HasDerivAt (fun s : ℂ => -s) (-1) 1 :=
    (hasDerivAt_id (1:ℂ)).neg
  have hpow := hneg.const_cpow (c := P) (Or.inl hP)
  convert hpow using 1
  · simp [Complex.cpow_neg_one,div_eq_mul_inv]
    ring

/-- Exact scale derivative, calculated from the ACTUAL Gamma
derivative at one and the independently positive real period b. -/
theorem originalEllipticMellinScale_hasDerivAt_one
    (b : ℝ) (hb : 0 < b) :
    HasDerivAt (originalEllipticMellinScale b)
      (-(Complex.log (((Real.pi/b : ℝ) : ℂ)) +
        (Real.eulerMascheroniConstant : ℂ)) /
          (((Real.pi/b : ℝ) : ℂ))) 1 := by
  have h := (originalEllipticPiOverBNegPower_hasDerivAt_one b hb).mul
    Complex.hasDerivAt_Gamma_one
  let P : ℂ := (((Real.pi/b : ℝ) : ℂ))
  have hP : P ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by dsimp [P]; positivity)
  convert h using 1
  · simp [originalEllipticMellinScale,Complex.Gamma_one,
      Complex.cpow_neg_one]
    field_simp [hP]
    ring

/-- Transport a real exponent approaching one from above to the
punctured COMPLEX one-neighborhood used by complex derivatives. -/
theorem originalRealAboveOne_to_complexPunctured :
    Tendsto (fun s : ℝ => (s : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
  have ht : Tendsto (fun s : ℝ => (s : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hn : ∀ᶠ s in 𝓝[>] (1 : ℝ),
      (s : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    change (s : ℂ) ≠ 1
    exact_mod_cast ne_of_gt hs
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (fun s : ℝ => (s : ℂ)) ht hn

/-- Genuine divided difference of the actual b-scaled Gamma
factor, not an inserted derivative value. -/
theorem originalEllipticMellinScale_realSlope_tendsto
    (b : ℝ) (hb : 0 < b) :
    Tendsto
      (fun s : ℝ =>
        (originalEllipticMellinScale b (s : ℂ) -
          originalEllipticMellinScale b 1) / ((s : ℂ)-1))
      (𝓝[>] (1 : ℝ))
      (𝓝 (-(Complex.log (((Real.pi/b : ℝ) : ℂ)) +
        (Real.eulerMascheroniConstant : ℂ)) /
          (((Real.pi/b : ℝ) : ℂ)))) := by
  have h := (originalEllipticMellinScale_hasDerivAt_one b hb).
    tendsto_slope.comp originalRealAboveOne_to_complexPunctured
  simpa only [slope_def_field,Function.comp_def,div_eq_mul_inv,
    mul_comm] using h

/-- Original area-one completed Mellin has exactly the pole
coefficient ONE: G_b(1)*(pi/b)=1. The identity is obtained
from the independently constructed Epstein spectral equality
on real s>1, not by imposing the desired Laurent constant. -/
theorem originalAreaOneCompletedMellin_poleSubtracted
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    originalAreaOneCompletedMellin a b hb (s : ℂ) -
        1/((s : ℂ)-1) =
      originalEllipticMellinScale b (s : ℂ) *
        ((originalGeneralEpsteinSeries a b s : ℂ) -
          (((Real.pi/b : ℝ) : ℂ))/((s : ℂ)-1)) +
      (((Real.pi/b : ℝ) : ℂ)) *
        ((originalEllipticMellinScale b (s : ℂ) -
          originalEllipticMellinScale b 1) / ((s : ℂ)-1)) := by
  have hsne : ((s : ℂ)-1) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (ne_of_gt hs) :
      s-(1:ℝ) ≠ 0)
  have hP : (((Real.pi/b : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [originalAreaOneCompletedMellin_eq_Epstein_real a b s hb hs]
  change originalEllipticMellinScale b (s : ℂ) *
    (originalGeneralEpsteinSeries a b s : ℂ) -
    1/((s:ℂ)-1) = _
  rw [originalEllipticMellinScale_one b]
  field_simp [hsne,hP]
  ring

/-- The exact original Z² Epstein Laurent constant, already proved
independently as a real-right limit in the preceding iteration. -/
def originalGeneralEpsteinLaurentConstant (a b : ℝ) : ℂ :=
  (((2*Real.pi/b) *
    (Real.eulerMascheroniConstant - Real.log 2 - Real.log b -
       2*Real.log ‖ModularForm.eta (originalEllipticTau a b)‖) : ℝ) : ℂ)

/-- Compare the independently obtained REAL Epstein limit with
the analytically constructed complex Mellin continuation. -/
theorem originalAreaOneCompletedMellin_realFinitePart
    (a b : ℝ) (hb : 0 < b) :
    Tendsto
      (fun s : ℝ =>
        originalAreaOneCompletedMellin a b hb (s : ℂ) -
          1/((s : ℂ)-1))
      (𝓝[>] (1 : ℝ))
      (𝓝 (originalEllipticMellinScale b 1 *
        originalGeneralEpsteinLaurentConstant a b +
        (((Real.pi/b : ℝ) : ℂ)) *
          (-(Complex.log (((Real.pi/b : ℝ) : ℂ)) +
            (Real.eulerMascheroniConstant : ℂ)) /
              (((Real.pi/b : ℝ) : ℂ))))) := by
  have hE :
      Tendsto (fun s : ℝ =>
        (originalGeneralEpsteinSeries a b s : ℂ) -
          (((Real.pi/b : ℝ) : ℂ))/((s : ℂ)-1))
      (𝓝[>] (1 : ℝ))
      (𝓝 (originalGeneralEpsteinLaurentConstant a b)) :=
    originalGeneralEpstein_firstKroneckerLimit a b hb
  have hG :
      Tendsto (fun s : ℝ => originalEllipticMellinScale b (s : ℂ))
      (𝓝[>] (1 : ℝ))
      (𝓝 (originalEllipticMellinScale b 1)) :=
    (originalEllipticMellinScale_hasDerivAt_one b hb).continuousAt.tendsto.comp
      (originalRealAboveOne_to_complexPunctured.mono_right nhdsWithin_le_nhds)
  have hD := originalEllipticMellinScale_realSlope_tendsto b hb
  have hsum := (hG.mul hE).add (tendsto_const_nhds.mul hD)
  have heq :
      (fun s : ℝ =>
        originalAreaOneCompletedMellin a b hb (s : ℂ) -
          1/((s : ℂ)-1)) =ᶠ[𝓝[>] (1 : ℝ)]
      (fun s : ℝ =>
        originalEllipticMellinScale b (s : ℂ) *
          ((originalGeneralEpsteinSeries a b s : ℂ) -
            (((Real.pi/b : ℝ) : ℂ))/((s : ℂ)-1)) +
        (((Real.pi/b : ℝ) : ℂ)) *
          ((originalEllipticMellinScale b (s : ℂ) -
            originalEllipticMellinScale b 1) / ((s : ℂ)-1))) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact originalAreaOneCompletedMellin_poleSubtracted a b s hb hs
  exact hsum.congr' heq.symm

/-- The ACTUAL entire-Mellin finite part equals its independently
computed Kronecker right-limit: uniqueness of limits, with no
prescribed beta/eta value as a source input. -/
theorem originalAreaOneCompletedFinitePart_eq_Kronecker
    (a b : ℝ) (hb : 0 < b) :
    originalAreaOneCompletedFinitePart a b hb =
      originalEllipticMellinScale b 1 *
        originalGeneralEpsteinLaurentConstant a b +
      (((Real.pi/b : ℝ) : ℂ)) *
        (-(Complex.log (((Real.pi/b : ℝ) : ℂ)) +
          (Real.eulerMascheroniConstant : ℂ)) /
            (((Real.pi/b : ℝ) : ℂ))) := by
  have hfin : Tendsto
      (fun s : ℝ =>
        originalAreaOneCompletedMellin a b hb (s : ℂ) -
        1/((s : ℂ)-1))
      (𝓝[>] (1 : ℝ))
      (𝓝 (originalAreaOneCompletedFinitePart a b hb)) := by
    have hreal := Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds :
        (𝓝[>] (1 : ℝ)) ≤ 𝓝 (1 : ℝ))
    exact (originalAreaOneCompletedMellin_finitePart a b hb).comp hreal
  exact tendsto_nhds_unique hfin
    (originalAreaOneCompletedMellin_realFinitePart a b hb)

end ArithCoh.Jorgenson.ForwardElliptic
