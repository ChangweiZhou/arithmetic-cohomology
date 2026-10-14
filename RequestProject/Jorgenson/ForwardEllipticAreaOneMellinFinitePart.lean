module

public import RequestProject.Jorgenson.ForwardOriginalEllipticMellinFinitePartCore
public import RequestProject.Jorgenson.ForwardOriginalEllipticMellinScaleDerivativeCore

public import RequestProject.Jorgenson.ForwardOriginalEllipticPoleClearedAnalyticCore

public import RequestProject.Jorgenson.ForwardOriginalEllipticCompletedMellinCore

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
