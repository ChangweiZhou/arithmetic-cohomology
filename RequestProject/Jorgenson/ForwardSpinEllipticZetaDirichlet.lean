module

public import RequestProject.Jorgenson.ForwardSpinEllipticZetaZero
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Actual half-spin zeta = genuine spectral Dirichlet series on Re(s)>1

The regularized zeta was obtained from the TRUE shifted Fourier heat
trace, with its original b/(4*pi*t) and zero heat-constant coefficients.
To prove it is a spectral zeta rather than merely a new analytic
function, we attach its actual construction to the independently
proved generic positive Dirichlet/Mellin theorem.

The essential Mellin decomposition, for Re(s)>1, is
  Mellin(H)(s) = Mellin(R)(s) + [b/(4*pi)]/(s-1),
where R=H-1_(0,1]*[b/(4*pi*t)] is the ACTUAL heat remainder.

Mathlib's genuine hasMellin_cpow_Ioc at exponent -1 evaluates
the pole term; the existing SpectralControl provides all
convergence and interchange assumptions. The Gamma functional
equation turns s/Gamma(s+1) back into 1/Gamma(s).

Only the THREE nontrivial half-spin characters are included; the
untwisted sector has a zero mode and its distinct value Z(0)=-1
is not being overwritten.

No free spectral equality or special-value field is assumed.
No Lean/Lake compilation or CI. Source-level candidate.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open ArithCoh.Jorgenson.ForwardHeatZeta

private def spinOriginalCutoff (b : ℝ) : ℝ → ℂ :=
  (Ioc 0 1).indicator
    (fun u : ℝ => (((b/(4*Real.pi))/u : ℝ) : ℂ))

/-- Genuine cutoff-Mellin evaluation, using Mathlib's actual
convergent indicator power integral rather than an assumed pole. -/
private theorem spinOriginalCutoff_hasMellin
    (b : ℝ) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (spinOriginalCutoff b) s
      (((b/(4*Real.pi) : ℝ) : ℂ)/(s-1)) := by
  have hs1 : 0 < (s-1).re := by
    simpa only [sub_re,one_re] using sub_pos.mpr hs
  have hp := hasMellin_cpow_Ioc (-1 : ℂ) (by
    simpa only [add_re,neg_re,one_re,sub_eq_add_neg] using hs1)
  have hC := hasMellin_const_smul hp.1
    (((b/(4*Real.pi) : ℝ) : ℂ))
  have hEq :
      spinOriginalCutoff b =
        fun u : ℝ =>
          (((b/(4*Real.pi) : ℝ) : ℂ)) *
            (Ioc 0 1).indicator
              (fun v : ℝ => (v : ℂ)^(-1 : ℂ)) u := by
    funext u
    by_cases hu : u ∈ Ioc (0 : ℝ) 1
    · simp only [spinOriginalCutoff,
        indicator_of_mem hu,Complex.cpow_neg_one]
      push_cast
      ring
    · simp [spinOriginalCutoff,indicator_of_notMem hu]
  rw [hEq]
  convert hC using 1
  · rw [hp.2, smul_eq_mul]
    ring

/-- Original positive heat equals the genuine remainder plus the
computed singular local model on ALL real times. It is not a
regularization identity assumed from the output zeta. -/
private theorem spinOriginalHeat_decomposition
    (a b : ℝ) (hb : 0 < b) (ε δ : Bool)
    (htwist : ε = true ∨ δ = true) :
    (fun u : ℝ =>
      twoTermHeatRemainder (spinHalfIndexEigenvalue a b ε δ)
        (originalSpinTwoTermExpansion a b hb ε δ) 1 u +
      spinOriginalCutoff b u) =
      positiveHeatFunction (spinHalfIndexEigenvalue a b ε δ) := by
  have hz := originalSpinZeroIndex_card_zero a b hb ε δ htwist
  funext u
  unfold twoTermHeatRemainder
  have hc :
      (originalSpinTwoTermExpansion a b hb ε δ).constantTerm = 0 := rfl
  have hl :
      (originalSpinTwoTermExpansion a b hb ε δ).leading =
        b/(4*Real.pi) := rfl
  simp only [hl,hc,hz,sub_zero,zero_add]
  unfold spinOriginalCutoff
  by_cases hu : u ∈ Ioc (0 : ℝ) 1
  · simp only [indicator_of_mem hu]
    push_cast
    ring
  · simp only [indicator_of_notMem hu]
    ring

/-- Identity of the original heat Mellin with its actual
regularized remainder plus a true analytic pole. -/
theorem originalSpinPositiveMellin_eq_regularized
    (a b : ℝ) (hb : 0 < b) (ε δ : Bool)
    (htwist : ε = true ∨ δ = true)
    {s : ℂ} (hs : 1 < s.re) :
    mellin (positiveHeatFunction (spinHalfIndexEigenvalue a b ε δ)) s =
      originalSpinMellinRemainder a b hb ε δ s +
        (((b/(4*Real.pi) : ℝ) : ℂ))/(s-1) := by
  let S := originalSpinSpectralControl a b hb ε δ
  let E := originalSpinTwoTermExpansion a b hb ε δ
  have hR := S.twoTermHeatRemainder_mellinConvergent
    E (a := (1 : ℝ)) (by norm_num) (le_of_eq rfl)
    (s := s) (by
      simpa only [E] using
        (show -(1 : ℝ) < s.re by linarith))
  have hCut := spinOriginalCutoff_hasMellin b hs
  have hsum := hasMellin_add hR hCut.1
  have hfunc := spinOriginalHeat_decomposition
    a b hb ε δ htwist
  rw [hfunc] at hsum
  simpa only [originalSpinMellinRemainder,hCut.2] using hsum.2

/-- MAIN TWISTED SPECTRAL AGREEMENT:
the analytic continuation constructed from the actual heat
coefficients equals the true positive-eigenvalue Dirichlet series
in its half-plane of absolute convergence, with no further
spectral input or theta normalization. -/
theorem originalSpinZeta_eq_positiveDirichlet
    (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) (htwist : ε = true ∨ δ = true)
    {s : ℂ} (hs : 1 < s.re) :
    originalSpinZeta a b hb ε δ htwist s =
      (∑' k : PositiveIndex (spinHalfIndexEigenvalue a b ε δ),
        (spinHalfIndexEigenvalue a b ε δ k.val : ℂ)^(-s)) := by
  have hs0 : s ≠ 0 := by
    intro hz
    subst s
    norm_num at hs
  have hgamma : Complex.Gamma s ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hM := originalSpinPositiveMellin_eq_regularized
    a b hb ε δ htwist hs
  have hD := (originalSpinSpectralControl a b hb ε δ).positive_dirichlet_tsum
    hs
  unfold originalSpinZeta
  rw [← hM]
  rw [Complex.Gamma_add_one s hs0]
  calc
    s * mellin (positiveHeatFunction
        (spinHalfIndexEigenvalue a b ε δ)) s /
        (s * Complex.Gamma s) =
      mellin (positiveHeatFunction
        (spinHalfIndexEigenvalue a b ε δ)) s /
        Complex.Gamma s := by
        field_simp [hs0,hgamma]
    _ = _ := hD.symm

end ArithCoh.Jorgenson.ForwardFlatTorus
