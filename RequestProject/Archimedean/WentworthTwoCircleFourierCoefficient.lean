module

public import RequestProject.Archimedean.WentworthTwoCircleRobinAlgebra
public import RequestProject.Archimedean.WentworthHarmonicCollarRemainder
public import RequestProject.Archimedean.WentworthRealFourierHaarTests
public import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

/-!
# Two ORIGINAL boundary VALUES determine the genuine complex Fourier Robin remainder

The previous two independent harmonic Wronskians produced a real
cosine/sine test identity. This file puts that identity into the
ACTUAL two-sided complex Haar Fourier basis, with the correct
probability normalization and the minus-i sign from conjugate
linearity of the first Hilbert inner-product argument.

The value traces and the remainder here are the literal original
smooth periodic collar fields, not a supplied boundary operator.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle MeasureTheory Set

/-- Each genuine signed complex Fourier value coefficient is
exactly the real cosine test minus i times the real sine test. -/
theorem coeff_boundaryTrace_eq_twoRealValueTests
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (t : ℝ) (n : ℤ) :
    coeff (boundaryTrace u hu hper t) n =
      (((2 * Real.pi)⁻¹ *
        harmonicModeValueComponent u Complex.reCLM n t : ℝ) : ℂ) -
      Complex.I * (((2 * Real.pi)⁻¹ *
        harmonicModeValueComponent u Complex.imCLM n t : ℝ) : ℂ) := by
  have hc : coeff (boundaryTrace u hu hper t) n =
      inner ℂ (mode n) (boundaryTrace u hu hper t) := by
    simpa only [coeff, transform, mode, HilbertBasis.repr_apply_apply]
  rw [hc, ← modePartH_re_add_im n, inner_add_left, inner_smul_left]
  rw [inner_modePartH_boundaryTrace Complex.reCLM n u hu hper t,
    inner_modePartH_boundaryTrace Complex.imCLM n u hu hper t]
  simp only [Complex.conj_I, harmonicModeValueComponent]
  push_cast
  ring

/-- The EXACT signed complex Fourier coefficient of the actual smooth
harmonic collar Robin remainder is expressed by two boundary
VALUE coefficients, with no derivative at either endpoint on the RHS.
Zero frequency is correctly an algebraic identity 0=0; its actual
flux vanishing on the compact exterior is a separate geometric fact. -/
theorem collarRobinRemainder_twoCircle_coeff_mul_sinh
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (a b : ℝ) (hab : a ≤ b)
    (hharm : ∀ p ∈ Set.Icc (a, 0) (b, 2 * Real.pi), laplace u p = 0)
    (n : ℤ) :
    ((Real.sinh (frequency n * (b - a)) : ℝ) : ℂ) *
      coeff (collarRobinRemainder u hu hper a) n =
    (frequency n : ℂ) *
      (((Real.exp (-(frequency n * (b - a))) : ℝ) : ℂ) *
        coeff (boundaryTrace u hu hper a) n -
        coeff (boundaryTrace u hu hper b) n) := by
  have hRe := decayingModeRobinComponent_twoCircle_mul_sinh
    u hu hper a b hab hharm Complex.reCLM n
  have hIm := decayingModeRobinComponent_twoCircle_mul_sinh
    u hu hper a b hab hharm Complex.imCLM n
  have hReC := congrArg Complex.ofReal hRe
  have hImC := congrArg Complex.ofReal hIm
  rw [collarRobinRemainder_coeff_realTests u hu hper a n,
    coeff_boundaryTrace_eq_twoRealValueTests u hu hper a n,
    coeff_boundaryTrace_eq_twoRealValueTests u hu hper b n]
  push_cast at hReC hImC ⊢
  linear_combination
    (2 * (Real.pi : ℂ))⁻¹ * hReC -
    (Complex.I * (2 * (Real.pi : ℂ))⁻¹) * hImC

/-- The concrete signed complex Haar coefficient has a UNIFORM
1/(b-a) estimate using ONLY boundary VALUES on the two physical
circles. In particular, no outer normal is present on the right.
The frequency-zero exception is essential for generic annulus
harmonics; on the original compact exterior it vanishes by Stokes. -/
theorem collarRobinRemainder_coeff_norm_le_twoBoundaryValues
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (a b : ℝ) (hab : a < b)
    (hharm : ∀ p ∈ Set.Icc (a, 0) (b, 2 * Real.pi), laplace u p = 0)
    (n : ℤ) (hn : n ≠ 0) :
    ‖coeff (collarRobinRemainder u hu hper a) n‖ ≤
      (‖coeff (boundaryTrace u hu hper a) n‖ +
       ‖coeff (boundaryTrace u hu hper b) n‖) / (b - a) := by
  let omega := frequency n
  let s := b - a
  let qa := coeff (collarRobinRemainder u hu hper a) n
  let va := coeff (boundaryTrace u hu hper a) n
  let vb := coeff (boundaryTrace u hu hper b) n
  have homega : 0 < omega := by
    have hne : frequency n ≠ 0 := fun h => hn ((frequency_eq_zero n).mp h)
    exact lt_of_le_of_ne (frequency_nonneg n) (Ne.symm hne)
  have hs : 0 < s := sub_pos.mpr hab
  have hSinh : 0 < Real.sinh (omega * s) :=
    Real.sinh_pos_iff.mpr (mul_pos homega hs)
  have hSinhLe : omega * s ≤ Real.sinh (omega * s) :=
    Real.self_le_sinh_iff.mpr (mul_pos homega hs).le
  have hExp : Real.exp (-(omega * s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_pos homega hs).le)
  have hId : ((Real.sinh (omega * s) : ℝ) : ℂ) * qa =
      (omega : ℂ) *
        (((Real.exp (-(omega * s)) : ℝ) : ℂ) * va - vb) :=
    collarRobinRemainder_twoCircle_coeff_mul_sinh
      u hu hper a b hab.le hharm n
  have hAbs : Real.sinh (omega * s) * ‖qa‖ =
      omega * ‖((Real.exp (-(omega * s)) : ℝ) : ℂ) * va - vb‖ := by
    have h := congrArg norm hId
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hSinh, abs_of_pos homega] using h
  have hMul : ‖((Real.exp (-(omega * s)) : ℝ) : ℂ) * va‖ ≤ ‖va‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hExp (norm_nonneg va))
  have hTri : ‖((Real.exp (-(omega * s)) : ℝ) : ℂ) * va - vb‖ ≤
      ‖va‖ + ‖vb‖ :=
    (norm_sub_le _ _).trans (by linarith)
  have hNumerator : Real.sinh (omega * s) * ‖qa‖ ≤
      omega * (‖va‖ + ‖vb‖) :=
    hAbs.trans_le (mul_le_mul_of_nonneg_left hTri homega.le)
  have hCoeff : omega / Real.sinh (omega * s) ≤ 1 / s :=
    (div_le_div_iff₀ hSinh hs).mpr
      (by simpa only [one_mul] using hSinhLe)
  have hBound : ‖qa‖ ≤ (omega * (‖va‖ + ‖vb‖)) / Real.sinh (omega * s) := by
    apply (le_div_iff₀ hSinh).mpr
    calc
      ‖qa‖ * Real.sinh (omega * s) =
          Real.sinh (omega * s) * ‖qa‖ := mul_comm _ _
      _ ≤ omega * (‖va‖ + ‖vb‖) := hNumerator
  calc
    ‖qa‖ ≤ (omega * (‖va‖ + ‖vb‖)) / Real.sinh (omega * s) := hBound
    _ = (omega / Real.sinh (omega * s)) * (‖va‖ + ‖vb‖) := by ring
    _ ≤ (1 / s) * (‖va‖ + ‖vb‖) :=
      mul_le_mul_of_nonneg_right hCoeff (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (‖va‖ + ‖vb‖) / s := by ring

end ArithCoh.Archimedean.WentworthCollar
end
