module

public import RequestProject.Archimedean.WentworthTwoCircleFourierCoefficient
public import RequestProject.Archimedean.WentworthHarmonicAnnulusInteriorDamping
public import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

/-!
# Genuine harmonic three-circle interpolation in signed Haar Fourier modes

For a smooth REAL harmonic collar on the original logarithmic cylinder
a<b<c, the values on the inner and outer circle determine the
intermediate signed Fourier coefficient by the exact formula

  u_n(b) =
    sinh(|n|(c-b))/sinh(|n|(c-a)) * u_n(a)
  + sinh(|n|(b-a))/sinh(|n|(c-a)) * u_n(c),       n ≠ 0.

The original two-circle harmonic Wronskian eliminates normal derivatives
from the proof. Both coefficients are nonnegative and admit exponential
bounds exp(-|n|(b-a)), exp(-|n|(c-b)), respectively. This controls BOTH
sides of the high-frequency tail even when its inner value is not zero.

The zero Fourier mode, controlled by the separate original flux/mean
identity, must not be divided by sinh(0). No actual H¹ exterior domain
equality or bosonization determinant is asserted here.

Source-only candidate; no Lean compilation or kernel audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open WentworthCircle Set
open scoped ContDiff Topology

/-- Exact hyperbolic identity needed to eliminate the original
Robin remainder between an inner, intermediate and outer circle. -/
theorem sinh_exp_threeCircle_identity (x y : ℝ) :
    Real.sinh (x + y) * Real.exp (-x) -
      Real.sinh x * Real.exp (-(x + y)) = Real.sinh y := by
  have hExpSplit : Real.exp (-(x + y)) =
      Real.exp (-x) * Real.exp (-y) := by
    rw [show -(x + y) = -x + -y by ring, Real.exp_add]
  have hExpInv : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    Real.sinh (x + y) * Real.exp (-x) -
        Real.sinh x * Real.exp (-(x + y)) =
      (Real.exp (-x) * (Real.cosh x + Real.sinh x)) *
        Real.sinh y := by
          rw [Real.sinh_add, hExpSplit,
            ← Real.cosh_sub_sinh y]
          ring
    _ = (Real.exp (-x) * Real.exp x) *
        Real.sinh y := by rw [Real.cosh_add_sinh]
    _ = Real.sinh y := by rw [hExpInv, one_mul]

/-- Exact ACTUAL smooth harmonic collar coefficient interpolation.
This is proved from two previously constructed physical-circle
Wronskian identities and their common true Robin remainder q(a);
the boundary values are the literal probability-Haar L² traces. -/
theorem harmonicCollar_coeff_threeCircle_interpolation
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ))
        (2 * Real.pi))
    (a b c : ℝ) (hab : a < b) (hbc : b < c)
    (hharm : ∀ p ∈ Set.Icc (a, 0) (c, 2 * Real.pi),
      laplace u p = 0)
    (n : ℤ) (hn : n ≠ 0) :
    coeff (boundaryTrace u hu hper b) n =
      (((Real.sinh (frequency n * (c - b)) /
         Real.sinh (frequency n * (c - a)) : ℝ) : ℂ)) *
        coeff (boundaryTrace u hu hper a) n +
      (((Real.sinh (frequency n * (b - a)) /
         Real.sinh (frequency n * (c - a)) : ℝ) : ℂ)) *
        coeff (boundaryTrace u hu hper c) n := by
  let omega : ℝ := frequency n
  let x : ℝ := omega * (b - a)
  let y : ℝ := omega * (c - b)
  let sb : ℝ := Real.sinh x
  let sy : ℝ := Real.sinh y
  let sc : ℝ := Real.sinh (omega * (c - a))
  let ua : ℂ := coeff (boundaryTrace u hu hper a) n
  let ub : ℂ := coeff (boundaryTrace u hu hper b) n
  let uc : ℂ := coeff (boundaryTrace u hu hper c) n
  let q : ℂ := coeff (collarRobinRemainder u hu hper a) n
  have hw : 0 < omega := by
    have hne : frequency n ≠ 0 := by
      simpa only [frequency_eq_zero] using hn
    exact lt_of_le_of_ne (frequency_nonneg n) (Ne.symm hne)
  have hx : 0 < x := mul_pos hw (sub_pos.mpr hab)
  have hy : 0 < y := mul_pos hw (sub_pos.mpr hbc)
  have hSplit : omega * (c - a) = x + y := by
    dsimp [x, y]
    ring
  have hSc : 0 < sc := by
    dsimp [sc]
    exact (Real.sinh_pos_iff).mpr
      (mul_pos hw (sub_pos.mpr (hab.trans hbc)))
  have hScNe : (sc : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hSc.ne'
  have hOmegaNe : (omega : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hw.ne'
  have hHarmAB :
      ∀ p ∈ Set.Icc (a, 0) (b, 2 * Real.pi),
        laplace u p = 0 := by
    intro p hp
    apply hharm p
    exact ⟨hp.1, hp.2.trans
      (Prod.le_iff.mpr ⟨hbc.le, le_rfl⟩)⟩
  have hAB : (sb : ℂ) * q =
      (omega : ℂ) *
        (((Real.exp (-x) : ℝ) : ℂ) * ua - ub) := by
    have h := collarRobinRemainder_twoCircle_coeff_mul_sinh
      u hu hper a b hab.le hHarmAB n
    exact h
  have hAC : (sc : ℂ) * q =
      (omega : ℂ) *
        (((Real.exp (-(x + y)) : ℝ) : ℂ) * ua - uc) := by
    have h := collarRobinRemainder_twoCircle_coeff_mul_sinh
      u hu hper a c (hab.trans hbc).le hharm n
    rw [← hSplit] 
    exact h
  have hCross :
      (sc : ℂ) * (((Real.exp (-x) : ℝ) : ℂ) * ua - ub) =
      (sb : ℂ) *
        (((Real.exp (-(x + y)) : ℝ) : ℂ) * ua - uc) := by
    apply (mul_left_cancel₀ hOmegaNe)
    calc
      (omega : ℂ) *
          ((sc : ℂ) * (((Real.exp (-x) : ℝ) : ℂ) * ua - ub)) =
        (sc : ℂ) * ((sb : ℂ) * q) := by rw [hAB]; ring
      _ = (sb : ℂ) * ((sc : ℂ) * q) := by ring
      _ = (omega : ℂ) *
          ((sb : ℂ) * (((Real.exp (-(x + y)) : ℝ) : ℂ) * ua - uc)) := by
          rw [hAC]
          ring
  have hRealIdentity :
      sc * Real.exp (-x) - sb * Real.exp (-(x + y)) = sy := by
    dsimp [sc, sb, sy]
    rw [hSplit]
    exact sinh_exp_threeCircle_identity x y
  have hComplexIdentity :
      (sc : ℂ) * (((Real.exp (-x) : ℝ) : ℂ)) -
        (sb : ℂ) * (((Real.exp (-(x + y)) : ℝ) : ℂ)) =
          (sy : ℂ) := by exact_mod_cast hRealIdentity
  have hLinear : (sc : ℂ) * ub =
      (sy : ℂ) * ua + (sb : ℂ) * uc := by
    calc
      (sc : ℂ) * ub =
        (((sc : ℂ) * (((Real.exp (-x) : ℝ) : ℂ)) -
          (sb : ℂ) * (((Real.exp (-(x + y)) : ℝ) : ℂ))) * ua) +
            (sb : ℂ) * uc := by
              linear_combination -hCross
      _ = (sy : ℂ) * ua + (sb : ℂ) * uc := by rw [hComplexIdentity]
  have hResult : ub =
      ((sy : ℂ) / (sc : ℂ)) * ua +
        ((sb : ℂ) / (sc : ℂ)) * uc := by
    apply (mul_left_cancel₀ hScNe)
    calc
      (sc : ℂ) * ub = (sy : ℂ) * ua + (sb : ℂ) * uc := hLinear
      _ = (sc : ℂ) *
          (((sy : ℂ) / (sc : ℂ)) * ua +
            ((sb : ℂ) / (sc : ℂ)) * uc) := by
              field_simp [hScNe]
              ring
  change ub = (((sy / sc : ℝ) : ℂ)) * ua +
    (((sb / sc : ℝ) : ℂ)) * uc
  rw [hResult]
  push_cast
  ring

/-- The true physical-circle Fourier coefficients are damped
from BOTH ends of an original smooth harmonic collar. In particular
the right side contains NO normal trace or unconstructed DtN inverse.
The bounds are uniform in positive and negative signed frequencies. -/
theorem harmonicCollar_coeff_threeCircle_norm_le
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ))
        (2 * Real.pi))
    (a b c : ℝ) (hab : a < b) (hbc : b < c)
    (hharm : ∀ p ∈ Set.Icc (a, 0) (c, 2 * Real.pi),
      laplace u p = 0)
    (n : ℤ) (hn : n ≠ 0) :
    ‖coeff (boundaryTrace u hu hper b) n‖ ≤
      Real.exp (-(frequency n * (b - a))) *
        ‖coeff (boundaryTrace u hu hper a) n‖ +
      Real.exp (-(frequency n * (c - b))) *
        ‖coeff (boundaryTrace u hu hper c) n‖ := by
  let omega : ℝ := frequency n
  let x : ℝ := omega * (b - a)
  let y : ℝ := omega * (c - b)
  let sb : ℝ := Real.sinh x
  let sy : ℝ := Real.sinh y
  let sc : ℝ := Real.sinh (omega * (c - a))
  let ua : ℂ := coeff (boundaryTrace u hu hper a) n
  let ub : ℂ := coeff (boundaryTrace u hu hper b) n
  let uc : ℂ := coeff (boundaryTrace u hu hper c) n
  have hw : 0 < omega := by
    have hne : frequency n ≠ 0 := by
      simpa only [frequency_eq_zero] using hn
    exact lt_of_le_of_ne (frequency_nonneg n) (Ne.symm hne)
  have hx : 0 < x := mul_pos hw (sub_pos.mpr hab)
  have hy : 0 < y := mul_pos hw (sub_pos.mpr hbc)
  have hSplit : omega * (c - a) = x + y := by
    dsimp [x, y]
    ring
  have hSc : 0 < sc := by
    dsimp [sc]
    exact (Real.sinh_pos_iff).mpr
      (mul_pos hw (sub_pos.mpr (hab.trans hbc)))
  have hSb : 0 ≤ sb :=
    (Real.sinh_nonneg_iff).mpr hx.le
  have hSy : 0 ≤ sy :=
    (Real.sinh_nonneg_iff).mpr hy.le
  have hA :
      sy / sc ≤ Real.exp (-x) := by
    dsimp [sy, sc]
    rw [hSplit, add_comm x y]
    exact WentworthHarmonic.sinh_ratio_le_exp_negative_gap
      y x hy.le hx
  have hC :
      sb / sc ≤ Real.exp (-y) := by
    dsimp [sb, sc]
    rw [hSplit]
    exact WentworthHarmonic.sinh_ratio_le_exp_negative_gap
      x y hx.le hy
  have hEq := harmonicCollar_coeff_threeCircle_interpolation
    u hu hper a b c hab hbc hharm n hn
  change ub = (((sy / sc : ℝ) : ℂ)) * ua +
    (((sb / sc : ℝ) : ℂ)) * uc at hEq
  have hFirst :
      ‖(((sy / sc : ℝ) : ℂ)) * ua‖ =
        (sy / sc) * ‖ua‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hSy hSc.le)]
  have hSecond :
      ‖(((sb / sc : ℝ) : ℂ)) * uc‖ =
        (sb / sc) * ‖uc‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hSb hSc.le)]
  calc
    ‖ub‖ ≤
        ‖(((sy / sc : ℝ) : ℂ)) * ua‖ +
          ‖(((sb / sc : ℝ) : ℂ)) * uc‖ := by
            rw [hEq]
            exact norm_add_le _ _
    _ = (sy / sc) * ‖ua‖ + (sb / sc) * ‖uc‖ := by
        rw [hFirst, hSecond]
    _ ≤ Real.exp (-x) * ‖ua‖ +
          Real.exp (-y) * ‖uc‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

end ArithCoh.Archimedean.WentworthCollar
end
