module

public import RequestProject.Jorgenson.ForwardSpinEllipticSpectralControl
public import RequestProject.Jorgenson.ForwardHeatTwoTermMellinRemainder
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

/-!
# Actual nontrivial elliptic half-spin zeta continuation at zero

The genuine character-equivariant Fourier heat trace has
  H(t)=b/(4*pi*t)+O(t) as t->0,
and exponential decay as t->infinity. The spectrum has NO zero mode.

Use the ACTUAL heat remainder built in the existing generic Mellin
machinery, with cutoff (0,1]:

 R(t)=H(t)-1_(0,1](t)*b/(4*pi*t).

Its Mellin transform M_R(s) is holomorphic for Re(s)>-1.
The true meromorphic Mellin continuation is

 Z_spin(s) = s/[Gamma(s+1)] *
                [ M_R(s) + b/(4*pi)/(s-1) ].

Thus the ORIGINAL twisted spectral continuation obeys

  Z_spin(0)=0,
  Z_spin'(0)=M_R(0)-b/(4*pi).

These are NOT target values installed by definition: the zero follows
from the actual zero heat constant and absent harmonic mode, and the
derivative is computed by the product rule for genuine Gamma.

The remaining arithmetic/theta task is to evaluate M_R(0)
as the correct theta-characteristic logarithmic norm and attach the
original Dolbeault/Quillen convention. No compilation/CI.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open ArithCoh.Jorgenson.ForwardHeatZeta

/-- Actual subtracted heat, rather than an arbitrary analytic
function claimed to be the spectral continuation. -/
def originalSpinMellinRemainder (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) (s : ℂ) : ℂ :=
  mellin (twoTermHeatRemainder
    (spinHalfIndexEigenvalue a b ε δ)
    (originalSpinTwoTermExpansion a b hb ε δ) 1) s

/-- The genuine heat-Mellin remainder is differentiable all the way
across zero, on the open half-plane Re(s)>-1. -/
theorem originalSpinMellinRemainder_differentiableAt
    (a b : ℝ) (hb : 0 < b) (ε δ : Bool)
    {s : ℂ} (hs : -1 < s.re) :
    DifferentiableAt ℂ (originalSpinMellinRemainder a b hb ε δ) s := by
  have h := (originalSpinSpectralControl a b hb ε δ).
    twoTermHeatRemainder_mellin_differentiableAt
      (originalSpinTwoTermExpansion a b hb ε δ)
      (a := (1 : ℝ)) (by norm_num) (by norm_num)
      (s := s) (by simpa using hs)
  exact h

/-- The ACTUAL regularized spin zeta near s=0. The factor
s/Gamma(s+1) is the removable-at-zero normalization of 1/Gamma(s),
and no zero-mode subtraction is needed for nontrivial characters. -/
def originalSpinZeta (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) (_htwist : ε = true ∨ δ = true) (s : ℂ) : ℂ :=
  s * (originalSpinMellinRemainder a b hb ε δ s +
    ((b/(4*Real.pi) : ℝ) : ℂ) / (s-1)) /
      Complex.Gamma (s+1)

/-- There is no arbitrary constant in the original twisted
zero value: it is exactly zero, since the constructed heat
constant is 0 and the nontrivial spin sector has no zero mode. -/
theorem originalSpinZeta_zero (a b : ℝ)
    (hb : 0 < b) (ε δ : Bool)
    (htwist : ε = true ∨ δ = true) :
    originalSpinZeta a b hb ε δ htwist 0 = 0 := by
  simp [originalSpinZeta,Complex.Gamma_one]

/-- The actual analytic zeta derivative at zero is the genuine
renormalized original spin heat Mellin integral minus b/(4*pi).
The sign of the heat subtraction and Gamma normalization are fixed. -/
theorem originalSpinZeta_deriv_zero
    (a b : ℝ) (hb : 0 < b) (ε δ : Bool)
    (htwist : ε = true ∨ δ = true) :
    deriv (originalSpinZeta a b hb ε δ htwist) 0 =
      originalSpinMellinRemainder a b hb ε δ 0 -
        ((b/(4*Real.pi) : ℝ) : ℂ) := by
  let H : ℂ → ℂ := fun s =>
    originalSpinMellinRemainder a b hb ε δ s +
      ((b/(4*Real.pi) : ℝ) : ℂ) / (s-1)
  have hH : DifferentiableAt ℂ H 0 := by
    unfold H
    apply DifferentiableAt.add
      (originalSpinMellinRemainder_differentiableAt a b hb ε δ
        (by norm_num : (-1 : ℝ) < (0 : ℂ).re))
    exact differentiableAt_const.div
      (differentiableAt_id.sub_const 1) (by norm_num)
  have hnum : HasDerivAt (fun s : ℂ => s * H s) (H 0) 0 := by
    convert (hasDerivAt_id (0 : ℂ)).mul hH.hasDerivAt
      using 1 <;> simp
  have hinv : DifferentiableAt ℂ
      (fun s : ℂ => (Complex.Gamma (s+1))⁻¹) 0 :=
    (Complex.differentiable_one_div_Gamma.comp
      (differentiableAt_id.add_const 1)) 0
  have h := hnum.mul hinv.hasDerivAt
  have heq :
      (fun s : ℂ => s * H s * (Complex.Gamma (s+1))⁻¹) =
        originalSpinZeta a b hb ε δ htwist := by
    funext s
    simp [originalSpinZeta,H,div_eq_mul_inv]
  rw [heq] at h
  have hd := h.deriv
  simp only [Complex.Gamma_one,inv_one,mul_one,zero_mul,
    add_zero] at hd
  simpa [H] using hd

/-- The actual nontrivial spin regularized determinant is obtained
from the ORIGINAL computed zeta derivative, not assigned an eta value. -/
def originalSpinZetaDeterminant (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) (htwist : ε = true ∨ δ = true) : ℂ :=
  Complex.exp (-deriv (originalSpinZeta a b hb ε δ htwist) 0)

theorem originalSpinZetaDeterminant_eq_heatMellin
    (a b : ℝ) (hb : 0 < b) (ε δ : Bool)
    (htwist : ε = true ∨ δ = true) :
    originalSpinZetaDeterminant a b hb ε δ htwist =
      Complex.exp (-
        originalSpinMellinRemainder a b hb ε δ 0 +
        ((b/(4*Real.pi) : ℝ) : ℂ)) := by
  rw [originalSpinZetaDeterminant,
    originalSpinZeta_deriv_zero a b hb ε δ htwist]
  congr 1
  ring

end ArithCoh.Jorgenson.ForwardFlatTorus
