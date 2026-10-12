module

public import RequestProject.Archimedean.WentworthFourierTransferTraceBound
public import RequestProject.Archimedean.WentworthCircleAbsD
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# Exact positive-frequency hyperbolic annulus factors for Wentworth §3

For x=mL>0, q=exp(-x), the physical two-circle Wronskian uses
sinh(x), whereas Wentworth's signed-Haar transfer uses

 B(m,q) = 2*m*q/(1-q²),   A(m,q) = q*B(m,q).

The two equations are exactly equivalent; in particular the
transfer has a MINUS sign in the actual exterior DtN correction:

 Q_geom,n = A(m,q)*f_n - B(m,q)*(E_R^{-1}f)_n.

For n=0 both A and B are defined as zero, in agreement with
the actual Stokes zero-normal theorem; there is NO division by
sinh(0). This module is purely the necessary scalar algebra,
not a substitute for the geometric normal-to-continuation
theorem, proved separately.

Source-only candidate; no Lean/lake compilation.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthFourier

open ArithCoh.Archimedean.WentworthCircle

/-- Fundamental exact exponential/hyperbolic identity, at an
arbitrary real log-radius gap x. -/
theorem exp_neg_two_mul_sinh (x : ℝ) :
    2 * Real.exp (-x) * Real.sinh x =
      1 - (Real.exp (-x)) ^ 2 := by
  have hPlus : Real.exp x =
      Real.cosh x + Real.sinh x :=
    (Real.cosh_add_sinh x).symm
  have hMinus : Real.exp (-x) =
      Real.cosh x - Real.sinh x :=
    (Real.cosh_sub_sinh x).symm
  have hProd : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    2 * Real.exp (-x) * Real.sinh x =
        Real.exp (-x) * (Real.exp x - Real.exp (-x)) := by
      rw [hPlus, hMinus]
      ring
    _ = 1 - (Real.exp (-x)) ^ 2 := by
      rw [mul_sub, hProd]
      ring

/-- Exact true two-circle Fourier transfer coefficient B, after
solving the Wronskian formula, at an arbitrary positive physical
frequency m and positive collar log width L. -/
theorem geometric_twoCircle_transfer_weight
    (m L : ℝ) (hm : 0 < m) (hL : 0 < L) :
    let q := Real.exp (-(m*L))
    m / Real.sinh (m*L) =
      2*m*q / (1-q^2) := by
  dsimp only
  let q : ℝ := Real.exp (-(m*L))
  have hx : 0 < m*L := mul_pos hm hL
  have hSinh : 0 < Real.sinh (m*L) :=
    Real.sinh_pos_iff.mpr hx
  have hqpos : 0 < q := Real.exp_pos _
  have hqlt : q < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have hden : 0 < 1-q^2 := by
    have hmul := mul_pos (sub_pos.mpr hqlt)
      (add_pos hqpos (by norm_num : (0 : ℝ) < 1))
    nlinarith
  have hS : 2*q*Real.sinh (m*L) = 1-q^2 :=
    exp_neg_two_mul_sinh (m*L)
  apply (div_eq_div_iff (ne_of_gt hSinh) (ne_of_gt hden)).mpr
  calc
    m*(1-q^2) = m*(2*q*Real.sinh (m*L)) := by rw [hS]
    _ = (2*m*q)*Real.sinh (m*L) := by ring

/-- The other physical annulus factor A is a full extra radial
decay q smaller than the composed transfer B. -/
theorem geometric_twoCircle_diagonal_weight
    (m L : ℝ) (hm : 0 < m) (hL : 0 < L) :
    let q := Real.exp (-(m*L))
    m*Real.exp (-(m*L))/Real.sinh (m*L) =
      2*m*q^2/(1-q^2) := by
  dsimp only
  let q : ℝ := Real.exp (-(m*L))
  have hB : m/Real.sinh (m*L) = 2*m*q/(1-q^2) :=
    geometric_twoCircle_transfer_weight m L hm hL
  calc
    m*q/Real.sinh (m*L) =
        (m/Real.sinh (m*L))*q := by ring
    _ = (2*m*q/(1-q^2))*q := by rw [hB]
    _ = 2*m*q^2/(1-q^2) := by ring

/-- The scalar q occurring in the ORIGINAL geometric annulus
is exactly epsilon^|n| for the physical radius ratio
epsilon=exp(a-b), including the negative Fourier frequencies. -/
theorem geometric_fourier_radial_power
    (a b : ℝ) (n : ℤ) :
    Real.exp (-(frequency n*(b-a))) =
      (Real.exp (a-b)) ^ n.natAbs := by
  rw [← Real.exp_nat_mul]
  congr 1
  dsimp [frequency]
  ring

end ArithCoh.Archimedean.WentworthFourier
end
