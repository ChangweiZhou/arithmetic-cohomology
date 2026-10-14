module

public import RequestProject.Jorgenson.ForwardOriginalEllipticAuxiliaryZetaCore
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! The original positive-real power scaling and actual raw/auxiliary equality in Re(s)>1. Genuine near-zero continuation is a separate obligation. The scaling body has a separately preserved same-statement API repair. -/

@[expose] public noncomputable section

open Complex Set Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus

/-- Complex-positive real scaling identity, with NO unjustified
general complex logarithm product rule. Both real bases are >0:
  ((4*pi)/b)^(-s) = b^s*(4*pi)^(-s). -/
theorem originalEllipticRawAreaPowerScaling
    (b : ℝ) (hb : 0 < b) (s : ℂ) :
    (((4*Real.pi/b : ℝ) : ℂ)^(-s)) =
      ((b : ℂ)^s) * ((4*(Real.pi : ℂ))^(-s)) := by
  have hscale : (0 : ℝ) ≤ 4*Real.pi/b := by positivity
  have hbase :
      (((4*Real.pi/b : ℝ) : ℂ)) * (b : ℂ) =
        4*(Real.pi : ℂ) := by
    calc
      _ = (((4*Real.pi/b)*b : ℝ) : ℂ) :=
        (Complex.ofReal_mul _ _).symm
      _ = ((4*Real.pi : ℝ) : ℂ) :=
        congrArg Complex.ofReal (div_mul_cancel₀ _ hb.ne')
      _ = 4*(Real.pi : ℂ) := by
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hproduct := Complex.mul_cpow_ofReal_nonneg hscale hb.le (-s)
  rw [hbase, Complex.cpow_neg (b : ℂ) s] at hproduct
  have hbn : (b : ℂ)^s ≠ 0 :=
    (Complex.cpow_ne_zero_iff).mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr hb.ne'))
  calc
    (((4*Real.pi/b : ℝ) : ℂ)^(-s)) =
        ((((4*Real.pi/b : ℝ) : ℂ)^(-s)) * ((b : ℂ)^s)⁻¹) *
          (b : ℂ)^s := by
      rw [mul_assoc, inv_mul_cancel₀ hbn, mul_one]
    _ = ((4*(Real.pi : ℂ))^(-s)) * (b : ℂ)^s := by
      rw [← hproduct]
    _ = ((b : ℂ)^s) * ((4*(Real.pi : ℂ))^(-s)) := mul_comm _ _

/-- Independently constructed RAW and AREA ONE zetas agree in their
common complex Dirichlet half-plane after TRUE metric scaling. -/
theorem originalScalarZeta_eq_areaOneZeta_onDirichlet
    (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : 1 < s.re) :
    originalEllipticScalarZeta a b hb s =
      (b : ℂ)^s * originalAreaOneRegularizedZeta a b hb s := by
  have hs0 : s ≠ 0 := by
    intro hz
    rw [hz] at hs
    norm_num at hs
  rw [originalScalarZeta_eq_areaOneCompleted a b hb hs,
    originalAreaOneRegularizedZeta_eq_completed a b hb hs0,
    originalEllipticRawAreaPowerScaling b hb s]
  ring

end ArithCoh.Jorgenson.ForwardElliptic
end
