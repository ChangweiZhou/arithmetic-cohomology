module

public import RequestProject.Jorgenson.ForwardHyperellipticAReciprocal
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Integral symplectic involution and the mixed-period congruence

For C_t : y²=(x²-t)(1-x²)(4-x²), the involution (x,y) ↦ (-x,y)
acts on globally normalized holomorphic differentials. With the
vanishing-cycle orientation opposite to ForwardHyperellipticAPeriods,
the pullback sends ηvan ↦ -ηvan-ηell and ηell ↦ ηell.

If the geometric A-cycle action is A0 ↦ -A0, A1 ↦ A1-A0,
symplectic intersection forces σ B1=B1+p A0+q A1 (p,q∈Z).
Taking its ηvan period gives 2Ω01+Ω11=-p ∈ Z.

This source proves the exact coefficient algebra and scalar period
constraint, but NOT the unformalized topological A-cycle action.
No axiom/sorry declarations; Lean compilation is not available.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardHumbert

/-- Reoriented globally normalized vanishing form on the explicit
hyperelliptic family. X,Y stand for the two global holomorphic forms. -/
def flippedVanishingForm (alpha gamma X Y : ℂ) : ℂ :=
  -(X / alpha + Y / (2 * gamma))

/-- Globally normalized surviving elliptic form. -/
def survivingEllipticForm (gamma Y : ℂ) : ℂ := Y / gamma

/-- Exact action under (X,Y) ↦ (-X,Y), the hyperelliptic involution. -/
theorem sigma_flippedVanishingForm (alpha gamma X Y : ℂ)
    (ha : alpha ≠ 0) (hg : gamma ≠ 0) :
    flippedVanishingForm alpha gamma (-X) Y =
      -flippedVanishingForm alpha gamma X Y -
      survivingEllipticForm gamma Y := by
  unfold flippedVanishingForm survivingEllipticForm
  field_simp [ha, hg]
  <;> ring

/-- The integral B-cycle coefficients follow from intersection with
σA0=-A0 and σA1=A1-A0. Precisely, the two intersection equations
force the B-part of σB1 to equal B1, leaving only integral A-shear. -/
theorem sigma_B1_integral_coefficients (r s : ℤ)
    (h0 : -r = 0) (h1 : s - r = 1) :
    r = 0 ∧ s = 1 := by
  constructor <;> linarith

/-- Upper off-diagonal entry of MΩ-ΩMᵀ for M=[[-1,-1],[0,1]],
where Ω=[[w,c],[c,B]]. -/
def sigmaMixedDefect (B c : ℂ) : ℂ := -c - B - c

theorem sigmaMixedDefect_eq (B c : ℂ) :
    sigmaMixedDefect B c = -(B + 2 * c) := by
  unfold sigmaMixedDefect
  ring

/-- The involution identity on the B1 period, given an actual integer
A-shear coefficient p, forces the mixed period's discrete shift. -/
theorem sigma_mixed_period_shift (B c : ℂ) (p : ℤ)
    (hperiod : -c - B = c + (p : ℂ)) :
    2 * c + B = -(p : ℂ) := by
  calc
    2 * c + B = (c + (p : ℂ)) - (-c - B) - (p : ℂ) := by ring
    _ = -(p : ℂ) := by rw [hperiod]; ring

/-- The geometric period lies on the integral half-shear Humbert locus,
not necessarily at c=-B/2 exactly. -/
theorem sigma_mixed_period_half_integer (B c : ℂ) (p : ℤ)
    (hperiod : -c - B = c + (p : ℂ)) :
    c = -B / 2 - (p : ℂ) / 2 := by
  have h := sigma_mixed_period_shift B c p hperiod
  calc
    c = (2 * c + B - B) / 2 := by ring
    _ = (-(p : ℂ) - B) / 2 := by rw [h]
    _ = -B / 2 - (p : ℂ) / 2 := by ring

end ArithCoh.Jorgenson.ForwardHumbert
