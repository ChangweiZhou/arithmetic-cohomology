module

public import RequestProject.Jorgenson.ForwardBiellipticQuotients
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Exact arithmetic of the two elliptic quotients' branch configurations

The polynomial root discriminants show that precisely the minus quotient
acquires a double root as t -> 0. The Legendre cross-ratios supply exact
algebraic modular-j expressions. Identification with the geometric
j-invariants follows mathematically from the ordinary elliptic
Legendre classification; that identification is not silently assumed
as a Lean theorem.

A specialization of the classical modular polynomial Phi_2 detects the
2-isogeny between the elliptic normalization and the surviving quotient.
These source-level proof drafts have not been run by the Lean kernel.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardHyperelliptic

/-- Product of squared pairwise differences for roots t,1,4. -/
def plusRootDiscriminant (t : ℂ) : ℂ :=
  (t - 1) ^ 2 * (t - 4) ^ 2 * ((1 : ℂ) - 4) ^ 2

/-- Product of squared pairwise differences for roots 0,t,1,4. -/
def minusRootDiscriminant (t : ℂ) : ℂ :=
  (0 - t) ^ 2 * ((0 : ℂ) - 1) ^ 2 * ((0 : ℂ) - 4) ^ 2 *
    (t - 1) ^ 2 * (t - 4) ^ 2 * ((1 : ℂ) - 4) ^ 2

theorem plusRootDiscriminant_factor (t : ℂ) :
    plusRootDiscriminant t = 9 * (t - 1) ^ 2 * (t - 4) ^ 2 := by
  unfold plusRootDiscriminant
  ring

theorem minusRootDiscriminant_factor (t : ℂ) :
    minusRootDiscriminant t = 144 * t ^ 2 * (t - 1) ^ 2 * (t - 4) ^ 2 := by
  unfold minusRootDiscriminant
  ring

theorem plusRootDiscriminant_at_node :
    plusRootDiscriminant 0 = 144 := by
  norm_num [plusRootDiscriminant]

theorem minusRootDiscriminant_at_node :
    minusRootDiscriminant 0 = 0 := by
  norm_num [minusRootDiscriminant]

/-- Legendre cross-ratio of the surviving cubic (t,1,4). -/
def plusLegendreParameter (t : ℂ) : ℂ := (1 - t) / (4 - t)

/-- Legendre cross-ratio of the degenerating quartic (0,t,1,4). -/
def minusLegendreParameter (t : ℂ) : ℂ := 3 * t / (4 - t)

theorem plusLegendreParameter_at_node :
    plusLegendreParameter 0 = 1 / 4 := by
  norm_num [plusLegendreParameter]

theorem minusLegendreParameter_at_node :
    minusLegendreParameter 0 = 0 := by
  norm_num [minusLegendreParameter]

/-- Polynomial numerator of 1-lambda+lambda² for plus quotient. -/
theorem plusLegendre_numerator (t : ℂ) :
    (4 - t) ^ 2 - (1 - t) * (4 - t) + (1 - t) ^ 2 =
      t ^ 2 - 5 * t + 13 := by
  ring

/-- Polynomial numerator of 1-lambda+lambda² for minus quotient. -/
theorem minusLegendre_numerator (t : ℂ) :
    (4 - t) ^ 2 - (3 * t) * (4 - t) + (3 * t) ^ 2 =
      13 * t ^ 2 - 20 * t + 16 := by
  ring

/-- Explicit classical Legendre j formula after cross-ratio substitution. -/
def plusJExpression (t : ℂ) : ℂ :=
  256 * (t ^ 2 - 5 * t + 13) ^ 3 /
    (9 * (t - 4) ^ 2 * (t - 1) ^ 2)

/-- Degenerating j expression has a pole of order two at the node. -/
def minusJExpression (t : ℂ) : ℂ :=
  16 * (13 * t ^ 2 - 20 * t + 16) ^ 3 /
    (9 * t ^ 2 * (t - 4) ^ 2 * (t - 1) ^ 2)

theorem plusJExpression_at_node :
    plusJExpression 0 = (35152 / 9 : ℂ) := by
  norm_num [plusJExpression]

/-- Exact removal of the degree-two pole, for punctured t. -/
theorem minusJExpression_mul_sq (t : ℂ)
    (ht : t ≠ 0) (ht1 : t ≠ 1) (ht4 : t ≠ 4) :
    t ^ 2 * minusJExpression t =
      16 * (13 * t ^ 2 - 20 * t + 16) ^ 3 /
        (9 * (t - 4) ^ 2 * (t - 1) ^ 2) := by
  unfold minusJExpression
  have h1 : (t - 1 : ℂ) ≠ 0 := sub_ne_zero.mpr ht1
  have h4 : (t - 4 : ℂ) ≠ 0 := sub_ne_zero.mpr ht4
  field_simp [ht, h1, h4]
  <;> ring

/-- Leading Laurent coefficient: t² j_minus(t) -> 4096/9. -/
theorem minusJ_leading_coefficient :
    16 * (13 * (0 : ℂ) ^ 2 - 20 * 0 + 16) ^ 3 /
      (9 * (0 - 4) ^ 2 * (0 - 1) ^ 2) = 4096 / 9 := by
  norm_num

/-- Classical modular polynomial Phi_2(X,Y) for cyclic 2-isogeny. -/
def modularPolynomialTwo (X Y : ℚ) : ℚ :=
  X ^ 3 + Y ^ 3 - X ^ 2 * Y ^ 2 +
    1488 * X * Y * (X + Y) - 162000 * (X ^ 2 + Y ^ 2) +
    40773375 * X * Y + 8748000000 * (X + Y) -
    157464000000000

/-- The normalization's j and the surviving quotient's j obey Phi_2=0.
The actual 2-isogeny is given explicitly by (x,v) -> (x²,xv) above. -/
theorem normalization_quotient_modular_relation :
    modularPolynomialTwo (1556068 / 81) (35152 / 9) = 0 := by
  norm_num [modularPolynomialTwo]

end ArithCoh.Jorgenson.ForwardHyperelliptic
