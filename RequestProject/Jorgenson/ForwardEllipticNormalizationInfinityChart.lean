module

public import RequestProject.Jorgenson.ForwardHyperellipticNodalGeometry
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Original elliptic normalization: second infinity chart and differential transport

The actual central fiber C₀ of the genus-two degeneration normalizes
on its affine locus to E: v²=(1-x²)(4-x²), with y=xv.
This module constructs the *degree-four* infinity chart of E:

  u=1/x, w=v/x², w²=(u²-1)(4u²-1).

It is DIFFERENT from the degree-six genus-two smooth-fiber chart
w=y/x³. The two charts are compatible under y=xv away from x=0.

The original elliptic holomorphic differential dx/v and limiting
third-kind differential dx/(xv) transport, respectively, as
  -du/w and -u du/w.

This constructs a concrete missing local compatibility needed for
the normalized period and residue calculation. Global proper
gluing, homology-cycle marking, Fay asymptotics and spin transport
remain open. Source-level Lean only; no compilation or CI.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardHyperelliptic

def ellipticNormalizationEquation (x v : ℂ) : ℂ :=
  v ^ 2 - ellipticQuartic x

def ellipticNormalizationInfinityQuartic (u : ℂ) : ℂ :=
  (u ^ 2 - 1) * (4 * u ^ 2 - 1)

def ellipticNormalizationInfinityEquation (u w : ℂ) : ℂ :=
  w ^ 2 - ellipticNormalizationInfinityQuartic u

/-- Polynomial identity under the literal degree-four coordinate
transition u=1/x, w=v/x². -/
theorem ellipticNormalization_infinity_chart_transition
    (x v : ℂ) (hx : x ≠ 0) :
    ellipticNormalizationEquation x v / x ^ 4 =
      ellipticNormalizationInfinityEquation (1 / x) (v / x ^ 2) := by
  unfold ellipticNormalizationEquation ellipticQuartic
    ellipticNormalizationInfinityEquation ellipticNormalizationInfinityQuartic
  field_simp [hx]
  ring

theorem ellipticNormalization_infinity_on_curve
    (x v : ℂ) (hx : x ≠ 0)
    (hE : ellipticNormalizationEquation x v = 0) :
    ellipticNormalizationInfinityEquation (1 / x) (v / x ^ 2) = 0 := by
  rw [← ellipticNormalization_infinity_chart_transition x v hx, hE]
  simp

/-- The two infinity points of E have local w-values ±1. -/
theorem ellipticNormalizationInfinityQuartic_at_zero :
    ellipticNormalizationInfinityQuartic 0 = 1 := by
  norm_num [ellipticNormalizationInfinityQuartic]

theorem ellipticNormalizationInfinity_plus :
    ellipticNormalizationInfinityEquation 0 1 = 0 := by
  norm_num [ellipticNormalizationInfinityEquation,
    ellipticNormalizationInfinityQuartic]

theorem ellipticNormalizationInfinity_minus :
    ellipticNormalizationInfinityEquation 0 (-1) = 0 := by
  norm_num [ellipticNormalizationInfinityEquation,
    ellipticNormalizationInfinityQuartic]

/-- The vertical Jacobian is nonzero at each infinity point, so the
two elliptic ends have distinct nonsingular local w-charts. -/
theorem ellipticNormalizationInfinity_wJacobian_ne_zero (w : ℂ)
    (hw : ellipticNormalizationInfinityEquation 0 w = 0) :
    2 * w ≠ 0 := by
  have hs : w ^ 2 = (1 : ℂ) := by
    have h := (sub_eq_zero.mp hw :
      w ^ 2 = ellipticNormalizationInfinityQuartic 0)
    simpa only [ellipticNormalizationInfinityQuartic_at_zero] using h
  have hne : w ≠ 0 := by
    intro hw0
    have hz : (0 : ℂ) = 1 := by simpa [hw0] using hs
    norm_num at hz
  exact mul_ne_zero (by norm_num) hne

def ellipticDifferentialAffine (x v : ℂ) : ℂ := 1 / v
def ellipticDifferentialInfinity (u w : ℂ) : ℂ := -1 / w

def thirdKindAffineCoefficient (x v : ℂ) : ℂ := 1 / (x * v)
def thirdKindInfinityCoefficient (u w : ℂ) : ℂ := -u / w

/-- Genuine elliptic ω=dx/v transforms to -du/w on the overlap. -/
theorem ellipticDifferential_transition (u w : ℂ)
    (hu : u ≠ 0) (hw : w ≠ 0) :
    (-1 / u ^ 2) * ellipticDifferentialAffine (1 / u) (w / u ^ 2) =
      ellipticDifferentialInfinity u w := by
  unfold ellipticDifferentialAffine ellipticDifferentialInfinity
  field_simp [hu, hw]
  ring

/-- Genuine third-kind dx/(xv) transforms to -u du/w, making it
regular at the two points at infinity and preserving its node poles. -/
theorem thirdKindDifferential_transition (u w : ℂ)
    (hu : u ≠ 0) (hw : w ≠ 0) :
    (-1 / u ^ 2) * thirdKindAffineCoefficient (1 / u) (w / u ^ 2) =
      thirdKindInfinityCoefficient u w := by
  unfold thirdKindAffineCoefficient thirdKindInfinityCoefficient
  field_simp [hu, hw]
  ring

theorem ellipticDifferentialInfinity_plus :
    ellipticDifferentialInfinity 0 1 = -1 := by
  norm_num [ellipticDifferentialInfinity]

theorem ellipticDifferentialInfinity_minus :
    ellipticDifferentialInfinity 0 (-1) = 1 := by
  norm_num [ellipticDifferentialInfinity]

theorem thirdKindInfinity_at_both_points :
    thirdKindInfinityCoefficient 0 1 = 0 ∧
    thirdKindInfinityCoefficient 0 (-1) = 0 := by
  norm_num [thirdKindInfinityCoefficient]

/-- The smooth-fiber degree-six coordinate w=y/x³ and normalized
degree-four coordinate w=v/x² agree EXACTLY when y=xv, away from x=0.
Thus the elliptic limiting coordinate does not acquire a spurious
factor of x in the normalizing map. -/
theorem hyperelliptic_to_elliptic_infinity_coefficient
    (x v : ℂ) (hx : x ≠ 0) :
    (x * v) / x ^ 3 = v / x ^ 2 := by
  field_simp [hx]
  ring

end ArithCoh.Jorgenson.ForwardHyperelliptic
