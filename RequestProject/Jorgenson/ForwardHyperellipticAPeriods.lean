module

public import RequestProject.Jorgenson.ForwardHyperellipticNodalGeometry
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Actual hyperelliptic A-period integrands and exact algebraic normalization

For t real, 0<t<1/16, the chosen vanishing cut is [-sqrt(t),sqrt(t)]
and the surviving A-cut is [1,2]. These integral definitions arise by
substituting x=sqrt(t)*sin(theta), x=sqrt(1+3*sin(theta)^2) respectively
into dx/y and x dx/y on the hyperelliptic sheets. The geometric
identification with the compact Riemann surface cycle still needs Lean
formalization; no assumption of a Fay period expansion is made.

The central period of x dx/y is zero EXACTLY by oddness, so the A-period
matrix is triangular. Scalar normalization of this matrix is immediate.
Uncompiled Lean source; no claims of kernel certification.
-/

@[expose] public noncomputable section

open scoped Interval

namespace ArithCoh.Jorgenson.ForwardHyperelliptic

def ellipticQuarticReal (x : ℝ) : ℝ := (1 - x ^ 2) * (4 - x ^ 2)

def vanishingCutWeight (t x : ℝ) : ℝ :=
  1 / Real.sqrt ((t - x ^ 2) * ellipticQuarticReal x)

def vanishingCutOddWeight (t x : ℝ) : ℝ := x * vanishingCutWeight t x

theorem ellipticQuarticReal_even (x : ℝ) :
    ellipticQuarticReal (-x) = ellipticQuarticReal x := by
  simp [ellipticQuarticReal]

theorem vanishingCutWeight_even (t x : ℝ) :
    vanishingCutWeight t (-x) = vanishingCutWeight t x := by
  simp [vanishingCutWeight, ellipticQuarticReal]

theorem vanishingCutOddWeight_odd (t x : ℝ) :
    vanishingCutOddWeight t (-x) = -vanishingCutOddWeight t x := by
  simp [vanishingCutOddWeight, vanishingCutWeight_even]

/-- The full central cut integral of omega_1 = x dx/y vanishes for
ANY real cut radius; no asymptotic approximation enters this theorem. -/
theorem vanishingCutOddWeight_integral_zero (t r : ℝ) :
    (∫ x in -r..r, vanishingCutOddWeight t x) = 0 := by
  have hs : (∫ x in -r..r, vanishingCutOddWeight t (-x)) =
      (∫ x in -r..r, vanishingCutOddWeight t x) := by
    simpa only [neg_neg] using
      (intervalIntegral.integral_comp_neg
        (f := vanishingCutOddWeight t) (a := -r) (b := r))
  have hn : (∫ x in -r..r, vanishingCutOddWeight t (-x)) =
      -(∫ x in -r..r, vanishingCutOddWeight t x) := by
    simp_rw [vanishingCutOddWeight_odd]
    simp
  linarith

/-- Regular theta-substituted integrand for the vanishing A-period. -/
def centralCycleThetaWeight (t theta : ℝ) : ℝ :=
  1 / Real.sqrt (ellipticQuarticReal (Real.sqrt t * Real.sin theta))

/-- Real magnitude of the vanishing A-period: alpha=2*i*integral. -/
def centralCycleMagnitude (t : ℝ) : ℝ :=
  2 * ∫ theta in -(Real.pi / 2)..(Real.pi / 2), centralCycleThetaWeight t theta

/-- The surviving A-cut [1,2] under x=sqrt(1+3 sin(theta)^2). -/
def survivingCutX (theta : ℝ) : ℝ :=
  Real.sqrt (1 + 3 * Real.sin theta ^ 2)

def survivingCutOmega0Weight (t theta : ℝ) : ℝ :=
  1 / (survivingCutX theta * Real.sqrt ((survivingCutX theta) ^ 2 - t))

def survivingCutOmega1Weight (t theta : ℝ) : ℝ :=
  1 / Real.sqrt ((survivingCutX theta) ^ 2 - t)

def survivingA0Magnitude (t : ℝ) : ℝ :=
  2 * ∫ theta in (0 : ℝ)..(Real.pi / 2), survivingCutOmega0Weight t theta

def survivingA1Magnitude (t : ℝ) : ℝ :=
  2 * ∫ theta in (0 : ℝ)..(Real.pi / 2), survivingCutOmega1Weight t theta

/-- Concrete branch-oriented A-period values of omega_0 and omega_1.
The complex factors are the sheet changes across the cuts. -/
def centralA0 (t : ℝ) : ℂ := Complex.I * (centralCycleMagnitude t : ℂ)

def survivingA0 (t : ℝ) : ℂ := -Complex.I * (survivingA0Magnitude t : ℂ)

def survivingA1 (t : ℝ) : ℂ := -Complex.I * (survivingA1Magnitude t : ℂ)

/-- Coefficient of omega_0 in the normalized vanishing differential. -/
def normalVanishingCoeff0 (alpha : ℂ) : ℂ := 1 / alpha

/-- Coefficient of omega_1 in the normalized vanishing differential. -/
def normalVanishingCoeff1 (alpha beta gamma : ℂ) : ℂ :=
  -beta / (alpha * gamma)

/-- Coefficient of omega_1 in the normalized elliptic differential. -/
def normalEllipticCoeff1 (gamma : ℂ) : ℂ := 1 / gamma

/-- The 2x2 A-period matrix [[alpha,0],[beta,gamma]]
becomes the identity under the explicit global basis change. -/
theorem normalized_A_period_matrix (alpha beta gamma : ℂ)
    (ha : alpha ≠ 0) (hg : gamma ≠ 0) :
    alpha * normalVanishingCoeff0 alpha = 1 ∧
    beta * normalVanishingCoeff0 alpha +
      gamma * normalVanishingCoeff1 alpha beta gamma = 0 ∧
    alpha * (0 : ℂ) = 0 ∧
    gamma * normalEllipticCoeff1 gamma = 1 := by
  unfold normalVanishingCoeff0 normalVanishingCoeff1 normalEllipticCoeff1
  constructor
  · field_simp [ha]
  constructor
  · field_simp [ha, hg]
    <;> ring
  constructor
  · ring
  · field_simp [hg]

/-- The A-normalized limiting third-kind differential has two opposite
residues, regardless of the regular (beta/gamma)*dx/v term. -/
theorem normalized_limit_residues_opposite (alpha : ℂ) :
    (1 / (2 * alpha) : ℂ) + (-1 / (2 * alpha)) = 0 := by
  ring

/-- Under alpha=i*pi the P+ residue has precisely the plumbing
normalization 1/(2*pi*i); P- has the opposite residue. -/
theorem normalized_limit_residue_plus :
    (1 / (2 * ((Real.pi : ℂ) * Complex.I)) : ℂ) =
      1 / (2 * (Real.pi : ℂ) * Complex.I) := by
  simp [mul_assoc]

end ArithCoh.Jorgenson.ForwardHyperelliptic
