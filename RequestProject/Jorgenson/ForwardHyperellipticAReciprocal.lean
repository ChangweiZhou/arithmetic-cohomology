module

public import RequestProject.Jorgenson.ForwardHyperellipticAPeriods
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Nlinarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact rational change of variables relating two A-periods of C_t

The central and surviving A-period integrals are exchanged by
u=1/(sqrt(4-t)*v) after the substitution u=tan(theta). The
reciprocal-radicand identity is proved here over the real field;
the corresponding improper-integral change-of-variables theorem
and homology interpretation are mathematical, not yet Lean-compiled.

For the explicit hyperelliptic family, beta=-alpha/2 exactly,
giving a half-integral normalized differential coefficient.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardHyperelliptic

/-- Central A-cycle tangent-coordinate radicand. -/
def centralTanRadicand (t u : ℝ) : ℝ :=
  (1 + (1-t)*u^2)*(4+(4-t)*u^2)

/-- Surviving A-cycle tangent-coordinate radicand. -/
def survivingTanRadicand (t v : ℝ) : ℝ :=
  (1+4*v^2)*(1-t+(4-t)*v^2)

/-- Exact reciprocal-rescaling identity after u=1/(sqrt(4-t)*v):
the Jacobian factor cancels the transformed square root. -/
theorem reciprocal_tan_radicand (t v : ℝ)
    (ht : 4-t ≠ 0) (hv : v ≠ 0) :
    (1+(1-t)/((4-t)*v^2))*(4+1/v^2)*((4-t)*v^4) =
      survivingTanRadicand t v := by
  unfold survivingTanRadicand
  field_simp [ht,hv]
  <;> ring

theorem centralTanRadicand_pos (t u : ℝ)
    (ht : 0 < t) (ht1 : t < 1) :
    0 < centralTanRadicand t u := by
  have h1 : 0 ≤ (1-t)*u^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (4-t)*u^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  unfold centralTanRadicand
  apply mul_pos <;> linarith

theorem survivingTanRadicand_pos (t v : ℝ)
    (ht : 0 < t) (ht1 : t < 1) :
    0 < survivingTanRadicand t v := by
  have h1 : 0 ≤ 4 * v^2 := by positivity
  have h2 : 0 ≤ (4-t)*v^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  unfold survivingTanRadicand
  apply mul_pos <;> linarith

/-- A-period normalization simplifies exactly under beta=-alpha/2.
This is independent of the smoothing parameter and has no log-error. -/
theorem normalized_vanishing_coeff1_of_symmetry
    (alpha gamma : ℂ) (ha : alpha ≠ 0) (hg : gamma ≠ 0) :
    normalVanishingCoeff1 alpha (-alpha/2) gamma =
      normalEllipticCoeff1 gamma / 2 := by
  unfold normalVanishingCoeff1 normalEllipticCoeff1
  field_simp [ha,hg]
  <;> ring

theorem normalized_vanishing_coeff0_of_symmetry
    (alpha : ℂ) (ha : alpha ≠ 0) :
    alpha * normalVanishingCoeff0 alpha = 1 := by
  unfold normalVanishingCoeff0
  field_simp [ha]

end ArithCoh.Jorgenson.ForwardHyperelliptic
