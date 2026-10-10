module

public import RequestProject.Archimedean.WentworthConstants_Defs

/-!
# Wentworth constants — bosonization shape (split part 3 of 4)

The bosonization formula's constant part: the analytic data structure, the
two named analytic hypotheses (2008 (1.1) and the addendum's `a(g)`-form),
and the proved constant bookkeeping (multiplicative ↔ additive log form,
Faltings' `δ(M)` via `a(g)`).

Assembly: `RequestProject.Archimedean.WentworthConstants` re-exports this.
The deep analytic content (theta functions, analytic torsion, spectral
analysis) stays as named hypotheses — never `sorry`.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.Wentworth

variable (ζd : ℝ)

/-- The analytic data entering the bosonization formulas: Faltings'
`δ(M)`, the regularized determinant `det* Δ(M, Arak.)`, the Arakelov area,
the theta factor `λ(M)`, and `det Im Ω`. -/
structure BosonizationData where
  /-- Genus `g ≥ 1`. -/
  g : ℕ
  /-- Faltings' delta invariant `δ(M)`. -/
  faltingsDelta : ℝ
  /-- `det* Δ(M, Arak.)`, the regularized determinant of the Arakelov Laplacian. -/
  detStarLaplacian : ℝ
  detStar_pos : 0 < detStarLaplacian
  /-- Arakelov area of `M`. -/
  arakelovArea : ℝ
  area_pos : 0 < arakelovArea
  /-- The theta factor `λ(M)`. -/
  thetaFactor : ℝ
  thetaFactor_pos : 0 < thetaFactor
  /-- `det Im Ω`, determinant of the imaginary part of the period matrix. -/
  detImOmega : ℝ
  detImOmega_pos : 0 < detImOmega

/-- Wentworth 2008, equation (1.1): the `c_g` defining relation
`δ(M) = c_g − 6·log(det*Δ / Area)`.
NAMED ANALYTIC HYPOTHESIS: the spectral analysis of the Arakelov Laplacian. -/
def bosonizationCgRelation (B : BosonizationData) (ζd : ℝ) : Prop :=
  B.faltingsDelta
    = wCg ζd B.g - 6 * Real.log (B.detStarLaplacian / B.arakelovArea)

/-- Addendum §3: the `a(g)`-form of the bosonization identity,
`(2π)^{g+1}·λ(M)^{3/2}·e^{a(g)/4} = e^{−δ(M)/4}·(det Im Ω)^{−3/2}`.
NAMED ANALYTIC HYPOTHESIS: theta functions, analytic torsion, Faltings
insertion. -/
def bosonizationAgIdentity (B : BosonizationData) (ζd : ℝ) : Prop :=
  (2 * Real.pi) ^ ((B.g : ℝ) + 1) * B.thetaFactor ^ ((3 / 2 : ℝ))
      * Real.exp (deligneAg ζd B.g / 4)
    = Real.exp (-B.faltingsDelta / 4) * B.detImOmega ^ ((-3 / 2 : ℝ))

/-- Constant bookkeeping: the multiplicative `a(g)`-bosonization identity is
equivalent to its additive log form
`a(g) + 4(g+1)·log(2π) + δ(M) + 6·log(λ(M)·det Im Ω) = 0`
(addendum §3, line after the displayed identity). -/
theorem bosonization_log_form (B : BosonizationData) (ζd : ℝ)
    (h : bosonizationAgIdentity B ζd) :
    deligneAg ζd B.g + 4 * ((B.g : ℝ) + 1) * Real.log (2 * Real.pi)
      + B.faltingsDelta + 6 * Real.log (B.thetaFactor * B.detImOmega) = 0 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have e1 : Real.log ((2 * Real.pi) ^ ((B.g : ℝ) + 1) * B.thetaFactor ^ ((3 / 2 : ℝ))
        * Real.exp (deligneAg ζd B.g / 4))
      = ((B.g : ℝ) + 1) * Real.log (2 * Real.pi)
        + (3 / 2) * Real.log B.thetaFactor + deligneAg ζd B.g / 4 := by
    rw [Real.log_mul
        (ne_of_gt (mul_pos (Real.rpow_pos_of_pos h2pi _)
          (Real.rpow_pos_of_pos B.thetaFactor_pos _)))
        (ne_of_gt (Real.exp_pos _)),
      Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos h2pi _))
        (ne_of_gt (Real.rpow_pos_of_pos B.thetaFactor_pos _)),
      Real.log_rpow h2pi, Real.log_rpow B.thetaFactor_pos, Real.log_exp]
  have e2 : Real.log (Real.exp (-B.faltingsDelta / 4) * B.detImOmega ^ ((-3 / 2 : ℝ)))
      = -B.faltingsDelta / 4 + (-3 / 2) * Real.log B.detImOmega := by
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _))
        (ne_of_gt (Real.rpow_pos_of_pos B.detImOmega_pos _)),
      Real.log_exp, Real.log_rpow B.detImOmega_pos]
  have hlog := congrArg Real.log h
  rw [e1, e2] at hlog
  rw [Real.log_mul (ne_of_gt B.thetaFactor_pos) (ne_of_gt B.detImOmega_pos)]
  linarith

/-- Faltings' `δ(M)` expressed through Wentworth's `a(g)` (from the log form). -/
theorem faltings_delta_formula (B : BosonizationData) (ζd : ℝ)
    (h : bosonizationAgIdentity B ζd) :
    B.faltingsDelta = -deligneAg ζd B.g
      - 4 * ((B.g : ℝ) + 1) * Real.log (2 * Real.pi)
      - 6 * Real.log (B.thetaFactor * B.detImOmega) := by
  have hlog := bosonization_log_form B ζd h
  linarith

end ArithCoh.Archimedean.Wentworth
