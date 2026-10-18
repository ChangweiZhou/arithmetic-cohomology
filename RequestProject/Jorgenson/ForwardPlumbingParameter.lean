module

public import RequestProject.Jorgenson.ForwardThetaMetricLog
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Jorgenson forward: exact period-parameter model and first correction

We do not assume the conclusion of Fay's plumbing theorem. This file
works with an explicitly constructed complex period block whose imaginary
normal coordinate increases by T/(4*pi). It proves the exact logarithmic
normalization and a genuine second-order Taylor bound from Mathlib's
logarithmic secant inequalities.

For an actual geometric plumbing family, a separate theorem must establish
that its period matrix is this model plus a controlled O(tau) error.

The authoring runtime does not have Lean/Lake. Proofs here are source
drafts and require kernel elaboration before integration.
-/

@[expose] public noncomputable section

open scoped Topology

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- The finite part of the Schur complement for a normal period length T. -/
def schurOffset (c T : ℝ) : ℝ := c + T / (4 * Real.pi)

/-- The dimensionless first-order perturbation in the logarithm. -/
def plumbingCorrection (c T : ℝ) : ℝ := 4 * Real.pi * c / T

/-- The exact algebraic factorization of the Schur offset. -/
theorem schurOffset_factor (c T : ℝ) (hT : T ≠ 0) :
    schurOffset c T =
      (T / (4 * Real.pi)) * (1 + plumbingCorrection c T) := by
  unfold schurOffset plumbingCorrection
  have hpi : (4 * Real.pi : ℝ) ≠ 0 :=
    mul_ne_zero (by norm_num) Real.pi_ne_zero
  field_simp [hT, hpi]
  <;> ring

/-- A genuine explicit quadratic bound for log(1+u), including u<0. -/
theorem log_one_add_quadratic_bound (u : ℝ)
    (hu : |u| ≤ (1 / 2 : ℝ)) :
    0 ≤ u - Real.log (1 + u) ∧
      u - Real.log (1 + u) ≤ 2 * u ^ 2 := by
  have hlower : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu).1
  have hpos : 0 < 1 + u := by linarith
  have hupper := Real.log_le_sub_one_of_pos hpos
  have hlow := Real.one_sub_inv_le_log_of_pos hpos
  have hfrac : u - Real.log (1 + u) ≤ u ^ 2 / (1 + u) := by
    calc
      u - Real.log (1 + u) ≤ u - (1 - (1 + u)⁻¹) := by linarith
      _ = u ^ 2 / (1 + u) := by
        field_simp [ne_of_gt hpos]
        <;> ring
  have hratio : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
    apply (div_le_iff₀ hpos).mpr
    have hfactor : (0 : ℝ) ≤ 1 + 2 * u := by linarith
    nlinarith [mul_nonneg (sq_nonneg u) hfactor]
  constructor
  · linarith
  · exact hfrac.trans hratio

/-- Exact log normalization for any real constant c, including negative c,
provided the normal period and Schur complement remain positive. -/
theorem log_schurOffset_factor (c T : ℝ)
    (hT : 0 < T) (hk : 0 < schurOffset c T) :
    Real.log (schurOffset c T) =
      -Real.log ((4 * Real.pi) / T) +
        Real.log (1 + plumbingCorrection c T) := by
  have hfour : (0 : ℝ) < 4 * Real.pi :=
    mul_pos (by norm_num) Real.pi_pos
  have hpart : 0 < T / (4 * Real.pi) := div_pos hT hfour
  have hfact := schurOffset_factor c T hT.ne'
  have hfactor : 0 < 1 + plumbingCorrection c T := by
    by_contra hh
    have hn : 1 + plumbingCorrection c T ≤ 0 := le_of_not_gt hh
    have hm : (T / (4 * Real.pi)) * (1 + plumbingCorrection c T) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpart.le hn
    rw [← hfact] at hm
    exact (not_le_of_gt hk) hm
  rw [hfact, Real.log_mul hpart.ne' hfactor.ne']
  rw [Real.log_div hT.ne' hfour.ne', Real.log_div hfour.ne' hT.ne']
  ring

/-- An elementary, explicit O(T^-2) bound (rather than an unspecified o(1)). -/
theorem log_schurOffset_quadratic_error (c T : ℝ)
    (hT : 0 < T) (hk : 0 < schurOffset c T)
    (hu : |plumbingCorrection c T| ≤ (1 / 2 : ℝ)) :
    |Real.log (schurOffset c T) + Real.log ((4 * Real.pi) / T) -
       plumbingCorrection c T| ≤
      2 * (plumbingCorrection c T) ^ 2 := by
  have hlog := log_one_add_quadratic_bound (plumbingCorrection c T) hu
  calc
    |Real.log (schurOffset c T) + Real.log ((4 * Real.pi) / T) -
         plumbingCorrection c T| =
        |Real.log (1 + plumbingCorrection c T) - plumbingCorrection c T| := by
          rw [log_schurOffset_factor c T hT hk]
          ring
    _ = plumbingCorrection c T - Real.log (1 + plumbingCorrection c T) := by
      rw [abs_of_nonpos (by linarith [hlog.1])]
      ring
    _ ≤ 2 * (plumbingCorrection c T) ^ 2 := hlog.2

/-- Exact imaginary normal block for the analytic plumbing *model*.
This makes no claim that a geometric family equals the model. -/
def normalPeriodModel (w₀ : ℂ) (T : ℝ) : ℂ :=
  ⟨w₀.re, w₀.im + T / (4 * Real.pi)⟩

theorem normalPeriodModel_im (w₀ : ℂ) (T : ℝ) :
    (normalPeriodModel w₀ T).im = w₀.im + T / (4 * Real.pi) := rfl

/-- Normalized theta norm of the explicit genus-two period model. -/
def plumbingThetaSquaredNorm (B c w₀ : ℂ) (a k₀ T : ℝ) : ℝ :=
  Real.sqrt (a * schurOffset k₀ T) *
    ‖∑' p : ℤ × ℤ,
      pinchingTerm B c (normalPeriodModel w₀ T) p.2 p.1‖ ^ 2

/-- Genuine genus-one reference theta norm. -/
def normalizationThetaSquaredNorm (B : ℂ) (a : ℝ) : ℝ :=
  Real.sqrt a * ‖jacobiTheta₂ 0 B‖ ^ 2

/-- Quantitative theta metric for the explicit plumbing period model,
with the exact (not asymptotic) log Schur correction.
The hypotheses are geometric positivity, lower-theta nonvanishing and
an *explicitly checked* smallness inequality for the Gaussian remainder. -/
theorem plumbingThetaMetric_log_bound
    (B c w₀ : ℂ) (a d k₀ T : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw₀ : w₀.im = a * d ^ 2 + k₀)
    (ha : 0 < a) (hT : 0 < T) (hk : 0 < schurOffset k₀ T)
    (hz : jacobiTheta₂ 0 B ≠ 0)
    (hsmall : 2 * thetaRemainderRadius a (schurOffset k₀ T) ≤
      ‖jacobiTheta₂ 0 B‖) :
    |-(Real.log (plumbingThetaSquaredNorm B c w₀ a k₀ T)) +
       Real.log (normalizationThetaSquaredNorm B a) -
       Real.log ((4 * Real.pi) / T) / 2 +
       Real.log (1 + plumbingCorrection k₀ T) / 2| ≤
      4 * thetaRemainderRadius a (schurOffset k₀ T) /
        ‖jacobiTheta₂ 0 B‖ := by
  have hw : (normalPeriodModel w₀ T).im =
      a * d ^ 2 + schurOffset k₀ T := by
    rw [normalPeriodModel_im, hw₀]
    unfold schurOffset
    ring
  have hmetric := pinchingThetaMetric_log_bound
    B c (normalPeriodModel w₀ T) a d (schurOffset k₀ T)
    hB hc hw ha hk hz hsmall
  rw [log_schurOffset_factor k₀ T hT hk] at hmetric
  unfold plumbingThetaSquaredNorm normalizationThetaSquaredNorm
  convert hmetric using 1 <;> ring


/-- The first nontrivial 1/T correction, with an explicit quadratic
remainder. In particular, the error bound depends only on the proven
theta Fourier--Jacobi estimate and the real logarithmic inequality. -/
theorem plumbingThetaMetric_first_correction
    (B c w₀ : ℂ) (a d k₀ T : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw₀ : w₀.im = a * d ^ 2 + k₀)
    (ha : 0 < a) (hT : 0 < T) (hk : 0 < schurOffset k₀ T)
    (hz : jacobiTheta₂ 0 B ≠ 0)
    (hsmall : 2 * thetaRemainderRadius a (schurOffset k₀ T) ≤
      ‖jacobiTheta₂ 0 B‖)
    (hu : |plumbingCorrection k₀ T| ≤ (1 / 2 : ℝ)) :
    |-(Real.log (plumbingThetaSquaredNorm B c w₀ a k₀ T)) +
       Real.log (normalizationThetaSquaredNorm B a) -
       Real.log ((4 * Real.pi) / T) / 2 +
       plumbingCorrection k₀ T / 2| ≤
      4 * thetaRemainderRadius a (schurOffset k₀ T) /
        ‖jacobiTheta₂ 0 B‖ + (plumbingCorrection k₀ T) ^ 2 := by
  let u : ℝ := plumbingCorrection k₀ T
  let A : ℝ := -(Real.log (plumbingThetaSquaredNorm B c w₀ a k₀ T)) +
    Real.log (normalizationThetaSquaredNorm B a) -
    Real.log ((4 * Real.pi) / T) / 2
  let err : ℝ := 4 * thetaRemainderRadius a (schurOffset k₀ T) /
    ‖jacobiTheta₂ 0 B‖
  have hmetric : |A + Real.log (1 + u) / 2| ≤ err := by
    simpa only [A, u, err] using
      (plumbingThetaMetric_log_bound B c w₀ a d k₀ T
        hB hc hw₀ ha hT hk hz hsmall)
  have hquad := log_one_add_quadratic_bound u (by simpa only [u] using hu)
  have hhalf : |(u - Real.log (1 + u)) / 2| ≤ u ^ 2 := by
    have hn : 0 ≤ (u - Real.log (1 + u)) / 2 :=
      div_nonneg hquad.1 (by norm_num)
    rw [abs_of_nonneg hn]
    linarith [hquad.2]
  change |A + u / 2| ≤ err + u ^ 2
  calc
    |A + u / 2| =
        |(A + Real.log (1 + u) / 2) +
          (u - Real.log (1 + u)) / 2| := by
            congr 1
            ring
    _ ≤ |A + Real.log (1 + u) / 2| +
          |(u - Real.log (1 + u)) / 2| := abs_add_le ..
    _ ≤ err + u ^ 2 := add_le_add hmetric hhalf

end ArithCoh.Jorgenson.ForwardThetaGaussian
