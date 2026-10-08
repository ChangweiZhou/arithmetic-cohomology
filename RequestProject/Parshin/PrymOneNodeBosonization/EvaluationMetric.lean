import RequestProject.Parshin.PrymArakelovSeparating.LocalBudget
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators

namespace ArithCoh.Parshin.PrymOneNodeBosonization

open PrymArakelovSeparating

/-- Diagonal normalization of the actual evaluation columns. The entries
are positive real exponentials, so no phase or norm-square convention is
hidden in the frame. The rates may have either sign. -/
def evaluationNormalizer {X ι : Type*} [DecidableEq ι]
    (L : X → ℝ) (a b : ι → ℝ) (x : X) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => (Real.exp (-(a i * L x + b i * Real.log (L x))) : ℂ)

/-- The diagonal determinant is computed from the frame entries rather
than postulated as an asymptotic determinant profile. -/
theorem evaluationNormalizer_det {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : X → ℝ) (a b : ι → ℝ) (x : X) :
    (evaluationNormalizer L a b x).det =
      (Real.exp (-((∑ i, a i) * L x + (∑ i, b i) * Real.log (L x))) : ℂ) := by
  simp only [evaluationNormalizer, Matrix.det_diagonal]
  rw [← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.sum_mul]

theorem evaluationNormalizer_det_ne_zero {X ι : Type*}
    [Fintype ι] [DecidableEq ι] (L : X → ℝ) (a b : ι → ℝ) (x : X) :
    (evaluationNormalizer L a b x).det ≠ 0 := by
  rw [evaluationNormalizer_det]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

theorem evaluationNormalizer_log_det {X ι : Type*}
    [Fintype ι] [DecidableEq ι] (L : X → ℝ) (a b : ι → ℝ) (x : X) :
    Real.log ‖(evaluationNormalizer L a b x).det‖ =
      -((∑ i, a i) * L x + (∑ i, b i) * Real.log (L x)) := by
  rw [evaluationNormalizer_det, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), Real.log_exp]

/-- Invertibility of the normalized limit also produces eventual
invertibility of the original evaluation matrix. -/
theorem evaluation_eventually_nonzero {X ι : Type*} {l : Filter X}
    [Fintype ι] [DecidableEq ι] (L : X → ℝ) (a b : ι → ℝ)
    (E : X → Matrix ι ι ℂ) (E₀ : Matrix ι ι ℂ) (hE₀ : E₀.det ≠ 0)
    (hE : Tendsto (fun x => E x * evaluationNormalizer L a b x) l (𝓝 E₀)) :
    ∀ᶠ x in l, (E x).det ≠ 0 := by
  have hd := (continuous_id.matrix_det.tendsto E₀).comp hE
  filter_upwards [hd.eventually_ne hE₀] with x hx
  change (E x * evaluationNormalizer L a b x).det ≠ 0 at hx
  intro he
  exact hx (by rw [Matrix.det_mul, he, zero_mul])

/-- A normalized evaluation matrix tending to an invertible limit produces
the full determinant expansion. In particular, a claimed final logdet
profile is not an input. -/
theorem evaluation_logdet_remainder_limit {X ι : Type*} {l : Filter X}
    [Fintype ι] [DecidableEq ι] (L : X → ℝ) (a b : ι → ℝ)
    (E : X → Matrix ι ι ℂ) (E₀ : Matrix ι ι ℂ) (hE₀ : E₀.det ≠ 0)
    (hE : Tendsto (fun x => E x * evaluationNormalizer L a b x) l (𝓝 E₀)) :
    Tendsto (fun x => Real.log ‖(E x).det‖ - (∑ i, a i) * L x -
      (∑ i, b i) * Real.log (L x)) l (𝓝 (Real.log ‖E₀.det‖)) := by
  have hd := (continuous_id.matrix_det.tendsto E₀).comp hE
  have hl := (Real.continuousAt_log (norm_ne_zero_iff.mpr hE₀)).tendsto.comp hd.norm
  apply hl.congr'
  filter_upwards [hd.eventually_ne hE₀] with x hx
  change (E x * evaluationNormalizer L a b x).det ≠ 0 at hx
  have he : (E x).det ≠ 0 := by
    intro he
    exact hx (by rw [Matrix.det_mul, he, zero_mul])
  change Real.log ‖(E x * evaluationNormalizer L a b x).det‖ =
    Real.log ‖(E x).det‖ - (∑ i, a i) * L x - (∑ i, b i) * Real.log (L x)
  simp only [Matrix.det_mul, norm_mul]
  rw [Real.log_mul (norm_ne_zero_iff.mpr he)
    (norm_ne_zero_iff.mpr (evaluationNormalizer_det_ne_zero L a b x)),
    evaluationNormalizer_log_det]
  ring

theorem evaluation_logdet_expansion {X ι : Type*} {l : Filter X}
    [Fintype ι] [DecidableEq ι] (L : X → ℝ) (a b : ι → ℝ)
    (E : X → Matrix ι ι ℂ) (E₀ : Matrix ι ι ℂ) (hE₀ : E₀.det ≠ 0)
    (hE : Tendsto (fun x => E x * evaluationNormalizer L a b x) l (𝓝 E₀)) :
    LogExpansion l L (fun x => Real.log ‖(E x).det‖) (∑ i, a i) (∑ i, b i) := by
  exact logExpansion_of_remainder_limit
    (evaluation_logdet_remainder_limit L a b E E₀ hE₀ hE)

/-- A stable nonvanishing evaluation limit gives a bounded evaluation
logdet; this is a conclusion from the matrix limit, not a boundedness
assumption about the desired determinant. -/
theorem stable_evaluation_logdet_expansion {X ι : Type*} {l : Filter X}
    [Fintype ι] [DecidableEq ι] (L : X → ℝ)
    (E : X → Matrix ι ι ℂ) (E₀ : Matrix ι ι ℂ) (hE₀ : E₀.det ≠ 0)
    (hE : Tendsto E l (𝓝 E₀)) :
    LogExpansion l L (fun x => Real.log ‖(E x).det‖) 0 0 := by
  have hd := (continuous_id.matrix_det.tendsto E₀).comp hE
  apply logExpansion_of_remainder_limit (r := Real.log ‖E₀.det‖)
  simpa only [zero_mul, sub_zero] using
    (Real.continuousAt_log (norm_ne_zero_iff.mpr hE₀)).tendsto.comp hd.norm

/-- Logarithmic form of Faltings' evaluation formula (2021, §6, printed
page 81). `periodLog` is log det Y; `greenLog` is the sum of the three
Green contributions in his convention; `E` is the evaluation matrix in
the Arakelov fiber norms. The actual determinant-of-cohomology log norm
is one half the period term plus the Green term minus log |det E|,
up to a bounded comparison error. This function does not assert that
these data arise from a curve or construct Faltings' metric. -/
def faltingsEvaluationLogMetric {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (periodLog greenLog : X → ℝ) (E : X → Matrix ι ι ℂ)
    (error : X → ℝ) (x : X) : ℝ :=
  (1 / 2 : ℝ) * periodLog x + greenLog x - Real.log ‖(E x).det‖ + error x

/-- The unsquared norm in the evaluation formula. The comparison factor
accounts for the bounded factor in Faltings' stated asymptotic formula. -/
def faltingsEvaluationNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (periodDet greenLog : ℝ) (E : Matrix ι ι ℂ) (comparisonFactor : ℝ) : ℝ :=
  comparisonFactor * Real.sqrt periodDet * Real.exp greenLog / ‖E.det‖

/-- Taking logarithms of the actual norm formula fixes all signs and the
one-half period coefficient; no square of the determinant norm is used. -/
theorem faltings_evaluation_norm_log {ι : Type*} [Fintype ι] [DecidableEq ι]
    (periodDet greenLog : ℝ) (E : Matrix ι ι ℂ) (comparisonFactor : ℝ)
    (hY : 0 < periodDet) (hC : 0 < comparisonFactor) (hE : E.det ≠ 0) :
    Real.log (faltingsEvaluationNorm periodDet greenLog E comparisonFactor) =
      (1 / 2 : ℝ) * Real.log periodDet + greenLog - Real.log ‖E.det‖ +
        Real.log comparisonFactor := by
  unfold faltingsEvaluationNorm
  have hs : Real.sqrt periodDet ≠ 0 := (Real.sqrt_pos.mpr hY).ne'
  rw [Real.log_div (mul_ne_zero (mul_ne_zero hC.ne' hs) (Real.exp_ne_zero _))
    (norm_ne_zero_iff.mpr hE),
    Real.log_mul (mul_ne_zero hC.ne' hs) (Real.exp_ne_zero _),
    Real.log_mul hC.ne' hs, Real.log_sqrt hY.le, Real.log_exp]
  ring

/-- Complete evaluation-formula expansion. The period and Green profiles
and the actual metric comparison remain explicit foundations, while the
evaluation determinant profile is produced from the normalized matrix.
No upper bound or sign for the completed cost is a premise. -/
theorem faltings_evaluation_metric_expansion {X ι : Type*} {l : Filter X}
    [Fintype ι] [DecidableEq ι] (L periodLog greenLog error metricLog : X → ℝ)
    (a b : ι → ℝ) (E : X → Matrix ι ι ℂ) (E₀ : Matrix ι ι ℂ)
    (hE₀ : E₀.det ≠ 0)
    (hE : Tendsto (fun x => E x * evaluationNormalizer L a b x) l (𝓝 E₀))
    (aY bY aG bG : ℝ)
    (hY : LogExpansion l L periodLog aY bY)
    (hG : LogExpansion l L greenLog aG bG)
    (B : ℝ) (hB : 0 ≤ B) (herror : ∀ᶠ x in l, ‖error x‖ ≤ B)
    (hmetric : ∀ᶠ x in l, metricLog x =
      faltingsEvaluationLogMetric periodLog greenLog E error x) :
    LogExpansion l L metricLog
      ((1 / 2 : ℝ) * aY + aG - ∑ i, a i)
      ((1 / 2 : ℝ) * bY + bG - ∑ i, b i) := by
  have herr : LogExpansion l L error 0 0 := by
    refine ⟨B, hB, ?_⟩
    simpa only [zero_mul, sub_zero] using herror
  have heval := evaluation_logdet_expansion L a b E E₀ hE₀ hE
  have hfull := logExpansion_add
    (logExpansion_sub (logExpansion_add (logExpansion_smul hY (1 / 2)) hG) heval) herr
  simp only [add_zero] at hfull
  obtain ⟨C, hC, hc⟩ := hfull
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, hmetric] with x hx hm
  rw [hm]
  exact hx

/-- Version starting from the unsquared norm formula, rather than assuming
the final log-metric identity. Eventual nonzero evaluation determinants
are produced from the matrix limit. The comparison factor has an explicit
bounded logarithm, as required by the bounded-factor statement. -/
theorem faltings_evaluation_norm_expansion {X ι : Type*} {l : Filter X}
    [Fintype ι] [DecidableEq ι]
    (L periodDet greenLog comparisonFactor actualNorm : X → ℝ)
    (a b : ι → ℝ) (E : X → Matrix ι ι ℂ) (E₀ : Matrix ι ι ℂ)
    (hE₀ : E₀.det ≠ 0)
    (hE : Tendsto (fun x => E x * evaluationNormalizer L a b x) l (𝓝 E₀))
    (aY bY aG bG : ℝ)
    (hY : LogExpansion l L (fun x => Real.log (periodDet x)) aY bY)
    (hG : LogExpansion l L greenLog aG bG)
    (hYpos : ∀ᶠ x in l, 0 < periodDet x)
    (hCpos : ∀ᶠ x in l, 0 < comparisonFactor x)
    (B : ℝ) (hB : 0 ≤ B)
    (hC : ∀ᶠ x in l, ‖Real.log (comparisonFactor x)‖ ≤ B)
    (hNorm : ∀ᶠ x in l, actualNorm x =
      faltingsEvaluationNorm (periodDet x) (greenLog x) (E x) (comparisonFactor x)) :
    LogExpansion l L (fun x => Real.log (actualNorm x))
      ((1 / 2 : ℝ) * aY + aG - ∑ i, a i)
      ((1 / 2 : ℝ) * bY + bG - ∑ i, b i) := by
  apply faltings_evaluation_metric_expansion L (fun x => Real.log (periodDet x))
    greenLog (fun x => Real.log (comparisonFactor x)) (fun x => Real.log (actualNorm x))
    a b E E₀ hE₀ hE aY bY aG bG hY hG B hB hC
  filter_upwards [hNorm, hYpos, hCpos, evaluation_eventually_nonzero L a b E E₀ hE₀ hE]
    with x hn hy hc he
  rw [hn, faltings_evaluation_norm_log _ _ _ _ hy hc he]
  rfl

end ArithCoh.Parshin.PrymOneNodeBosonization
