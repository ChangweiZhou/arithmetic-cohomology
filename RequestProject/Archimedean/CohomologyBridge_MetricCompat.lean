module

public import RequestProject.Archimedean.GagaComparison
public import RequestProject.Archimedean.QuillenHeatZeta_Lemma6

/-!
# Gap-2 bridge, part 3: metric compatibility, Quillen vs the integral lattice

Builds on `GagaComparison`'s identification (`det_identification_scalar`):
the Quillen norm and the transported integral-lattice norm on the identified
determinant line differ by a unique positive scalar — the metric defect.

PROVED here:
- `AnalyticDetLineData.ofQuillenLine`: any `M5MetrizedLine` Quillen line
  (gap-1's output: L² scaled by analytic torsion) yields an
  `AnalyticDetLineData` with anomaly = its generator norm.
- `DetMetricCompatData.defect_unique`: the defect scalar is uniquely
  determined by the analytic and integral data.
- `DetMetricCompatData.log_defect`: the exact log-defect identity
  `log (quillenNorm (ident x) / latNorm x) = log defect`.

NAMED (for gap-4, never `sorry`):
- `QuillenLatticeResidualDefect.defect_eq`: the exact residual defect
  identity — the defect scalar equals anomaly × Arakelov correction.
-/

@[expose] public noncomputable section

open NumberField ArithCoh.Mumford.IntegralLinesOmegaSq
open scoped TensorProduct

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]

/-- A Quillen metrized line (L² scaled by analytic torsion) yields the
analytic determinant-line data: the anomaly is its generator norm. -/
noncomputable def AnalyticDetLineData.ofQuillenLine
    (l2 : M5MetrizedLine) (logT : ℝ) : AnalyticDetLineData where
  quillen :=
    { quillenNorm := fun z => (quillenMetrizedLine l2 logT).genNorm * ‖z‖
      qn_nonneg := fun z =>
        mul_nonneg (quillenMetrizedLine l2 logT).genNorm_pos.le (norm_nonneg z)
      qn_smul := fun c z => by simp only [norm_mul]; ring
      qn_pos := fun z hz =>
        mul_pos (quillenMetrizedLine l2 logT).genNorm_pos (norm_pos_iff.mpr hz) }
  anomaly := (quillenMetrizedLine l2 logT).genNorm
  anomaly_pos := (quillenMetrizedLine l2 logT).genNorm_pos
  anomaly_relation := fun _ => rfl

/-- Metric-compatibility data: the analytic (Quillen) line, the integral
lattice, and the defect scalar relating them. -/
structure DetMetricCompatData (J : DetLattice K) [Algebra (𝓞 K) ℂ]
    [Module ℂ (LatCoe J ⊗[𝓞 K] ℂ)] where
  analytic : AnalyticDetLineData
  integral : IntegralDetData J
  defect : ℝ
  defect_pos : 0 < defect
  defect_rel : ∀ x : LatCoe J ⊗[𝓞 K] ℂ,
    analytic.quillen.quillenNorm (integral.ident x) = defect * integral.latNorm x

/-- The defect scalar is uniquely determined by the analytic and integral
data (via `det_identification_scalar`). -/
theorem DetMetricCompatData.defect_unique {J : DetLattice K} [Algebra (𝓞 K) ℂ]
    [Module ℂ (LatCoe J ⊗[𝓞 K] ℂ)] (D₁ D₂ : DetMetricCompatData J)
    (hA : D₁.analytic = D₂.analytic) (hI : D₁.integral = D₂.integral) :
    D₁.defect = D₂.defect := by
  obtain ⟨a, _, huniq⟩ := det_identification_scalar D₁.analytic D₁.integral
  have e1 : D₁.defect = a := huniq D₁.defect ⟨D₁.defect_pos, D₁.defect_rel⟩
  have e2 : D₂.defect = a := by
    apply huniq D₂.defect
    refine ⟨D₂.defect_pos, fun x => ?_⟩
    rw [hA, hI]
    exact D₂.defect_rel x
  rw [e1, e2]

/-- The exact log-defect identity on the identified line. -/
theorem DetMetricCompatData.log_defect {J : DetLattice K} [Algebra (𝓞 K) ℂ]
    [Module ℂ (LatCoe J ⊗[𝓞 K] ℂ)] (D : DetMetricCompatData J)
    (x : LatCoe J ⊗[𝓞 K] ℂ) (hx : x ≠ 0) :
    Real.log (D.analytic.quillen.quillenNorm (D.integral.ident x)
      / D.integral.latNorm x) = Real.log D.defect := by
  rw [D.defect_rel x, mul_div_cancel_right₀ _ (D.integral.latNorm_pos x hx).ne']

/-- The residual defect as an exact named Prop (gap-4 input): the defect
scalar equals the analytic anomaly times the Arakelov correction factor. -/
structure QuillenLatticeResidualDefect {J : DetLattice K} [Algebra (𝓞 K) ℂ]
    [Module ℂ (LatCoe J ⊗[𝓞 K] ℂ)] (D : DetMetricCompatData J) where
  /-- The Arakelov correction factor (named; the drr-isometry input). -/
  arakelovCorrection : ℝ
  /-- The exact residual defect identity. -/
  defect_eq : D.defect = D.analytic.anomaly * arakelovCorrection

end ArithCoh.Archimedean
