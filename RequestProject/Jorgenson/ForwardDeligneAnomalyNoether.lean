module

public import RequestProject.Jorgenson.ForwardJorgensonPolyakovSurfaceFinal
public import RequestProject.Jorgenson.ForwardDeligneAnomalyPairing
public import RequestProject.Jorgenson.ForwardDeligneIC2Metric

/-!
# Deligne §11.2 for `E = O` on `X_σ`: the conformal anomalies of both sides of (11.1.1) agree

Let `A` be a smooth area density on the actual complex fibre `X_σ` and `A₁ = e^Φ A` a conformal
change (`W.conformalArea A 1`). The metric `h_A` on `ω` dual to `A|dz|²` has `‖dz‖² = 1/A`, so
`h_{A₁} = h_A e^{−Φ}`: the log squared length of every section of `ω` moves by `f = −Φ`.

**Right side of (11.1.1) for `E = O`** (`rk = 1`, `det O = O`):
`⟨ω,ω⟩ ⊗ ⟨O, ω⁻¹⟩^6 ⊗ IC²(O)^{−12}`.
* `⟨O, ω⁻¹⟩`: the canonical section `1` of `O` has norm `1` for every metric, and (1.5.1)
  gives `log‖⟨1, m⟩‖ = 0` (`delignePairingLog_metricChange` with `f = 0`; recorded as
  `pairing_unit_left`). No anomaly.
* `IC²(O)`: rank one, canonical trivialization of norm `1` (`ic2LogNorm_rankOne`). No anomaly.
* `⟨ω,ω⟩`: by the anomaly formula for the Deligne pairing (proved in the chart model,
  `ChartLogNorm.delignePairingLog_metricChange_both` / `_diag`),
  `Δ log‖⟨ω,ω⟩‖ = ∫ f c¹(ω, h_{A₁}) + ∫ f c¹(ω, h_A)`, `f = −Φ`. With
  `c¹(ω, h_A) = (1/2πi)∂∂̄ log(1/A) = −(1/2π) K_A dµ_A` (`c1OmegaDensity`, Gaussian curvature
  `K = −Δ_eucl log A / (2A)` of the branch) this is `omegaPairingAnomaly`, evaluated on `X_σ`
  with the partition of unity of the branch.

**Left side.** In Jorgenson's normalization, the log squared Quillen norm of
`1 ⊗ (det H¹)^{-1}`-generator on `det RΓ(X,O)` (with the conformally invariant L² metric on
(0,1)-forms) is `h_Q(A) = log vol(A) − log det Δ_A` (`quillenLogNormO`, as in
`ForwardJorgensonRiemannRochMetric.hQ_O_P1`).

## Proved
* `omegaPairingAnomaly_eq`: `Δ log‖⟨ω,ω⟩‖ = (1/π)(∫ΦK₀dµ₀ − ¼ Σᵢ∫Φᵢρᵢ Δ_eucl Φᵢ)` — the
  Liouville action, from the chart curvature law `conformalArea_laplacian_log`.
* `noether_anomaly_scalar`: **`12 · Δh_Q(O) = Δ log‖⟨ω,ω⟩‖`**, i.e.
  `12·Δ(LHS) = rk·Δ⟨ω,ω⟩ + 6·Δ⟨det, det⊗ω⁻¹⟩ − 12·ΔIC²` for `E = O`, for the actual zeta
  determinants on `X_σ`. Input: `polyakov_scalar` (hypotheses `ConnectedSpace X_σ`,
  `W.UniformSeeley`).
* `phi_conformal_invariant_scalar`: hence `Φ(X, O, h_{A₁}) = Φ(X, O, h_A)` (Deligne's
  `Φ = log(‖x‖/‖y‖)`, here in log-squared form `12 h_Q − (h_{⟨ω,ω⟩} + 6·0 − 12·0)`).
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology ContDiff

namespace ArithCoh.Archimedean

set_option synthInstance.maxHeartbeats 400000

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {L : C.X.Modules}

local instance anomalyNoetherPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance anomalyNoetherPointMeasurableSpace : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance anomalyNoetherPointBorelSpace : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

section General

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

local notation "ρ" => complexFibrePartitionComplexWeightTest C σ hSmooth L P

/-- The density (for `dx dy` in the chart of frame `i`) of `c¹(ω, h_A)`, `h_A` dual to the
area metric `A|dz|²`: `c¹(ω,h_A) = (1/2πi)∂∂̄ log(1/A) = −(1/2π) K_A · A`. -/
def c1OmegaDensity (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) (i : P.frames) (z : ℂ) : ℝ :=
  -(1 / (2 * Real.pi)) * (complexFibreChartGaussianCurvature C σ hSmooth L P A i z * A.weight i.val z)

/-- `c¹(ω, h_A) = (1/4π) Δ_eucl log A` (Deligne's `c¹ = −(1/4π)Δ(log‖dz‖²)`, `‖dz‖² = 1/A`). -/
theorem c1OmegaDensity_eq (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) (i : P.frames) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target) :
    c1OmegaDensity P A i z =
      (1 / (4 * Real.pi)) * chartHeatMetricJetLaplacian (fun w => Real.log (A.weight i.val w)) z := by
  have hA := (A.positive i.val z hz).ne'
  unfold c1OmegaDensity complexFibreChartGaussianCurvature
  field_simp
  ring

/-- The pairing of a weight `f` (in charts) with `c¹(ω, h_A)`: `∫ f c¹(ω,h_A)`. -/
def omegaCurvaturePairing (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (f : P.frames → ℂ → ℝ) : ℂ :=
  ∑ i : P.frames, ∫ z : ℂ, ((f i z : ℂ) * ρ i z) * (c1OmegaDensity P A i z : ℂ)

/-- **Deligne's anomaly of `⟨ω,ω⟩`** for `h_A ↦ h_{e^ΦA} = h_A e^{−Φ}`:
`∫ (−Φ) c¹(ω, h_{A₁}) + ∫ (−Φ) c¹(ω, h_A)` (the formula of
`ChartLogNorm.delignePairingLog_metricChange_both`, evaluated on `X_σ`). -/
def ComplexFibreSmoothWeight.omegaPairingAnomaly (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) : ℂ :=
  omegaCurvaturePairing P (W.conformalArea A 1) (fun i z => -W.charts P i z) +
    omegaCurvaturePairing P A (fun i z => -W.charts P i z)

theorem omegaCurvaturePairing_neg_eq (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (f : P.frames → ℂ → ℝ) :
    omegaCurvaturePairing P A (fun i z => -f i z) =
      (1 / (2 * (Real.pi : ℂ))) * complexFibreWeightedCurvatureIntegral C σ hSmooth L P A f := by
  unfold omegaCurvaturePairing complexFibreWeightedCurvatureIntegral
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [c1OmegaDensity]
  push_cast
  ring

/-- **The `⟨ω,ω⟩` anomaly is the Liouville action:**
`Δ log‖⟨ω,ω⟩‖ = (1/π)(∫ΦK₀dµ₀ − ¼ Σᵢ ∫ Φᵢρᵢ Δ_eucl Φᵢ)`. -/
theorem ComplexFibreSmoothWeight.omegaPairingAnomaly_eq
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) :
    W.omegaPairingAnomaly P A =
      (1 / (Real.pi : ℂ)) * (complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P) -
        W.weightedLaplacianIntegral P (W.charts P) / 4) := by
  unfold ComplexFibreSmoothWeight.omegaPairingAnomaly
  rw [omegaCurvaturePairing_neg_eq, omegaCurvaturePairing_neg_eq,
    W.weightedCurvatureIntegral_conformal P A 1 (W.charts P)
      (fun i => (W.charts_contDiffOn P i).continuousOn)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

end General

/-! ### The scalar case `L = O` -/

section Scalar

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Hc" => complexFibreCanonicalUnitMetric C σ hSmooth

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- Jorgenson's `h_{Q,O}(A) = log vol(A) − log det Δ_A`: the log squared Quillen norm on
`det RΓ(X_σ, O)` of the generator built from `1 ∈ H⁰` (and an L²-unit of `H¹`, whose metric on
(0,1)-forms does not involve `A`). -/
def quillenLogNormO (A : ComplexFibreSmoothAreaDensity C σ hSmooth O) : ℝ :=
  Real.log ((complexFibreGlobalAreaMeasure C σ hSmooth O P A).real univ) -
    Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth O P A Hc)

/-- **Noether / Riemann–Roch anomaly for `E = O` on `X_σ`.** Under `A ↦ e^Φ A`,
`12 · Δh_Q(O) = Δ log‖⟨ω,ω⟩‖` (Deligne's anomaly of the pairing metric). -/
theorem noether_anomaly_scalar (hConn : ConnectedSpace (ComplexRationalPoint C σ))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
    (W : ComplexFibreSmoothWeight C σ hSmooth O) (hU : W.UniformSeeley P A Hc) :
    12 * (quillenLogNormO P (W.conformalArea A 1) - quillenLogNormO P A) =
      (W.omegaPairingAnomaly P A).re := by
  have h := W.polyakov_scalar P A hConn hU
  rw [W.omegaPairingAnomaly_eq P A]
  unfold quillenLogNormO
  have hre : ((1 / (Real.pi : ℂ)) * (complexFibreWeightedCurvatureIntegral C σ hSmooth O P A
      (W.charts P) - W.weightedLaplacianIntegral P (W.charts P) / 4)).re =
      (1 / Real.pi) * ((complexFibreWeightedCurvatureIntegral C σ hSmooth O P A (W.charts P)).re -
        (W.weightedLaplacianIntegral P (W.charts P)).re / 4) := by
    rw [show (1 / (Real.pi : ℂ)) = ((1 / Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    simp [Complex.sub_re]
  rw [hre]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp at h ⊢
  linarith

/-- Deligne's `Φ` for `E = O`, in log-squared form: `12 h_Q(O) − (log‖⟨ω,ω⟩‖ + 6·0 − 12·0)`,
measured against a reference metric `A`: `phiO A' = 12 h_Q(A') − (log‖⟨ω,ω⟩‖_{A'} −
log‖⟨ω,ω⟩‖_A) − 12 h_Q(A)` up to the constant `log‖⟨ω,ω⟩‖_A`. -/
theorem phi_conformal_invariant_scalar (hConn : ConnectedSpace (ComplexRationalPoint C σ))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
    (W : ComplexFibreSmoothWeight C σ hSmooth O) (hU : W.UniformSeeley P A Hc)
    (omegaLog : ComplexFibreSmoothAreaDensity C σ hSmooth O → ℝ)
    (omega_anomaly : omegaLog (W.conformalArea A 1) - omegaLog A = (W.omegaPairingAnomaly P A).re)
    (pairOLog ic2Log : ComplexFibreSmoothAreaDensity C σ hSmooth O → ℝ)
    (pairO_trivial : ∀ A', pairOLog A' = 0) (ic2_trivial : ∀ A', ic2Log A' = 0) :
    12 * quillenLogNormO P (W.conformalArea A 1) -
        (1 * omegaLog (W.conformalArea A 1) + 6 * pairOLog (W.conformalArea A 1) -
          12 * ic2Log (W.conformalArea A 1)) =
      12 * quillenLogNormO P A - (1 * omegaLog A + 6 * pairOLog A - 12 * ic2Log A) := by
  have h := noether_anomaly_scalar P hConn A W hU
  rw [pairO_trivial, pairO_trivial, ic2_trivial, ic2_trivial]
  linarith

end Scalar

end ArithCoh.Archimedean

namespace ArithCoh.Jorgenson.DeligneSerre.ChartLogNorm

open TopologicalSpace
open scoped Distributions

/-- `⟨O, M⟩`: the canonical section `1` of `O` with its trivial metric (log-norm datum `0`)
pairs to norm `1` with every metrized section of every `M`. -/
theorem pairing_unit_left {Ω : Opens ℂ} (hPL : LogPointCharge Ω) (v : ChartLogNorm Ω) :
    delignePairingLog (metricChange 0 0) v = 0 := by
  rw [delignePairingLog_metricChange hPL]
  simp

end ArithCoh.Jorgenson.DeligneSerre.ChartLogNorm
