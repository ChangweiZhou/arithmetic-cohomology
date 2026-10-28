module

public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenResidualSupport
public import RequestProject.Archimedean.FiniteChartSchurConvolution
public import RequestProject.Archimedean.HeatVolterraRangeProjection
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenResidualResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity

/-! The literal scalar Volterra series solves the actual vector resolvent
identity on the original chart product. Its range lies in the genuine
coordinate projection because the original residual has that property. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort.UHG
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local instance frozenResolventEquationIndexMeasurable : MeasurableSpace P.frames := ⊤

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "E" => complexFibreFrozenResidualChartFamily 𝔛 P A H
local notation "Eker" => complexFibreFrozenResidualCountedChartKernel 𝔛 P A H
local notation "Φ" => complexFibreFrozenResidualResolvent 𝔛 P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED
local notation "b" => ED.b
local notation "S" => complexFibreFrozenResidualEntryFamily 𝔛 P A H
local notation "F" => complexFibreFrozenResidualResolventEntryFamily 𝔛 P A H ED

theorem complexFibreFrozenResidualResolvent_kernel_difference
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (i j : P.frames) (x y : ℂ) :
    ((S t i j).difference (F t i j)).kernel x y =
      ∫ s in Ioo 0 t, ∑ k : P.frames, ∫ z : ℂ,
        (S (t - s) i k).kernel x z * (F s k j).kernel z y := by
  classical
  have ht1 := htτ.trans (complexFibreFrozenResidualResolventTime_le_one 𝔛 P A H ED)
  have hq := (complexFibreFrozenResidualResolventTime_small 𝔛 P A H ED t htτ).trans_lt
    (by norm_num : (1 : ℝ) / 2 < 1)
  have hscalar := complexFibreFrozenResidualSeries_equation 𝔛 P A H ED t ht ht1 hq (i, x) (j, y)
  change measureHeatResidualSum μ Eker t (i, x) (j, y) +
    measureHeatConvolution μ Eker (measureHeatResidualSum μ Eker) t (i, x) (j, y) =
      Eker t (i, x) (j, y) at hscalar
  rw [L2SchurKernel.difference_kernel,
    complexFibreFrozenResidualEntryFamily_kernel 𝔛 P A H t ht ht1,
    complexFibreFrozenResidualResolventEntryFamily_kernel,
    measureHeatResidualSumLocal_eq μ Eker τ t ht htτ]
  calc
    _ = measureHeatConvolution μ Eker (measureHeatResidualSum μ Eker) t (i, x) (j, y) := by
      apply sub_eq_iff_eq_add.mpr
      exact hscalar.symm.trans (add_comm _ _)
    _ = _ := by
      unfold measureHeatConvolution
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      have hsτ : s ≤ τ := hs.2.le.trans htτ
      have hi := integrable_measureHeatConvolution_spatial μ
        (complexFibreFrozenResidualCounted_envelope_short 𝔛 P A H ED)
        (complexFibreFrozenResidualSeriesLocal_envelope 𝔛 P A H ED)
        htτ hs (i, x) (j, y)
      calc
        _ = ∫ p, Eker (t - s) (i, x) p * measureHeatResidualSumLocal μ Eker τ s p (j, y) ∂μ := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun p => by
            change Eker (t - s) (i, x) p * measureHeatResidualSum μ Eker s p (j, y) =
              Eker (t - s) (i, x) p * measureHeatResidualSumLocal μ Eker τ s p (j, y)
            rw [measureHeatResidualSumLocal_eq μ Eker τ s hs.1 hsτ])
        _ = ∑ k : P.frames, ∫ z : ℂ,
            Eker (t - s) (i, x) (k, z) * measureHeatResidualSumLocal μ Eker τ s (k, z) (j, y) :=
          integral_finiteChartPlaneMeasure P.frames _ hi
        _ = _ := by
          simp only [complexFibreFrozenResidualEntryFamily_kernel 𝔛 P A H
            (t - s) (sub_pos.mpr hs.2) ((sub_le_self t hs.1.le).trans ht1),
            complexFibreFrozenResidualResolventEntryFamily_kernel]

theorem complexFibreFrozenResidualResolvent_vector_equation
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    Φ t u = E t u - ∫ s in Ioo 0 t, E (t - s) (Φ s u) := by
  classical
  let G := fun i j : P.frames => (S t i j).difference (F t i j)
  have hpq : IntegrableOn (fun s => (b / Real.sqrt (t - s)) * (2 * b / Real.sqrt s)) (Ioo 0 t) := by
    change Integrable (fun s : ℝ => (b / Real.sqrt (t - s)) * (2 * b / Real.sqrt s))
      ((volume : Measure ℝ).restrict (Ioo 0 t))
    convert (integrableOn_chartHeatTime_inv_sqrt_pair ht).const_mul (2 * b * b) using 1
    funext s
    ring
  have hconv := finiteChartSchurMatrix_timeConvolution_operator S F G
    (complexFibreFrozenResidualEntryFamily_envelope 𝔛 P A H ED)
    (complexFibreFrozenResidualResolventEntryFamily_envelope 𝔛 P A H ED)
    ht htτ hpq (fun _ => complexFibreFrozenResidualPlaneSupport 𝔛 P)
    (fun _ => complexFibreFrozenResidualPlaneSupport_isCompact 𝔛 P)
    (fun i k s hs hsτ x hx z => by
      rw [complexFibreFrozenResidualEntryFamily_kernel 𝔛 P A H s hs
        (hsτ.trans (complexFibreFrozenResidualResolventTime_le_one 𝔛 P A H ED))]
      exact complexFibreFrozenResidualChartKernel_target_zero_of_notMem_planeSupport
        𝔛 P A H i k s hx z)
    (fun i j x y => complexFibreFrozenResidualResolvent_kernel_difference 𝔛 P A H ED ht htτ i j x y)
    (fun i k j v => complexFibreFrozenResidualEntryComposition_aestronglyMeasurable 𝔛 P A H ED i k j v t htτ)
    u
  have hG : finiteChartSchurMatrix G u = E t u - Φ t u := by
    calc
      _ = finiteChartSchurMatrix (S t) u - finiteChartSchurMatrix (F t) u := by
        funext i
        simp only [finiteChartSchurMatrix_apply, G, L2SchurKernel.difference_operator,
          ContinuousLinearMap.sub_apply, Pi.sub_apply]
        exact Finset.sum_sub_distrib
          (fun j : P.frames => (S t i j).operator (u j))
          (fun j : P.frames => (F t i j).operator (u j))
      _ = _ := by
        rw [complexFibreFrozenResidualEntryFamily_matrix 𝔛 P A H t ht
            (htτ.trans (complexFibreFrozenResidualResolventTime_le_one 𝔛 P A H ED)),
          complexFibreFrozenResidualResolventEntryFamily_matrix 𝔛 P A H ED t ht htτ]
  have hi : (∫ s in Ioo 0 t, finiteChartSchurMatrix (S (t - s)) (finiteChartSchurMatrix (F s) u)) =
      ∫ s in Ioo 0 t, E (t - s) (Φ s u) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    change finiteChartSchurMatrix (S (t - s)) (finiteChartSchurMatrix (F s) u) =
      E (t - s) (Φ s u)
    rw [complexFibreFrozenResidualEntryFamily_matrix 𝔛 P A H (t - s) (sub_pos.mpr hs.2)
        ((sub_le_self t hs.1.le).trans (htτ.trans
          (complexFibreFrozenResidualResolventTime_le_one 𝔛 P A H ED))),
      complexFibreFrozenResidualResolventEntryFamily_matrix 𝔛 P A H ED s hs.1 (hs.2.le.trans htτ)]
  have he : E t u - Φ t u = ∫ s in Ioo 0 t, E (t - s) (Φ s u) := hG.symm.trans (hconv.trans hi)
  apply eq_sub_iff_add_eq.mpr
  rw [← he]
  exact (add_comm _ _).trans (sub_add_cancel _ _)

theorem complexFibreFrozenChartProjection_resolvent
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    complexFibreFrozenChartProjection 𝔛 P A H (Φ t u) = Φ t u := by
  apply projected_volterra_solution_apply
    (complexFibreFrozenChartProjection 𝔛 P A H) E Φ ht u
  · intro s hs v
    exact complexFibreFrozenResidualChartFamily_projection 𝔛 P A H s v
  · exact complexFibreFrozenResidualResolvent_convolution_integrable 𝔛 P A H ED ht htτ u
  · exact complexFibreFrozenResidualResolvent_vector_equation 𝔛 P A H ED ht htτ u

end ArithCoh.Archimedean.AtlasPort.UHG