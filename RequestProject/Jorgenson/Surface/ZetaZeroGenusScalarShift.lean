module

public import RequestProject.Jorgenson.Surface.ZetaZeroGenusPlumbingLocality
public import RequestProject.Jorgenson.Surface.AtlasPlumbingPolyakov
public import RequestProject.Jorgenson.Surface.AtlasPort.ForwardJorgensonConformalDuhamel

/-!
# The scalar ζ(0)-shift of a plumbing pair (D6 normalization bridge, scalar half)

* `scalar_zeroModes_card`: on a connected scalar atlas the actual Laplacian has exactly one zero
  mode.
* `plumbing_scalarZetaZero_sub_base`: ζ_O(0) of the plumbing fibre minus ζ_O(0) of its base is
  `−(N(τ, A₁, A₂) − D(A₁) − D(A₂)) / (24π)`, an explicit quantity depending only on `τ` and the
  background metric on the two marked unit disks (`plumbing_areaLog_locality`).
* `GeometricOneNodePair.scalarZetaZeroShift`: for a geometric one-node pair with connected bases
  the hypothesis `ScalarZetaZeroShift` holds — in fact the fibre ζ_O(0)-difference is *equal* to
  the base ζ_O(0)-difference for every `n` (`scalarZetaZero_fibre_sub_eq_base_sub`). No genus
  formula / Gauss–Bonnet is used: only locality of the heat constant term and the matched disks.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory Function
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson

/-! ### Zero modes and ζ(0) on a connected scalar atlas -/

section ScalarZeta

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem conformalArea_one_zero :
    (complexFibreOneWeight (𝔛 := 𝔛)).conformalArea A 0 = A := by
  have h := (complexFibreOneWeight (𝔛 := 𝔛)).conformalArea_zero A
  cases A
  simp only [ComplexFibreSmoothWeight.conformalArea] at h ⊢
  simp only [zero_mul, Real.exp_zero, one_mul]

/-- **One zero mode** on a connected scalar atlas. -/
theorem scalar_zeroModes_card (h𝔛 : IsScalarAtlas 𝔛) (hconn : ConnectedSpace 𝔐) :
    (Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)) : ℝ) = 1 := by
  have h := complexFibreZeroModeCount_conformal P H A (complexFibreOneWeight (𝔛 := 𝔛)) 0
  rw [conformalArea_one_zero, zeroMode_finrank h𝔛 P A H hconn] at h
  unfold complexFibreZeroModeCount at h
  rw [h]
  norm_num

/-- ζ(0) as heat constant term minus zero modes, with the constant term written out. -/
theorem zetaZero_eq_coefficients :
    Lemma62Surface.zetaZero 𝔛 P A H =
      -(complexFibrePartitionHeatAreaLogIntegral 𝔛 P A).re / (24 * Real.pi) -
        (complexFibrePartitionHeatLineLogIntegral 𝔛 P H).re / (8 * Real.pi) -
        (Nat.card (HeatZetaBridge.ZeroIndex
          (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)) : ℝ) := by
  unfold Lemma62Surface.zetaZero
  rw [complexFibreIntegratedHeatTwoTermExpansion_constantTerm]

end ScalarZeta

/-! ### The plumbing fibre against its base -/

section Plumbing

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : ArithCoh.Jorgenson.Surface.FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

/-- The explicit local ζ_O(0)-shift of plumbing: it only involves `τ` and the two disk metrics. -/
def scalarPlumbingShift (τ : Parameter) (a₁ a₂ : ℂ → ℝ) : ℝ :=
  -(neckCurvatureTerm τ a₁ a₂ - diskCurvatureTerm a₁ - diskCurvatureTerm a₂) / (24 * Real.pi)

theorem plumbing_scalarZetaZero_eq [PreconnectedSpace X] :
    Lemma62Surface.zetaZero (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (plumbingPartition B τ S hcharts hfirst hsecond A)
        (plumbingArea B τ S hcharts hfirst hsecond A)
        (plumbingUnitMetric B τ S hcharts hfirst hsecond A) =
      -(complexFibrePartitionHeatAreaLogIntegral (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
          (plumbingPartition B τ S hcharts hfirst hsecond A)
          (plumbingArea B τ S hcharts hfirst hsecond A)).re / (24 * Real.pi) - 1 := by
  have hz : complexFibrePartitionHeatLineLogIntegral (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
      (plumbingPartition B τ S hcharts hfirst hsecond A)
      (plumbingUnitMetric B τ S hcharts hfirst hsecond A) = 0 :=
    scalarUnitLineMetric_lineLogIntegral _ _ _ _
  rw [zetaZero_eq_coefficients, hz,
    scalar_zeroModes_card _ _ _ (plumbingLineAtlas_isScalar B τ S hcharts hfirst hsecond A)
      (fiberConnected B τ)]
  simp

theorem base_scalarZetaZero_eq [ConnectedSpace X] :
    Lemma62Surface.zetaZero (CitedInputs.baseLineAtlas S hcharts A)
        (CitedInputs.basePartition S hcharts A) (CitedInputs.baseArea S hcharts A)
        (CitedInputs.baseUnitMetric S hcharts A) =
      -(complexFibrePartitionHeatAreaLogIntegral (CitedInputs.baseLineAtlas S hcharts A)
          (CitedInputs.basePartition S hcharts A) (CitedInputs.baseArea S hcharts A)).re /
        (24 * Real.pi) - 1 := by
  have hz : complexFibrePartitionHeatLineLogIntegral (CitedInputs.baseLineAtlas S hcharts A)
      (CitedInputs.basePartition S hcharts A) (CitedInputs.baseUnitMetric S hcharts A) = 0 :=
    scalarUnitLineMetric_lineLogIntegral _ _ _ _
  rw [zetaZero_eq_coefficients, hz,
    scalar_zeroModes_card _ _ _
      (show IsScalarAtlas (CitedInputs.baseLineAtlas S hcharts A) from
        scalarLineAtlas_isScalar _ _ _) inferInstance]
  simp

include e₁ e₂ he₁ he₂ in
/-- **ζ_O(0) of the plumbing fibre minus ζ_O(0) of the base is local.** -/
theorem plumbing_scalarZetaZero_sub_base [ConnectedSpace X] :
    Lemma62Surface.zetaZero (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (plumbingPartition B τ S hcharts hfirst hsecond A)
        (plumbingArea B τ S hcharts hfirst hsecond A)
        (plumbingUnitMetric B τ S hcharts hfirst hsecond A) -
      Lemma62Surface.zetaZero (CitedInputs.baseLineAtlas S hcharts A)
        (CitedInputs.basePartition S hcharts A) (CitedInputs.baseArea S hcharts A)
        (CitedInputs.baseUnitMetric S hcharts A) =
      scalarPlumbingShift τ (A.weight ⟨B.first, hfirst⟩) (A.weight ⟨B.second, hsecond⟩) := by
  rw [plumbing_scalarZetaZero_eq, base_scalarZetaZero_eq,
    plumbing_areaLog_locality B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂, scalarPlumbingShift]
  ring

end Plumbing

/-! ### The local terms only see the metric on the unit disks -/

theorem chartLap_log_congr_of_eqOn {a a' : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (h : EqOn a a' U) {z : ℂ} (hz : z ∈ U) :
    chartHeatMetricJetLaplacian (fun w => Real.log (a w)) z =
      chartHeatMetricJetLaplacian (fun w => Real.log (a' w)) z := by
  apply chartLap_congr
  filter_upwards [hU.mem_nhds hz] with w hw
  rw [h hw]

theorem diskCurvatureTerm_congr {a a' : ℂ → ℝ}
    (h : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, a z = a' z) :
    diskCurvatureTerm a = diskCurvatureTerm a' := by
  unfold diskCurvatureTerm
  congr 1
  funext z
  by_cases hz : eta z = 0
  · rw [hz, zero_mul, zero_mul]
  · have hn := norm_lt_of_eta_ne_zero hz
    rw [chartLap_log_congr_of_eqOn Metric.isOpen_ball
      (fun w hw => h w (Metric.ball_subset_closedBall hw))
      (by simp only [Metric.mem_ball, dist_zero_right]; linarith)]

theorem neckDensity_eqOn {τ : Parameter} {a₁ a₂ a₁' a₂' : ℂ → ℝ}
    (h : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, a₁ z = a₁' z ∧ a₂ z = a₂' z) :
    EqOn (neckDensity τ a₁ a₂) (neckDensity τ a₁' a₂') (τ.neck : Set ℂ) := by
  intro z hz
  have hz1 : z ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz.2.le
  have hs := neckSwap_mem τ hz
  have hs1 : neckSwap τ z ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hs.2.le
  unfold neckDensity
  rw [(h z hz1).1, (h _ hs1).2]

theorem neckCurvatureTerm_congr {τ : Parameter} {a₁ a₂ a₁' a₂' : ℂ → ℝ}
    (h : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, a₁ z = a₁' z ∧ a₂ z = a₂' z) :
    neckCurvatureTerm τ a₁ a₂ = neckCurvatureTerm τ a₁' a₂' := by
  unfold neckCurvatureTerm
  congr 1
  funext z
  by_cases hz : z ∈ (τ.neck : Set ℂ)
  · rw [chartLap_log_congr_of_eqOn τ.neck.isOpen (neckDensity_eqOn h) hz]
  · rw [Set.indicator_of_notMem hz, zero_mul, zero_mul]

theorem scalarPlumbingShift_congr {τ : Parameter} {a₁ a₂ a₁' a₂' : ℂ → ℝ}
    (h : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, a₁ z = a₁' z ∧ a₂ z = a₂' z) :
    scalarPlumbingShift τ a₁ a₂ = scalarPlumbingShift τ a₁' a₂' := by
  unfold scalarPlumbingShift
  rw [neckCurvatureTerm_congr h, diskCurvatureTerm_congr (fun z hz => (h z hz).1),
    diskCurvatureTerm_congr (fun z hz => (h z hz).2)]

end ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus

/-! ### Discharging `ScalarZetaZeroShift` -/

namespace ArithCoh.Jorgenson.Degeneration.GeometricPair.GeometricOneNodePair

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus
open ArithCoh.Jorgenson ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀)

/-- **Exact form**: for every `n`, the fibre ζ_O(0)-difference equals the base one. -/
theorem scalarZetaZero_fibre_sub_eq_base_sub [ConnectedSpace X₁] [ConnectedSpace X₀] (n : ℕ) :
    Lemma62Surface.zetaZero
          (plumbingLineAtlas p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
          (plumbingPartition p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
          (plumbingArea p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
          (plumbingUnitMetric p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁) -
        Lemma62Surface.zetaZero
          (plumbingLineAtlas p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
          (plumbingPartition p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
          (plumbingArea p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
          (plumbingUnitMetric p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀) =
      Lemma62Surface.zetaZero (CitedInputs.baseLineAtlas p.S₁ p.hcharts₁ p.A₁)
          (CitedInputs.basePartition p.S₁ p.hcharts₁ p.A₁)
          (CitedInputs.baseArea p.S₁ p.hcharts₁ p.A₁)
          (CitedInputs.baseUnitMetric p.S₁ p.hcharts₁ p.A₁) -
        Lemma62Surface.zetaZero (CitedInputs.baseLineAtlas p.S₀ p.hcharts₀ p.A₀)
          (CitedInputs.basePartition p.S₀ p.hcharts₀ p.A₀)
          (CitedInputs.baseArea p.S₀ p.hcharts₀ p.A₀)
          (CitedInputs.baseUnitMetric p.S₀ p.hcharts₀ p.A₀) := by
  have h₁ := plumbing_scalarZetaZero_sub_base p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁
    p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁
  have h₀ := plumbing_scalarZetaZero_sub_base p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀
    p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀
  have hm : scalarPlumbingShift (p.τ n) (p.A₁.weight ⟨p.B₁.first, p.hfirst₁⟩)
        (p.A₁.weight ⟨p.B₁.second, p.hsecond₁⟩) =
      scalarPlumbingShift (p.τ n) (p.A₀.weight ⟨p.B₀.first, p.hfirst₀⟩)
        (p.A₀.weight ⟨p.B₀.second, p.hsecond₀⟩) :=
    scalarPlumbingShift_congr p.matched
  linarith

/-- **`ScalarZetaZeroShift` holds** for every geometric one-node pair with connected bases. -/
theorem scalarZetaZeroShift [ConnectedSpace X₁] [ConnectedSpace X₀] : p.ScalarZetaZeroShift := by
  unfold ScalarZetaZeroShift
  simp only [scalarZetaZero_fibre_sub_eq_base_sub p]
  exact tendsto_const_nhds

end ArithCoh.Jorgenson.Degeneration.GeometricPair.GeometricOneNodePair
