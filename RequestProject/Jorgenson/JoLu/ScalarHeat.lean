module

public import RequestProject.Jorgenson.JoLu.ScalarHeatLocal
public import RequestProject.Jorgenson.JoLu.ScalarRatePhi
public import RequestProject.Jorgenson.JoLu.ScalarExtIso
public import RequestProject.Jorgenson.JoLu.VolSplit
public import RequestProject.Jorgenson.Surface.ZetaZeroGenusScalarShift

/-!
# T7: the heat-coefficient cancellations of the scalar gate, and `hΦ`

For scalar cut data `D` of a geometric one-node pair `p`, at every `m`:

* **`scalarHeatLeadDD_eq_zero`**: the alternating sum of the leading heat coefficients
  `area / π` of the four scalar surfaces vanishes. The areas split as
  `vol(flatFibreᵢ) = vol(Xᵢ) + fibreExcess`, `vol(mcapᵢ) = vol(Xᵢ) + capExcess` with the *same*
  excesses for both members (`VolSplit.flatVol₁_eq`, `flatVol₀_eq`, `mcapVol₁_eq`, `mcapVol₀_eq`).
* **`scalarHeatConstDD_eq_zero`**: the alternating sum of the constant heat coefficients
  `−areaLog/(24π) − lineLog/(8π)` vanishes. The line terms vanish (unit metric). For the area-log
  terms:
  - the flattening of the neck and the matched caps are conformal changes localized in one chart
    (the neck) resp. two disjoint charts (the marked disks), and do not change the area-log
    coefficient (`ScalarHeat.areaLog_re_conformal_one`, `areaLog_re_conformal_two`);
  - the grafted fibre differs from its base by the neck and disk curvature terms
    (`ZetaZeroGenus.plumbing_areaLog_locality`), which only read `τ` and the background on the
    marked unit disks, hence agree for the two members (matched disks, `p.matched`).
* **`scalarCutData_hΦ`**: at matched radii (`MatchedRadii D`, giving `hδ` by
  `ScalarExtIso.scalarCutData_hδ_of_isMatched`) with connected bases,
  `∀ m, IntegrableOn (D.Φ m) (Ioi 0)` (`ScalarRate.hΦ_of_heat`).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarHeat

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus
open ArithCoh.Jorgenson ArithCoh.Jorgenson.Gluing
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.JoLu ArithCoh.Jorgenson.JoLu.ScalarForms
open ArithCoh.Jorgenson.JoLu.ScalarAssembly ArithCoh.Jorgenson.JoLu.ScalarRate
open ArithCoh.Jorgenson.JoLu.ScalarExtIso

/-! ### One member -/

section Member

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second) (L : ℝ)

/-- The flattening of the neck does not change the area-log coefficient of the fibre. -/
theorem flatScalarArea_areaLog :
    (complexFibrePartitionHeatAreaLogIntegral (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (plumbingPartition B τ S hcharts hfirst hsecond A)
        (flatScalarArea B τ S hcharts hfirst hsecond A)).re =
      (complexFibrePartitionHeatAreaLogIntegral (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (plumbingPartition B τ S hcharts hfirst hsecond A)
        (plumbingArea B τ S hcharts hfirst hsecond A)).re :=
  areaLog_re_conformal_one _ _ _ (Sum.inr ())
    (flatNeckWeightScalar_tsupport_subset B τ S hcharts hfirst hsecond A)

/-- The matched caps do not change the area-log coefficient of the base. -/
theorem matchedScalarArea_areaLog :
    (complexFibrePartitionHeatAreaLogIntegral (CitedInputs.baseLineAtlas S hcharts A)
        (CitedInputs.basePartition S hcharts A)
        (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L)).re =
      (complexFibrePartitionHeatAreaLogIntegral (CitedInputs.baseLineAtlas S hcharts A)
        (CitedInputs.basePartition S hcharts A) (CitedInputs.baseArea S hcharts A)).re :=
  areaLog_re_conformal_two _ _ _ (marked_ne B S e₁ e₂ he₁ he₂)
    (marked_disjoint B S e₁ e₂ he₁ he₂)
    (matchedCappedBaseWeightScalar_tsupport_subset B S hcharts A e₁ e₂ he₁ he₂ L)

/-- The constant heat coefficient of the flat-neck fibre. -/
theorem flatFibre_constantTerm :
    (complexFibreIntegratedHeatTwoTermExpansion _
      (plumbingPartition B τ S hcharts hfirst hsecond A)
      (flatScalarArea B τ S hcharts hfirst hsecond A)
      (plumbingUnitMetric B τ S hcharts hfirst hsecond A)).constantTerm =
    -(complexFibrePartitionHeatAreaLogIntegral (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (plumbingPartition B τ S hcharts hfirst hsecond A)
        (plumbingArea B τ S hcharts hfirst hsecond A)).re / (24 * Real.pi) := by
  rw [complexFibreIntegratedHeatTwoTermExpansion_constantTerm, flatScalarArea_areaLog]
  have h : complexFibrePartitionHeatLineLogIntegral
      (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
      (plumbingPartition B τ S hcharts hfirst hsecond A)
      (plumbingUnitMetric B τ S hcharts hfirst hsecond A) = 0 :=
    scalarUnitLineMetric_lineLogIntegral _ _ _ _
  rw [h, Complex.zero_re, zero_div, sub_zero]

/-- The constant heat coefficient of the matched capped base. -/
theorem matchedCapped_constantTerm :
    (complexFibreIntegratedHeatTwoTermExpansion _
      (CitedInputs.basePartition S hcharts A)
      (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L)
      (CitedInputs.baseUnitMetric S hcharts A)).constantTerm =
    -(complexFibrePartitionHeatAreaLogIntegral (CitedInputs.baseLineAtlas S hcharts A)
        (CitedInputs.basePartition S hcharts A) (CitedInputs.baseArea S hcharts A)).re /
      (24 * Real.pi) := by
  rw [complexFibreIntegratedHeatTwoTermExpansion_constantTerm, matchedScalarArea_areaLog]
  have h : complexFibrePartitionHeatLineLogIntegral (CitedInputs.baseLineAtlas S hcharts A)
      (CitedInputs.basePartition S hcharts A) (CitedInputs.baseUnitMetric S hcharts A) = 0 :=
    scalarUnitLineMetric_lineLogIntegral _ _ _ _
  rw [h, Complex.zero_re, zero_div, sub_zero]

end Member

/-! ### The pair -/

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀} (D : ScalarCutData p)

/-- **T7, area**: the leading heat coefficients of the four scalar surfaces cancel. -/
theorem scalarHeatLeadDD_eq_zero (m : ℕ) : scalarHeatLeadDD D m = 0 := by
  have h₁ := VolSplit.flatVol₁_eq p m
  have h₀ := VolSplit.flatVol₀_eq p m
  have c₁ := VolSplit.mcapVol₁_eq p (D.Lcap m)
  have c₀ := VolSplit.mcapVol₀_eq p (D.Lcap m)
  unfold scalarHeatLeadDD
  simp only [complexFibreIntegratedHeatTwoTermExpansion_leading]
  change flatVol₁ p m / Real.pi - flatVol₀ p m / Real.pi - mcapVol₁ p (D.Lcap m) / Real.pi +
    mcapVol₀ p (D.Lcap m) / Real.pi = 0
  rw [h₁, h₀, c₁, c₀]
  ring

/-- **T7, local log terms**: the constant heat coefficients of the four scalar surfaces cancel. -/
theorem scalarHeatConstDD_eq_zero (m : ℕ) : scalarHeatConstDD D m = 0 := by
  unfold scalarHeatConstDD
  rw [flatFibre_constantTerm, flatFibre_constantTerm, matchedCapped_constantTerm,
    matchedCapped_constantTerm,
    plumbing_areaLog_locality p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁
      p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁,
    plumbing_areaLog_locality p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀
      p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀,
    neckCurvatureTerm_congr p.matched,
    diskCurvatureTerm_congr (fun z hz => (p.matched z hz).1),
    diskCurvatureTerm_congr (fun z hz => (p.matched z hz).2)]
  ring

/-- **`hΦ` at matched radii**: for connected bases, `D.Φ m` is integrable on `(0, ∞)` for
every `m`. -/
theorem scalarCutData_hΦ (hD : MatchedRadii D) [ConnectedSpace X₁] [ConnectedSpace X₀] :
    ∀ m, IntegrableOn (D.Φ m) (Ioi 0) :=
  hΦ_of_heat D (scalarCutData_hδ_of_isMatched D hD) (scalarHeatLeadDD_eq_zero D)
    (scalarHeatConstDD_eq_zero D)

end Pair

end ArithCoh.Jorgenson.JoLu.ScalarHeat
