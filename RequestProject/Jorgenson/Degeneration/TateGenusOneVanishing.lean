module

public import RequestProject.Jorgenson.Degeneration.TateGenusOneFlat
public import RequestProject.Jorgenson.Surface.HodgeStarStep

/-!
# C1′: genus-one vanishing of Jorgenson's J on the Tate fibres

**Main theorem** (`tate_plumbingPaperJ_eq_zero`). For every plumbing parameter `τ` (Codex's
`Parameter`, the small-τ range of the construction) and every base metric `A` on P¹, the paper's
J of the plumbing fibre `Fiber tateBase τ` — Codex's differential atlas, Codex's plumbed spin line
(base spin structure `tateP1Spin` = O(−1)) and Codex's **grafted** metric — with the Tate period
matrix `Ω = (τ′)`, `τ′ = (log τ − log 4)/2πi` (`tateOmega_eq`), and the characteristic of the Tate
spin kind (`tateSpinKind_characteristic`: `[0,½]` or `[0,0]`), vanishes:

  `plumbingPaperJ tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 … A (τ′) [char] = 0`,

under the single remaining hypothesis `h⁰(S) = 0` **at the grafted metric** (no zero modes of
Codex's spin Laplacian). `h⁰(S) = 0` at the flat metric is proved (`tateFlat_spin_zeroModes`).

**Proof.** (1) `logRatioWeight`: for two conformal metrics `G`, `F` on one finite holomorphic
atlas, `Φ = log(G/F)` is a well-defined bounded smooth weight with `e^Φ F = G` on chart targets
(`conformal_logRatio_weight`); (2) J only depends on the metric on chart targets
(`surfacePaperJ_congr`); (3) metric independence `surfacePaperJ_metric_independent'` (spin
Polyakov with the Hodge-star step proved, scalar Polyakov, connectedness `tateFiber_connected`)
moves J from the grafted metric to the flat metric; (4) `tateFlat_surfacePaperJ_eq_zero`.
No `sorry`, no axioms.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff Manifold Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Archimedean.AtlasPort.AtlasIndependence
open ArithCoh.Archimedean.AtlasPort.PaperJ
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Archimedean.AtlasPort.PaperJ.TorusSpectrum
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

/-! ### The log-ratio of two conformal metrics -/

section Ratio

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] (S : FiniteHolAtlas M)
  (A B : AtlasMetric S.chart)

theorem atlasMetric_ratio_eq {i j : S.ι} {p : M} (hi : p ∈ (S.chart i).source)
    (hj : p ∈ (S.chart j).source) :
    A.weight i (S.chart i p) / B.weight i (S.chart i p) =
      A.weight j (S.chart j p) / B.weight j (S.chart j p) := by
  have hz : S.chart i p ∈ (transition S.chart i j).source := by
    refine ⟨(S.chart i).map_source hi, ?_⟩
    change (S.chart i).symm (S.chart i p) ∈ (S.chart j).source
    rw [(S.chart i).left_inv hi]
    exact hj
  have hT : transition S.chart i j (S.chart i p) = S.chart j p := by
    change S.chart j ((S.chart i).symm (S.chart i p)) = _
    rw [(S.chart i).left_inv hi]
  have hA := A.transform i j _ hz
  have hB := B.transform i j _ hz
  rw [hT] at hA hB
  have hBj := B.positive j _ ((S.chart j).map_source hj)
  have hBi := B.positive i _ ((S.chart i).map_source hi)
  have hn : Complex.normSq (deriv (transition S.chart i j) (S.chart i p)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hB
    linarith
  rw [hA, hB, mul_div_mul_left _ _ hn]

/-- `log (A/B)` at a point, read in a chosen chart. -/
def logRatioFn (p : M) : ℝ :=
  Real.log (A.weight (S.cover p).choose (S.chart (S.cover p).choose p) /
    B.weight (S.cover p).choose (S.chart (S.cover p).choose p))

theorem logRatioFn_eq {i : S.ι} {p : M} (hp : p ∈ (S.chart i).source) :
    logRatioFn S A B p = Real.log (A.weight i (S.chart i p) / B.weight i (S.chart i p)) := by
  unfold logRatioFn
  rw [atlasMetric_ratio_eq S A B (S.cover p).choose_spec hp]

theorem ratio_contDiffOn (i : S.ι) :
    ContDiffOn ℝ ∞ (fun z => Real.log (A.weight i z / B.weight i z)) (S.chart i).target :=
  ((A.smooth i).div (B.smooth i) (fun z hz => (B.positive i z hz).ne')).log
    (fun z hz => (div_pos (A.positive i z hz) (B.positive i z hz)).ne')

theorem logRatioFn_smooth (i : S.ι) :
    ContDiffOn ℝ ∞ (fun z => logRatioFn S A B ((S.chart i).symm z)) (S.chart i).target := by
  refine (ratio_contDiffOn S A B i).congr fun z hz => ?_
  rw [logRatioFn_eq S A B ((S.chart i).map_target hz), (S.chart i).right_inv hz]

theorem logRatioFn_continuous : Continuous (logRatioFn S A B) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i, hi⟩ := S.cover p
  have hg : ContinuousOn (fun q => Real.log (A.weight i (S.chart i q) / B.weight i (S.chart i q)))
      (S.chart i).source :=
    (ratio_contDiffOn S A B i).continuousOn.comp (S.chart i).continuousOn
      (fun q hq => (S.chart i).map_source hq)
  refine ((hg.continuousAt ((S.chart i).open_source.mem_nhds hi))).congr ?_
  filter_upwards [(S.chart i).open_source.mem_nhds hi] with q hq
  exact (logRatioFn_eq S A B hq).symm

theorem logRatio_bounded : ∃ C : ℝ, ∀ p, |logRatioFn S A B p| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (logRatioFn_continuous S A B).continuousOn
  exact ⟨C, fun p => by simpa [Real.norm_eq_abs] using hC p (mem_univ p)⟩

/-- **The conformal weight `Φ = log(A/B)`** as a bounded smooth weight on the surface. -/
def logRatioWeight : ComplexFibreSmoothWeight (surfaceScalarAtlas S) where
  fn := logRatioFn S A B
  smooth i := logRatioFn_smooth S A B i
  bound := max (Classical.choose (logRatio_bounded S A B)) 0
  bound_nonneg := le_max_right _ _
  abs_le p := (Classical.choose_spec (logRatio_bounded S A B) p).trans (le_max_left _ _)

/-- `e^Φ B = A` on every chart target. -/
theorem conformal_logRatio_weight (i : S.ι) {z : ℂ} (hz : z ∈ (S.chart i).target) :
    (conformalAtlasMetric S B (logRatioWeight S A B)).weight i z = A.weight i z := by
  have hz' : z ∈ (complexFibreLineFrameChart (surfaceScalarAtlas S) i).target := hz
  have hch : (logRatioWeight S A B).chart i z = logRatioFn S A B ((S.chart i).symm z) :=
    ArithCoh.Archimedean.AtlasPort.ComplexFibreSmoothWeight.chart_of_mem (logRatioWeight S A B) i hz'
  rw [conformalAtlasMetric_weight, hch]
  change Real.exp (1 * logRatioFn S A B ((S.chart i).symm z)) * B.weight i z = A.weight i z
  rw [logRatioFn_eq S A B ((S.chart i).map_target hz), (S.chart i).right_inv hz, one_mul,
    Real.exp_log (div_pos (A.positive i z hz) (B.positive i z hz))]
  have := (B.positive i z hz).ne'
  field_simp

end Ratio

/-! ### J only sees the metric on chart targets -/

section Congr

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] (S : FiniteHolAtlas M)
  (Q : SpinAtlas S) {A A' : AtlasMetric S.chart}
  (h : ∀ i z, z ∈ (S.chart i).target → A.weight i z = A'.weight i z)

include h in
theorem spin_invariants_congr :
    PaperJ.paperLogDet (spinLineAtlas Q) (spinAnalyticPartition Q) (spinAnalyticArea Q A)
        (spinAnalyticMetric Q A) =
      PaperJ.paperLogDet (spinLineAtlas Q) (spinAnalyticPartition Q) (spinAnalyticArea Q A')
        (spinAnalyticMetric Q A') ∧
    Nat.card (HeatZetaBridge.ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue
        (spinLineAtlas Q) (spinAnalyticPartition Q) (spinAnalyticArea Q A)
        (spinAnalyticMetric Q A))) =
      Nat.card (HeatZetaBridge.ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue
        (spinLineAtlas Q) (spinAnalyticPartition Q) (spinAnalyticArea Q A')
        (spinAnalyticMetric Q A'))) := by
  have hS := spectralInvariants_partition_indep (spinAnalyticPartition Q) (spinAnalyticPartition Q)
    (A := spinAnalyticArea Q A) (A' := spinAnalyticArea Q A') (H := spinAnalyticMetric Q A)
    (H' := spinAnalyticMetric Q A') (fun i z hz => h i z hz) (fun i z hz => by
      change 1 / Real.sqrt (A.weight i z) = 1 / Real.sqrt (A'.weight i z)
      rw [h i z hz])
  exact ⟨hS.2.2.2.2.1, hS.2.2.2.1⟩

include h in
/-- J depends on the conformal metric only through its weights on the chart targets. -/
theorem surfacePaperJ_congr {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : Matrix ι ι ℂ)
    (α β : ι → ℝ) : surfacePaperJ S Q A Ω α β = surfacePaperJ S Q A' Ω α β := by
  have hO := spectralInvariants_partition_indep (surfaceScalarPartition S) (surfaceScalarPartition S)
    (A := surfaceScalarArea S A) (A' := surfaceScalarArea S A') (H := surfaceScalarMetric S)
    (H' := surfaceScalarMetric S) (fun i z hz => h i z hz) (fun _ _ _ => rfl)
  rw [surfacePaperJ_eq, surfacePaperJ_eq]
  unfold surfaceSpinPaperLogDet surfaceStructureConst
  rw [(spin_invariants_congr S Q h).1, hO.2.2.2.2.2]

end Congr

/-! ### The Tate fibre is connected -/

theorem tateFiber_connected (τ : Parameter) : ConnectedSpace (Fiber tateBase τ) := by
  rw [connectedSpace_iff_univ]
  have h : Set.range (fun q : ℝ × ℝ => (tateHomeomorph τ).symm (mk q)) = univ := by
    refine eq_univ_of_forall fun p => ⟨lift (false, false) (tateHomeomorph τ p), ?_⟩
    simp only [mk_lift, Homeomorph.symm_apply_apply]
  rw [← h]
  exact isConnected_range ((tateHomeomorph τ).symm.continuous.comp continuous_mk)

/-! ### C1′ -/

/-- Codex's grafted metric on the Tate fibre. -/
abbrev tateGrafted (τ : Parameter) (A : AtlasMetric (baseMetricChart (X := ProjLine))) :
    AtlasMetric (tateDiffAtlas τ).chart :=
  plumbingSpinAtlasMetric tateBase τ tateP1Atlas tateP1_hcharts
    (tateP1_he₁ ▸ tateP1_hcharts tateE1) (tateP1_he₂ ▸ tateP1_hcharts tateE2) A

/-- The conformal weight `Φ = log(grafted/flat)` on the Tate fibre. -/
abbrev tateConformalWeight (τ : Parameter) (A : AtlasMetric (baseMetricChart (X := ProjLine))) :=
  logRatioWeight (tateDiffAtlas τ) (tateGrafted τ A) (tateFlatD τ)

/-- **C1′ (genus-one vanishing on the Tate fibres).** For every plumbing parameter `τ` and base
metric `A`, J of `Fiber tateBase τ` with Codex's grafted metric and Codex's plumbed spin line, the
Tate period `Ω = (τ′)` and the characteristic of `tateSpinKind τ`, is `0` — provided Codex's spin
Laplacian at the grafted metric has no zero modes (`h⁰(S) = 0`). -/
theorem tate_plumbingPaperJ_eq_zero (τ : Parameter)
    (A : AtlasMetric (baseMetricChart (X := ProjLine)))
    (h0 : Nat.card (HeatZetaBridge.ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue
      (plumbingSpinLineAtlas tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁ tateP1_he₂
        tateP1_hcharts)
      (plumbingSpinAnalyticPartition tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁
        tateP1_he₂ tateP1_hcharts)
      (plumbingSpinAnalyticArea tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁
        tateP1_he₂ tateP1_hcharts A)
      (plumbingSpinAnalyticMetric tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁
        tateP1_he₂ tateP1_hcharts A))) = 0) :
    plumbingPaperJ tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁ tateP1_he₂
      tateP1_hcharts A (tateOmega τ) (tateCharA τ) (tateCharB τ) = 0 := by
  have hc : ∀ i z, z ∈ ((tateDiffAtlas τ).chart i).target →
      (conformalAtlasMetric (tateDiffAtlas τ) (tateFlatD τ) (tateConformalWeight τ A)).weight i z =
        (tateGrafted τ A).weight i z :=
    fun i z hz => conformal_logRatio_weight (tateDiffAtlas τ) (tateGrafted τ A) (tateFlatD τ) i hz
  have h0₁ := (spin_invariants_congr (tateDiffAtlas τ) (tateFiberSpin τ) hc).2.trans h0
  change surfacePaperJ (tateDiffAtlas τ) (tateFiberSpin τ) (tateGrafted τ A) (tateOmega τ)
    (tateCharA τ) (tateCharB τ) = 0
  rw [← surfacePaperJ_congr (tateDiffAtlas τ) (tateFiberSpin τ) hc,
    surfacePaperJ_metric_independent' (tateDiffAtlas τ) (tateFiberSpin τ) (tateFlatD τ)
      (tateConformalWeight τ A) (tateFiber_connected τ) (tateFlat_spin_zeroModes τ) h0₁]
  exact tateFlat_surfacePaperJ_eq_zero τ

/-- The same with the period written as `τ′ = tatePeriod τ`. -/
theorem tate_plumbingPaperJ_eq_zero' (τ : Parameter)
    (A : AtlasMetric (baseMetricChart (X := ProjLine)))
    (h0 : Nat.card (HeatZetaBridge.ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue
      (plumbingSpinLineAtlas tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁ tateP1_he₂
        tateP1_hcharts)
      (plumbingSpinAnalyticPartition tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁
        tateP1_he₂ tateP1_hcharts)
      (plumbingSpinAnalyticArea tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁
        tateP1_he₂ tateP1_hcharts A)
      (plumbingSpinAnalyticMetric tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁
        tateP1_he₂ tateP1_hcharts A))) = 0) :
    plumbingPaperJ tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁ tateP1_he₂
      tateP1_hcharts A !![tatePeriod τ]
      (fun _ => (genusOneSpinCharacteristic (tateSpinKind τ)).1)
      (fun _ => (genusOneSpinCharacteristic (tateSpinKind τ)).2) = 0 := by
  rw [← tateOmega_eq]
  exact tate_plumbingPaperJ_eq_zero τ A h0

end ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
