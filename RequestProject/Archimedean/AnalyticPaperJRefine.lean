module

public import RequestProject.Archimedean.AnalyticPaperJBridge

/-!
# Item 2: `D.J` equals Jorgenson's `paperJ` of the refined `GeometricSurface` data

See `AnalyticPaperJBridge` for the overview. Here:

* `paperLogDetS_refine`: `log det(4Δ_S)` of `(D.lineAtlas, D.partitionS, D.areaS, D.metricS)` is
  that of `(spinLineAtlas Q, spinAnalyticPartition Q, spinAnalyticArea Q A_R, spinAnalyticMetric Q A_R)`;
* `paperStructureConstO_refine`: the O structure constant of `(D.lineAtlasO, D.partition, D.A, 1)`
  is that of the scalar data of `(R.atlas, A_R)` (`surfaceScalar*` of `SurfacePaperJ`);
* **`J_eq_refined_paperJ`**, **`J_eq_refined_marked`**.
-/

@[expose] public noncomputable section

open Set Filter Topology
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.AtlasIndependence
open ArithCoh.Theta.SpinRefine

namespace ArithCoh.Archimedean.AnalyticSurfaceData

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {κ : Type} [Fintype κ] [DecidableEq κ] (D : AnalyticSurfaceData M κ) (R : DiscRefinement D.atlas)

/-- **S-part.** After the `√h` gauge the spin metric `(|h|²/A)^{1/2}` is `spinAnalyticMetric Q A`. -/
theorem paperLogDetS_refine :
    PaperJ.paperLogDet D.lineAtlas D.partitionS D.areaS D.metricS =
      PaperJ.paperLogDet (spinLineAtlas (D.refinedSpin R)) (spinAnalyticPartition (D.refinedSpin R))
        (spinAnalyticArea (D.refinedSpin R) (D.refinedMetric R))
        (spinAnalyticMetric (D.refinedSpin R) (D.refinedMetric R)) := by
  set Q' := R.spinSqrt D.hw
  have h1 := (R.paperLogDet_refine (c := D.spin) D.areaS D.metricS D.partitionS
    (D.refPartition R (R.restrictCocycle D.spin))).1
  have hrel : ∀ a b z, z ∈ ((R.atlas.chart a).symm.trans (R.atlas.chart b)).source →
      spinLineCoeff (D.refinedSpin R) a b z * Q'.s b (((R.atlas.chart a).symm.trans
        (R.atlas.chart b)) z) = Q'.s a z * (R.restrictCocycle D.spin).coeff a b z := by
    intro a b z hz
    change spinLineCoeff Q'.toSpinAtlas a b z * _ = _
    rw [Q'.spinLineCoeff_toSpinAtlas]
    change (R.restrictCocycle D.spin).coeff a b z * Q'.s a z / Q'.s b (transition R.atlas.chart a b z) *
      Q'.s b (transition R.atlas.chart a b z) = _
    rw [div_mul_cancel₀ _ (Q'.s_ne (SpinSqrt.transition_mem_target hz))]
    ring
  have hH : ∀ a z, z ∈ (R.atlas.chart a).target → (R.refMetric D.metricS).weight a z =
      (spinAnalyticMetric (D.refinedSpin R) (D.refinedMetric R)).weight a z *
        Complex.normSq (Q'.s a z) := by
    intro a z hz
    change Real.sqrt (‖D.h (R.parent a) z‖ ^ 2 / D.A.weight (R.parent a) z) =
      1 / Real.sqrt (D.A.weight (R.parent a) z) * Complex.normSq (Q'.s a z)
    have hsq := Q'.s_sq a z hz
    change _ = D.h (R.parent a) z at hsq
    have hs2 : ‖D.h (R.parent a) z‖ = Complex.normSq (Q'.s a z) := by
      rw [← hsq, norm_pow, Complex.normSq_eq_norm_sq]
    rw [hs2, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Complex.normSq_nonneg _)]
    ring
  have h2 := (Gauge.paperLogDet_gauge (𝔛 := (R.restrictCocycle D.spin).toLineAtlas)
    (g := spinLineCoeff (D.refinedSpin R)) (g_zero := (spinLineAtlas (D.refinedSpin R)).coeff_zero)
    (g_an := (spinLineAtlas (D.refinedSpin R)).coeff_analytic)
    (g_self := (spinLineAtlas (D.refinedSpin R)).coeff_self)
    (g_comp := (spinLineAtlas (D.refinedSpin R)).coeff_comp) Q'.s Q'.s_diff
    (fun a z hz => Q'.s_ne hz) hrel (D.refPartition R (R.restrictCocycle D.spin))
    (R.refArea D.areaS) (R.refMetric D.metricS)
    (spinAnalyticMetric (D.refinedSpin R) (D.refinedMetric R)) hH).1
  have h3 := (spectralInvariants_partition_indep (𝔛 := spinLineAtlas (D.refinedSpin R))
    (Gauge.castPartition (D.refPartition R (R.restrictCocycle D.spin)))
    (spinAnalyticPartition (D.refinedSpin R)) (A := Gauge.castArea (R.refArea D.areaS))
    (A' := spinAnalyticArea (D.refinedSpin R) (D.refinedMetric R))
    (H := spinAnalyticMetric (D.refinedSpin R) (D.refinedMetric R))
    (H' := spinAnalyticMetric (D.refinedSpin R) (D.refinedMetric R))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)).2.2.2.2.1
  exact h1.trans (h2.trans h3)

/-- **O-part.** The structure constant of the trivial line is that of the refined scalar data. -/
theorem paperStructureConstO_refine :
    PaperJ.paperStructureConst D.lineAtlasO D.partition D.A D.metricO =
      PaperJ.paperStructureConst (scalarLineAtlas R.atlas.chart R.atlas.cover R.atlas.holo)
        (scalarFramePartition R.atlas.chart R.atlas.cover R.atlas.holo)
        (atlasMetricAreaDensity (D.refinedMetric R))
        (scalarUnitLineMetric R.atlas.chart R.atlas.cover R.atlas.holo) := by
  have h1 := (R.paperLogDet_refine (c := trivialCocycle D.atlas) D.A D.metricO D.partition
    (D.refPartition R (R.restrictCocycle (trivialCocycle D.atlas)))).2
  have hrel : ∀ a b z, z ∈ ((R.atlas.chart a).symm.trans (R.atlas.chart b)).source →
      scalarCoeff R.atlas.chart a b z * (fun _ _ => (1 : ℂ)) b
        (((R.atlas.chart a).symm.trans (R.atlas.chart b)) z) =
      (fun _ _ => (1 : ℂ)) a z * (R.restrictCocycle (trivialCocycle D.atlas)).coeff a b z := by
    intro a b z hz
    rw [scalarCoeff_of_mem _ hz, R.restrictCocycle_coeff_of_mem _ hz]
    change (1 : ℂ) * 1 = 1 * scalarCoeff D.atlas.chart (R.parent a) (R.parent b) z
    rw [scalarCoeff_of_mem _ (R.transition_source_subset a b hz)]
  have h2 := (Gauge.paperLogDet_gauge
    (𝔛 := (R.restrictCocycle (trivialCocycle D.atlas)).toLineAtlas)
    (g := scalarCoeff R.atlas.chart)
    (g_zero := (scalarLineAtlas R.atlas.chart R.atlas.cover R.atlas.holo).coeff_zero)
    (g_an := (scalarLineAtlas R.atlas.chart R.atlas.cover R.atlas.holo).coeff_analytic)
    (g_self := (scalarLineAtlas R.atlas.chart R.atlas.cover R.atlas.holo).coeff_self)
    (g_comp := (scalarLineAtlas R.atlas.chart R.atlas.cover R.atlas.holo).coeff_comp)
    (fun _ _ => (1 : ℂ)) (fun _ => differentiableOn_const 1) (fun _ _ _ => one_ne_zero) hrel
    (D.refPartition R _) (R.refArea (c := trivialCocycle D.atlas) D.A)
    (R.refMetric (c := trivialCocycle D.atlas) D.metricO)
    (scalarUnitLineMetric R.atlas.chart R.atlas.cover R.atlas.holo)
    (fun a z _ => by change (1 : ℝ) = 1 * Complex.normSq 1; simp)).2
  have h3 := (spectralInvariants_partition_indep
    (𝔛 := scalarLineAtlas R.atlas.chart R.atlas.cover R.atlas.holo)
    (Gauge.castPartition (D.refPartition R (R.restrictCocycle (trivialCocycle D.atlas))))
    (scalarFramePartition R.atlas.chart R.atlas.cover R.atlas.holo)
    (A := Gauge.castArea (R.refArea (c := trivialCocycle D.atlas) D.A)) (A' := atlasMetricAreaDensity (D.refinedMetric R))
    (H := scalarUnitLineMetric R.atlas.chart R.atlas.cover R.atlas.holo)
    (H' := scalarUnitLineMetric R.atlas.chart R.atlas.cover R.atlas.holo)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)).2.2.2.2.2
  exact h1.trans (h2.trans h3)

/-- **Item 2.** For any disc refinement `R` of `D.atlas`, `D.J` is Jorgenson's `paperJ` of the
refined surface `(R.atlas, Q = D.refinedSpin R, A_R = D.refinedMetric R)` with `Ω = D.period` and
characteristic `(ε/2, ε'/2) = D.char / 2`. The right side is term for term the body of
`surfacePaperJ R.atlas (D.refinedSpin R) (D.refinedMetric R) D.period D.charAlpha D.charBeta`. -/
theorem J_eq_refined_paperJ (scS : HeatZetaBridge.SpectralControl D.eigenvalueS)
    (teS : HeatZetaBridge.TwoTermExpansion D.eigenvalueS)
    (scO : HeatZetaBridge.SpectralControl D.eigenvalueO)
    (teO : HeatZetaBridge.TwoTermExpansion D.eigenvalueO) :
    D.J scS teS scO teO = PaperJ.paperJ
      (scalarLineAtlas R.atlas.chart R.atlas.cover R.atlas.holo)
      (scalarFramePartition R.atlas.chart R.atlas.cover R.atlas.holo)
      (atlasMetricAreaDensity (D.refinedMetric R))
      (scalarUnitLineMetric R.atlas.chart R.atlas.cover R.atlas.holo)
      (spinLineAtlas (D.refinedSpin R)) (spinAnalyticPartition (D.refinedSpin R))
      (spinAnalyticArea (D.refinedSpin R) (D.refinedMetric R))
      (spinAnalyticMetric (D.refinedSpin R) (D.refinedMetric R))
      D.period D.charAlpha D.charBeta := by
  rw [D.J_eq_paperJ]
  unfold PaperJ.paperJ
  rw [D.paperLogDetS_refine R, D.paperStructureConstO_refine R]

/-- **Items 2 + 3.** On a connected `M` there is a disc refinement `R` and a marking `m'` of
`R.atlas` (same loops as `D.m`) such that `D.J` is `paperJ` of the refined surface with
`Ω = D.period = periodMatrix R.atlas m'`, and `D.char` is the spin characteristic, with respect
to `m'`, of every spin line of `R.atlas` with the coefficients of `D.refinedSpin R` (such as
Jorgenson's `spinCocycle (D.refinedSpin R)`): the refined `GeometricSurface`'s period matrix and
characteristic are its own. -/
theorem J_eq_refined_marked [ConnectedSpace M]
    (scS : HeatZetaBridge.SpectralControl D.eigenvalueS)
    (teS : HeatZetaBridge.TwoTermExpansion D.eigenvalueS)
    (scO : HeatZetaBridge.SpectralControl D.eigenvalueO)
    (teO : HeatZetaBridge.TwoTermExpansion D.eigenvalueO) :
    ∃ (R : DiscRefinement D.atlas) (m' : ArithCoh.Theta.SymplecticMarking R.atlas κ),
      D.J scS teS scO teO = PaperJ.paperJ
        (scalarLineAtlas R.atlas.chart R.atlas.cover R.atlas.holo)
        (scalarFramePartition R.atlas.chart R.atlas.cover R.atlas.holo)
        (atlasMetricAreaDensity (D.refinedMetric R))
        (scalarUnitLineMetric R.atlas.chart R.atlas.cover R.atlas.holo)
        (spinLineAtlas (D.refinedSpin R)) (spinAnalyticPartition (D.refinedSpin R))
        (spinAnalyticArea (D.refinedSpin R) (D.refinedMetric R))
        (spinAnalyticMetric (D.refinedSpin R) (D.refinedMetric R))
        D.period D.charAlpha D.charBeta ∧
      ArithCoh.Theta.periodMatrix R.atlas m' = D.period ∧
      ∀ (d : ArithCoh.Theta.LineCocycle R.atlas) (hd : ArithCoh.Theta.SpinData R.atlas d),
        d.coeff = spinLineCoeff (D.refinedSpin R) →
        ArithCoh.Theta.IsSpinCharacteristic R.atlas m' d hd D.char := by
  obtain ⟨R, n, hA, hB⟩ := DiscRefinement.exists_adapted_marking D.m
  exact ⟨R, DiscRefinement.transportMarking D.m hA hB, D.J_eq_refined_paperJ R scS teS scO teO,
    DiscRefinement.periodMatrix_transport D.m hA hB, fun d hd hdc =>
      (DiscRefinement.isSpinCharacteristic_transport_iff D.hw D.m hA hB D.hspin d hd hdc
        D.char).mpr D.char_spec⟩

end ArithCoh.Archimedean.AnalyticSurfaceData
