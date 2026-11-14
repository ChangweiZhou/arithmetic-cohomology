module

public import RequestProject.Archimedean.AnalyticJConstant
public import RequestProject.Jorgenson.Surface.PaperJ
public import RequestProject.Theta.SpinRefine.GaugeSpectral
public import RequestProject.Theta.SpinRefine.UnionSpectral
public import RequestProject.Theta.SpinRefine.CharTransport

/-!
# Item 2: `AnalyticSurfaceData.J` is Jorgenson's `paperJ` of the refined surface

For `D : AnalyticSurfaceData M κ` and **any** disc refinement `R` of `D.atlas` (with the square
roots `s` of `D.h` on its discs, `Q := (R.spinSqrt D.hw).toSpinAtlas`, and the area density
`D.refinedMetric R` = `D.A` read on `R`):

* `J_eq_paperJ`: `D.J` is `PaperJ.paperJ` of `D`'s own O- and S-data (`paperLogDetS_eq`,
  `paperLogDetO_eq`: both determinants are AtlasPort's; `thetaTerm_eq`);
* `paperLogDetS_refine`: S-part. Atlas/partition step (`paperLogDet_refine`, via the union atlas),
  then the `√h` gauge (`paperLogDet_gauge`): `(|h|²/A)^{1/2} = |s|² · A^{-1/2}`, i.e. the spin
  metric becomes `spinAnalyticMetric Q A` on `spinLineAtlas Q`, then a partition change;
* `paperStructureConstO_refine`: O-part, the same with the trivial cocycle and `s ≡ 1`;
* **`J_eq_refined_paperJ`**: `D.J = paperJ (surface O-data of (R.atlas, A_R)) (spinLineAtlas Q, …,
  spinAnalyticMetric Q A_R) D.period (ε/2) (ε'/2)` — the right side is, term for term, the body of
  Jorgenson's `surfacePaperJ R.atlas Q A_R D.period (ε/2) (ε'/2)`;
* **`J_eq_refined_marked`** (with item 3): for an adapted `R` there is moreover a marking `m'` of
  `R.atlas` by the same loops with `periodMatrix R.atlas m' = D.period` and, for the spin line of
  `Q`, characteristic exactly `D.char`.
-/

@[expose] public noncomputable section

open Set Filter Topology
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.AtlasIndependence
open ArithCoh.Theta.SpinRefine

namespace ArithCoh.Archimedean.AnalyticSurfaceData

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {κ : Type} [Fintype κ] [DecidableEq κ] (D : AnalyticSurfaceData M κ)

/-! ### `D.J` in Jorgenson's form on `D`'s own data -/

theorem paperLogDetS_eq (sc : HeatZetaBridge.SpectralControl D.eigenvalueS)
    (te : HeatZetaBridge.TwoTermExpansion D.eigenvalueS) :
    D.paperLogDetS sc te = PaperJ.paperLogDet D.lineAtlas D.partitionS D.areaS D.metricS := by
  have h := HeatZetaBridge.constructedZetaContinuation_eventuallyEq_zero_of_expansion sc te
    (complexFibreIntegratedHeatTwoTermExpansion D.lineAtlas D.partitionS D.areaS D.metricS)
  rw [PaperJ.paperLogDet_eq]
  unfold paperLogDetS analyticPaperLogDet Lemma62Surface.logDet complexFibreIntegratedZetaDeterminant
  rw [h.deriv_eq, h.eq_of_nhds]
  change _ = _ + Real.log 4 * Lemma62Surface.zetaZero D.lineAtlas D.partitionS D.areaS D.metricS
  rw [← Complex.ofReal_re (Lemma62Surface.zetaZero D.lineAtlas D.partitionS D.areaS D.metricS),
    ← Lemma62Surface.zetaZero_eq]
  rfl

theorem paperLogDetO_eq (sc : HeatZetaBridge.SpectralControl D.eigenvalueO)
    (te : HeatZetaBridge.TwoTermExpansion D.eigenvalueO) :
    D.paperLogDetO sc te = PaperJ.paperLogDet D.lineAtlasO D.partition D.A D.metricO := by
  have h := HeatZetaBridge.constructedZetaContinuation_eventuallyEq_zero_of_expansion sc te
    (complexFibreIntegratedHeatTwoTermExpansion D.lineAtlasO D.partition D.A D.metricO)
  rw [PaperJ.paperLogDet_eq]
  unfold paperLogDetO analyticPaperLogDet Lemma62Surface.logDet complexFibreIntegratedZetaDeterminant
  rw [h.deriv_eq, h.eq_of_nhds]
  change _ = _ + Real.log 4 * Lemma62Surface.zetaZero D.lineAtlasO D.partition D.A D.metricO
  rw [← Complex.ofReal_re (Lemma62Surface.zetaZero D.lineAtlasO D.partition D.A D.metricO),
    ← Lemma62Surface.zetaZero_eq]
  rfl

/-- The characteristic `(ε/2, ε'/2)` of `D.char` as real vectors. -/
def charAlpha : κ → ℝ := fun i => ((D.char.1 i).val : ℝ) / 2

/-- See `charAlpha`. -/
def charBeta : κ → ℝ := fun i => ((D.char.2 i).val : ℝ) / 2

theorem thetaTerm_eq : D.thetaTerm =
    ArithCoh.Jorgenson.Theta.thetaCharNormSq D.period D.charAlpha D.charBeta := by
  unfold thetaTerm analyticThetaCharNormSq ArithCoh.Jorgenson.Theta.thetaCharNormSq
  congr 3
  unfold ArithCoh.Theta.HalfChar.theta ArithCoh.Theta.thetaChar
    ArithCoh.Jorgenson.Theta.riemannThetaChar
  refine tsum_congr fun n => ?_
  simp [ArithCoh.Jorgenson.Theta.thetaCharTerm, ArithCoh.Theta.thetaQuad,
    ArithCoh.Theta.thetaPair, ArithCoh.Theta.intVec, ArithCoh.Theta.realVec, charAlpha, charBeta]

theorem J_eq_paperJ (scS : HeatZetaBridge.SpectralControl D.eigenvalueS)
    (teS : HeatZetaBridge.TwoTermExpansion D.eigenvalueS)
    (scO : HeatZetaBridge.SpectralControl D.eigenvalueO)
    (teO : HeatZetaBridge.TwoTermExpansion D.eigenvalueO) :
    D.J scS teS scO teO = PaperJ.paperJ D.lineAtlasO D.partition D.A D.metricO D.lineAtlas
      D.partitionS D.areaS D.metricS D.period D.charAlpha D.charBeta := by
  unfold J PaperJ.paperJ PaperJ.paperStructureConst
  rw [D.paperLogDetS_eq, D.paperLogDetO_eq, D.thetaTerm_eq]
  rfl

/-! ### The refined surface -/

/-- The spin witness `D.h`. -/
theorem hw : IsSpinWitness D.atlas D.spin D.h := ⟨fun k => ⟨D.h_holo k, D.h_ne_zero k⟩, D.h_spin⟩

variable (R : DiscRefinement D.atlas)

/-- `D.A` read on the refinement, as a conformal metric of `R.atlas`. -/
def refinedMetric : AtlasMetric R.atlas.chart where
  cover := R.atlas.cover
  holomorphic := R.atlas.holo
  weight a := D.A.weight (R.parent a)
  smooth a := (D.A.smooth (R.parent a)).mono (R.chart_target_subset a)
  positive a z hz := D.A.positive _ z (R.chart_target_subset a hz)
  transform a b z hz := by
    rw [show ⇑(transition R.atlas.chart a b) =
      ⇑(transition D.atlas.chart (R.parent a) (R.parent b)) from rfl]
    exact D.A.transition _ _ z (R.transition_source_subset a b hz)

/-- The refined `SpinAtlas`: square roots of `D.h` on the discs. -/
def refinedSpin : SpinAtlas R.atlas := (R.spinSqrt D.hw).toSpinAtlas

/-- A partition of the refined charts, for a line cocycle of `R.atlas`. -/
def refPartition (d : ArithCoh.Theta.LineCocycle R.atlas) :
    AtlasPort.ComplexFibreFiniteFramePartition d.toLineAtlas :=
  let Q := AtlasPort.scalarFramePartition R.atlas.chart R.atlas.cover R.atlas.holo
  ⟨Q.frames, Q.cover, Q.weight, Q.smooth, Q.nonneg, Q.sum_one, Q.support⟩

end ArithCoh.Archimedean.AnalyticSurfaceData
