module

public import RequestProject.Archimedean.XSigmaAnalyticJConstant
public import RequestProject.Jorgenson.Surface.PaperJ

/-!
# J1: the `S`-determinant and θ-term of `XSigmaAnalyticSurfaceData.J` are Jorgenson's

For `D : XSigmaAnalyticSurfaceData` and any spectral data `(sc, te)` of `D*D` on the spin line,
on `D.lineAtlas` with our partition `D.partitionS`, area `D.areaS` and spin metric `D.metricS`:

* `zetaS_eventuallyEq`: `D.zetaS sc te` agrees near `0` with Jorgenson's
  `complexFibreIntegratedSpectralZeta` (built from his own `complexFibreIntegratedHeatSpectralControl`
  and `complexFibreIntegratedHeatTwoTermExpansion`);
* `logDetS_eq_logDet`: `D.logDetS sc te = Lemma62Surface.logDet …`;
* `zetaZeroS_eq_zetaZero`: `D.zetaZeroS sc te = Lemma62Surface.zetaZero …`;
* `paperLogDetS_eq_paperLogDet`: `D.paperLogDetS sc te = PaperJ.paperLogDet …`;
* `thetaTerm_eq_thetaCharNormSq`: `D.thetaTerm = thetaCharNormSq D.period (ε/2) (ε'/2)`;
* `J_eq_paperJ_form`: `D.J sc te = 4 (paperLogDet_S + (paperLogDetO − log vol)/2 − log ‖θ[ε]‖²)`.

The `O`-part (`D.paperLogDetO`, `D.vol`) stays on our scheme-based complex-fibre stack: it is not
definitionally an AtlasPort quantity, so it is not identified with `PaperJ.paperStructureConst` here.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

open AlgebraicGeometry ArithCoh.Curves

namespace ArithCoh.Archimedean.XSigmaAnalyticSurfaceData

local instance xSigmaAnalyticPaperJBridgeTopology {K : Type} [Field K] [NumberField K]
    {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ} :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {κ : Type} [Fintype κ] [DecidableEq κ] (D : XSigmaAnalyticSurfaceData C σ hSmooth κ)
  (sc : HeatZetaBridge.SpectralControl D.eigenvalueS)
  (te : HeatZetaBridge.TwoTermExpansion D.eigenvalueS)

/-- Our spin zeta function agrees near `0` with Jorgenson's on the same data. -/
theorem zetaS_eventuallyEq : D.zetaS sc te =ᶠ[𝓝 (0 : ℂ)]
    AtlasPort.complexFibreIntegratedSpectralZeta D.lineAtlas D.partitionS D.areaS D.metricS :=
  HeatZetaBridge.constructedZetaContinuation_eventuallyEq_zero_of_expansion sc te
    (AtlasPort.complexFibreIntegratedHeatTwoTermExpansion D.lineAtlas D.partitionS D.areaS
      D.metricS)

theorem logDetS_eq_logDet : D.logDetS sc te =
    AtlasPort.Lemma62Surface.logDet D.lineAtlas D.partitionS D.areaS D.metricS := by
  unfold logDetS detS AtlasPort.Lemma62Surface.logDet
    AtlasPort.complexFibreIntegratedZetaDeterminant
  rw [(D.zetaS_eventuallyEq sc te).deriv_eq]

theorem zetaZeroS_eq_zetaZero : D.zetaZeroS sc te =
    AtlasPort.Lemma62Surface.zetaZero D.lineAtlas D.partitionS D.areaS D.metricS := by
  unfold zetaZeroS
  rw [(D.zetaS_eventuallyEq sc te).eq_of_nhds, AtlasPort.Lemma62Surface.zetaZero_eq,
    Complex.ofReal_re]

/-- **`log det′(4 D*D)` on `S` is Jorgenson's `paperLogDet`** on `D.lineAtlas`. -/
theorem paperLogDetS_eq_paperLogDet : D.paperLogDetS sc te =
    AtlasPort.PaperJ.paperLogDet D.lineAtlas D.partitionS D.areaS D.metricS := by
  rw [AtlasPort.PaperJ.paperLogDet_eq, ← D.logDetS_eq_logDet sc te,
    ← D.zetaZeroS_eq_zetaZero sc te]
  rfl

/-- The characteristic `(ε/2, ε'/2)` of `D.char` as real vectors. -/
def charAlpha : κ → ℝ := fun i => ((D.char.1 i).val : ℝ) / 2

/-- See `charAlpha`. -/
def charBeta : κ → ℝ := fun i => ((D.char.2 i).val : ℝ) / 2

/-- **The θ-term is Jorgenson's `thetaCharNormSq`** at `(Ω, ε/2, ε'/2)`. -/
theorem thetaTerm_eq_thetaCharNormSq : D.thetaTerm =
    ArithCoh.Jorgenson.Theta.thetaCharNormSq D.period D.charAlpha D.charBeta := by
  unfold thetaTerm xSigmaThetaCharNormSq ArithCoh.Jorgenson.Theta.thetaCharNormSq
  congr 3
  unfold ArithCoh.Theta.HalfChar.theta ArithCoh.Theta.thetaChar
    ArithCoh.Jorgenson.Theta.riemannThetaChar
  refine tsum_congr fun n => ?_
  simp [ArithCoh.Jorgenson.Theta.thetaCharTerm, ArithCoh.Theta.thetaQuad,
    ArithCoh.Theta.thetaPair, ArithCoh.Theta.intVec, ArithCoh.Theta.realVec, charAlpha,
    charBeta]

/-- **J1.** `D.J` in Jorgenson's `paperJ` form: the `S`-determinant is `PaperJ.paperLogDet` on
`(D.lineAtlas, D.partitionS, D.areaS, D.metricS)`, the θ-term is `thetaCharNormSq` at
`(D.period, ε/2, ε'/2)`; the `O`-part is our `(D.paperLogDetO − log D.vol)/2`. -/
theorem J_eq_paperJ_form : D.J sc te =
    4 * (AtlasPort.PaperJ.paperLogDet D.lineAtlas D.partitionS D.areaS D.metricS +
      (D.paperLogDetO - Real.log D.vol) / 2 -
      Real.log (ArithCoh.Jorgenson.Theta.thetaCharNormSq D.period D.charAlpha D.charBeta)) := by
  rw [← D.paperLogDetS_eq_paperLogDet sc te, ← D.thetaTerm_eq_thetaCharNormSq]
  rfl

end ArithCoh.Archimedean.XSigmaAnalyticSurfaceData
