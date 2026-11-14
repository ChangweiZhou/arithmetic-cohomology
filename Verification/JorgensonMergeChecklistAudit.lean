import RequestProject.Archimedean.AnalyticPaperJRefine
import RequestProject.Theta.SpinRefine.SpinAtlasOfSpinData
import RequestProject.Theta.SpinRefine.CharTransport
import RequestProject.Jorgenson.Surface.SurfacePaperJ
import RequestProject.Jorgenson.ForwardJorgensonThetaBridge

/-! Merge checklist (a) and (b) from `docs/Jorgenson/ROADMAP.md` ("Deligne-branch bridge
patches complete (2026-11-14)"), checked at the merge of `origin/jorgenson/branch` into
`codex/mumford-branch` (2026-11-14).

(a) `(D.J_eq_refined_paperJ R …).trans rfl` closes against Jorgenson's `surfacePaperJ`.
(b) `spinCocycle (spinAtlasOfSpinData hc)` is the `√h`-gauged cocycle `Q.gauge`, via
    `Q.eq_gauge_of_coeff (spinCocycle Q.toSpinAtlas) rfl`. -/

open ArithCoh.Theta ArithCoh.Theta.SpinRefine
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort

namespace ArithCoh.MergeChecklist

section A

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {κ : Type} [Fintype κ] [DecidableEq κ] (D : AnalyticSurfaceData M κ)
  (R : DiscRefinement D.atlas)

/-- **Checklist (a).** `D.J` is Jorgenson's `surfacePaperJ` of the refined surface. -/
theorem J_eq_refined_surfacePaperJ (scS : HeatZetaBridge.SpectralControl D.eigenvalueS)
    (teS : HeatZetaBridge.TwoTermExpansion D.eigenvalueS)
    (scO : HeatZetaBridge.SpectralControl D.eigenvalueO)
    (teO : HeatZetaBridge.TwoTermExpansion D.eigenvalueO) :
    D.J scS teS scO teO = PaperJ.surfacePaperJ R.atlas (D.refinedSpin R) (D.refinedMetric R)
      D.period D.charAlpha D.charBeta :=
  (D.J_eq_refined_paperJ R scS teS scO teO).trans rfl

end A

section B

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] {S : FiniteHolAtlas M}

/-- **Checklist (b).** Jorgenson's `spinCocycle` of the constructed `SpinAtlas` is the gauge. -/
theorem spinCocycle_spinAtlasOfSpinData {c : LineCocycle S} (hc : SpinData S c) :
    ArithCoh.Jorgenson.ThetaBridge.spinCocycle (spinAtlasOfSpinData hc) =
      ((discRefinement S).spinSqrt ((spinData_iff S c).mp hc).choose_spec).gauge :=
  let Q := (discRefinement S).spinSqrt ((spinData_iff S c).mp hc).choose_spec
  Q.eq_gauge_of_coeff (ArithCoh.Jorgenson.ThetaBridge.spinCocycle Q.toSpinAtlas) rfl

end B

end ArithCoh.MergeChecklist

#print axioms ArithCoh.MergeChecklist.J_eq_refined_surfacePaperJ
#print axioms ArithCoh.MergeChecklist.spinCocycle_spinAtlasOfSpinData
