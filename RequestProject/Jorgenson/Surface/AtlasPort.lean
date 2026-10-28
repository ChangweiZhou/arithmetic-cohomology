module

public import RequestProject.Jorgenson.Surface.AtlasPlumbing
public import RequestProject.Jorgenson.Surface.AtlasComplexFibre
public import RequestProject.Jorgenson.Surface.AtlasPlumbingPolyakov

/-!
# Porting the X_σ analytic stack to abstract holomorphic atlases

## Stage A: where the scheme `(C σ hSmooth L)` is actually used

The scalar-to-determinant chain on X_σ is
`ComplexFibreIntegratedZetaDeterminant` → `…HeatZetaContinuation` → `…HeatTwoTermExpansion`
→ `…HeatTraceAsymptotic` (`exists_complexFibreIntegratedHeatTraceAsymptotic`) → heat
semigroup (`…SpectralHeat`, `…FrozenCorrected*`, `…ReceivedLocal*`) → resolvent Hilbert basis
(`complexFibreIntegratedResolventHilbertBasis`) → weak resolvent (`…IntegratedWeakResolvent`)
→ energy / ∂̄ form (`…IntegratedLineEnergy`, `…IntegratedDbarOperator`,
`…IntegratedFiniteFormNorms`) → L² (`…LineL2Pairing`, `…FiniteL2Coordinates`, on
`P.frames × ℂ`). Its import closure has 592 project modules: 202 chart-level `Chart*`
files and ~170 `Heat*`/`HeatKernel*`/`FiniteChart*`/`Hilbert*` files (all scheme-free),
the algebraic layer (schemes, Čech, `ComplexFibreLineFrameCharts`, …), and 215
`ComplexFibre*` files. Of those, 188 global files (≈ 28k lines) sit above a base of 27; the
188 use the scheme **only** through the following 40 base declarations (computed by
cross-referencing every base declaration name against the global files):

* the point type `ComplexRationalPoint C σ` with its topology
  (`complexRationalPointTopology`), `complexRationalPoint_compactSpace`,
  `complexRationalPoint_t2Space`;
* the frame-chart index type `ComplexFibreLineFrameChartIndex C σ L`, the charts
  `complexFibreLineFrameChart` and `complexFibreLineFrameChart_transition_analyticOnNhd`;
* the line frame coefficients `complexFibreLineFrameCoefficient` and the facts
  `_eq_zero_off_overlap`, `_analyticOnNhd`, `_self`, `_comp_transport`
  (and, inside the base, `_ne_zero`, `_mul_reverse_transport`);
* chart-level-only structures defined from those: `ComplexFibreFiniteFramePartition`,
  `ComplexFibreSmoothAreaDensity` (= Codex's `AtlasMetric` data),
  `ComplexFibreSmoothLineCoefficientMetric`, the descent submodules
  (`complexFibreSmoothLine{Zero,One}Submodule`, `complexFibreOpenSmoothLine*`) and the frame
  derivative lemmas `complexFibreFrameTransition_*`.
The only places using more (`LocallyRankOne L`) are five "constructed" corollaries
(`complexFibreConstructed…`, `…_rellich`) that instantiate the chosen partition/metric;
they are not on the chain to the determinant. No global file uses scheme points,
`frameOpen`, `.center`, or algebraic sections.

## Stage B: the port

`AtlasPort/Core.lean` defines `LineAtlas M` (compact T2 `M`, charts with analytic transitions,
a holomorphic line cocycle) and re-defines exactly the base names above. Every global file
`Archimedean/ComplexFibreX.lean` on the chain is then ported mechanically to
`Surface/AtlasPort/X.lean` (namespace `ArithCoh.Archimedean.AtlasPort`; the four parameters
`C σ hSmooth L` replaced by `{𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
(𝔛 : LineAtlas 𝔐)`). 194 global files plus the one chart file that imports the global layer
(`ChartHeatFiniteTraceAssembly`) were ported; `AtlasPort/Base.lean` collects the ported base.
Proofs are unchanged except: one partition-metric cocycle proof in `SmoothLineMetric`
(rewritten from `_comp_transport`), the five `LocallyRankOne` corollaries (dropped), and the
scheme-free `HeatZetaBridge` namespace of `MinimalHeatZetaInterface` (not duplicated: the
original is imported, so the generic Mellin/zeta files apply verbatim). The ported top theorems
are `exists_complexFibreIntegratedHeatTraceAsymptotic`, `complexFibreIntegratedResolventHilbertBasis`,
`complexFibreIntegratedSpectralZeta`, `complexFibreIntegratedZetaDeterminant` (and all
intermediate statements) for an arbitrary `LineAtlas`. No `sorry`, no axioms beyond
`propext`, `Classical.choice`, `Quot.sound`.
`AtlasScalar.lean` provides the scalar inputs on any covering holomorphic chart family:
`scalarLineAtlas`, a finite smooth subordinate partition (`exists_scalarFramePartition`),
the unit metric and the area density of an `AtlasMetric`.

Conversely `AtlasComplexFibre.lean` (`complexFibreLineAtlas C σ hSmooth L hL`) shows the
original data `(C σ hSmooth L)` form a `LineAtlas`, so the ported stack also covers X_σ.

## Stage C

`AtlasPlumbing.lean` instantiates everything on `Plumbing.Fiber B τ`, on Codex's
τ-independent finite atlas `finitePlumbingAtlas B τ S hcharts` (index `S.ι ⊕ Unit`) with the
grafted metric `finitePlumbingMetric`: `plumbingSpectralZeta` (Dirichlet series for `Re s > 1`,
regular at `0`, simple pole at `1` with residue `area/π`), `plumbingZetaDeterminant > 0`,
`plumbingHilbertBasis_laplacian`, and `plumbing_heatTraceAsymptotic`
(`Θ(t) = area/(πt) − (∫ Δ log A)/(24π) + O(√t)`; the line term vanishes for the unit metric).

## Stage D: Polyakov and Lemma 6.2

The conformal-variation layer (`ForwardJorgensonSeeleyWeighted`, `…WeightedSpectralTrace`,
`…ConformalDuhamel`, `…ConformalHeatVariation`, `…PolyakovSurface`, `…PolyakovSurfaceV`,
section (A) of `…PolyakovSurfaceFinal`, `…Lemma62Surface`), all of `UniformHeat/**` on the
path to `UniformHeat/Polyakov.lean` (general section), the area-scaling chain
(`ComplexFibreAreaScaling*`) and the weak-to-smooth regularity chain
(`ComplexFibreIntegratedDbarSmoothRegularity` and deps) are ported to `AtlasPort/` with the same
script (namespaces `ArithCoh.Archimedean.UHG*`, `ConformalHeat`, … moved under `AtlasPort`).
The `L = O` scalar layer of X_σ (`ComplexFibreScalar*`, canonical unit metric, Faltings unit
frames) is *not* ported: it is replaced by `AtlasScalarPolyakov.lean`, which proves directly on
any connected scalar atlas with unit metric that the zero modes are the constants (smooth
regularity + gluing of the holomorphic chart pieces into an `MDifferentiable` function, constant
by `MDifferentiable.exists_eq_const_of_compactSpace`), hence `polyakov_scalar_atlas`.
`AtlasPlumbingPolyakov.lean` gives `plumbing_polyakov_scalar`, `plumbing_polyakov_curvature`
and `plumbing_lemma_6_2` on `Fiber B τ` (connectedness from Codex's `fiberConnected`).
-/
