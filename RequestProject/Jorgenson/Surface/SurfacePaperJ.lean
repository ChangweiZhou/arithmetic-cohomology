module

public import RequestProject.Jorgenson.Surface.PaperJNormalization
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinAnalyticData

/-!
# J on a surface, from ONE area density; plumbing fibres

Given a finite holomorphic atlas `S` on a compact Hausdorff `M`, a holomorphic spin structure
`Q : SpinAtlas S` (S² ≅ K) and one conformal metric `A : AtlasMetric S.chart`:

* O-data: the trivial line on the charts of `S` (`scalarLineAtlas`), the area density of `A`, the
  unit metric;
* S-data: the spin line of `Q` (`spinLineAtlas`), the **same** area density
  (`surface_same_area`, `rfl`) and the metric `1/√A = ρ^{1/2}` (`surface_spin_metric`, `rfl`),
  on the same charts with the same partition (`surface_same_charts`, `surface_same_frames`).

`surfacePaperJ S Q A Ω α β` is `paperJ` of these data (review M7 "same metric for both
determinants").

On Codex's plumbing fibres `Fiber B τ`: `plumbingSpinZetaDeterminant` is the AtlasPort
determinant of the spin data `(plumbingSpinLineAtlas, plumbingSpinAnalyticPartition,
plumbingSpinAnalyticArea, plumbingSpinAnalyticMetric)` — the same `(L, Q, G, H)` whose weak
resolvent is `plumbingSpinResolvent` (hence `plumbingSpinDbarLaplacian`); its paper normalization
`plumbingSpinPaperLogDet` is the log-determinant of `4 • Δ`, i.e. of `plumbingSpinFormLaplacian`'s
scaling. `plumbingPaperJ` is `surfacePaperJ` on `plumbingDifferentialAtlas` with the grafted metric
`plumbingSpinAtlasMetric`; its S-part is literally Codex's data (`plumbingPaperJ_eq`, `rfl`), and
its O-part uses the same charts and the same grafted area density.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContDiff Manifold
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Theta

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.PaperJ

section Surface

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  (S : FiniteHolAtlas M) (Q : SpinAtlas S) (A : AtlasMetric S.chart)

/-- The trivial line on the charts of `S`. -/
abbrev surfaceScalarAtlas : LineAtlas M := scalarLineAtlas S.chart S.cover S.holo

/-- The partition subordinate to the charts of `S` (the one `spinAnalyticPartition` also uses). -/
def surfaceScalarPartition : ComplexFibreFiniteFramePartition (surfaceScalarAtlas S) :=
  scalarFramePartition S.chart S.cover S.holo

/-- The area density of `A` on the trivial line. -/
def surfaceScalarArea : ComplexFibreSmoothAreaDensity (surfaceScalarAtlas S) :=
  atlasMetricAreaDensity A

/-- The unit metric on the trivial line. -/
def surfaceScalarMetric : ComplexFibreSmoothLineCoefficientMetric (surfaceScalarAtlas S) :=
  scalarUnitLineMetric S.chart S.cover S.holo

theorem surface_same_charts : (surfaceScalarAtlas S).chart = (spinLineAtlas Q).chart := rfl

theorem surface_same_frames :
    (surfaceScalarPartition S).frames = (spinAnalyticPartition Q).frames := rfl

/-- O and S use the same area density `A`. -/
theorem surface_same_area (i : S.ι) (z : ℂ) :
    (surfaceScalarArea S A).weight i z = (spinAnalyticArea Q A).weight i z := rfl

theorem surface_scalar_area (i : S.ι) (z : ℂ) : (surfaceScalarArea S A).weight i z = A.weight i z :=
  rfl

/-- The spin metric is `ρ^{1/2} = A^{-1/2}`. -/
theorem surface_spin_metric (i : S.ι) (z : ℂ) :
    (spinAnalyticMetric Q A).weight i z = 1 / Real.sqrt (A.weight i z) := rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : Matrix ι ι ℂ) (α β : ι → ℝ)

/-- Jorgenson's J of `(M, A, Q)` in the paper's normalization, with explicit period matrix and
characteristic. -/
def surfacePaperJ : ℝ :=
  paperJ (surfaceScalarAtlas S) (surfaceScalarPartition S) (surfaceScalarArea S A)
    (surfaceScalarMetric S) (spinLineAtlas Q) (spinAnalyticPartition Q) (spinAnalyticArea Q A)
    (spinAnalyticMetric Q A) Ω α β

/-- The determinant of the paper's spin operator `4 • ∂̄*∂̄` on `(M, A, Q)`. -/
def surfaceSpinPaperLogDet : ℝ :=
  paperLogDet (spinLineAtlas Q) (spinAnalyticPartition Q) (spinAnalyticArea Q A)
    (spinAnalyticMetric Q A)

/-- The paper's structure constant `c_{Δ,µ}` of `(M, A)`. -/
def surfaceStructureConst : ℝ :=
  paperStructureConst (surfaceScalarAtlas S) (surfaceScalarPartition S) (surfaceScalarArea S A)
    (surfaceScalarMetric S)

theorem surfacePaperJ_eq :
    surfacePaperJ S Q A Ω α β = 4 * (surfaceSpinPaperLogDet S Q A +
      surfaceStructureConst S A / 2 - Real.log (thetaCharNormSq Ω α β)) := rfl

end Surface

/-! ### Plumbing fibres -/

section Plumbing

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))

/-- The ζ-regularized determinant of AtlasPort's `∂̄*∂̄` on Codex's plumbing spin line, for the
grafted metric and the spin metric `ρ^{1/2}` (zero modes omitted). Its eigenvalues are those of
`plumbingSpinResolvent = complexFibreIntegratedWeakResolvent L Q G H` for the same data. -/
def plumbingSpinZetaDeterminant : ℝ :=
  complexFibreIntegratedZetaDeterminant (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
    (plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)

theorem plumbingSpinZetaDeterminant_pos :
    0 < plumbingSpinZetaDeterminant B τ S P e₁ e₂ he₁ he₂ hcharts A :=
  complexFibreIntegratedZetaDeterminant_pos _ _ _ _

/-- The paper's spin determinant on the plumbing fibre: `log det (4 • ∂̄*∂̄)`
(cf. `plumbingSpinFormLaplacian := (4 : ℂ) • Δ`). -/
def plumbingSpinPaperLogDet : ℝ :=
  paperLogDet (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
    (plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)

theorem plumbingSpinPaperLogDet_eq :
    plumbingSpinPaperLogDet B τ S P e₁ e₂ he₁ he₂ hcharts A =
      Real.log (plumbingSpinZetaDeterminant B τ S P e₁ e₂ he₁ he₂ hcharts A) +
        Real.log 4 * Lemma62Surface.zetaZero (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
          (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
          (plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) :=
  paperLogDet_eq _ _ _ _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : Matrix ι ι ℂ) (α β : ι → ℝ)

/-- **Jorgenson's J on a plumbing fibre**, paper normalization: O and S both on the charts
`differentialChart B τ S` with the same grafted area density `plumbingSpinAtlasMetric … A`, the
spin metric `ρ^{1/2}`, and Codex's spin line. -/
def plumbingPaperJ : ℝ :=
  surfacePaperJ (plumbingDifferentialAtlas B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂))
    (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    (plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A) Ω α β

/-- The S-part of `plumbingPaperJ` is literally Codex's plumbing spin data. -/
theorem plumbingPaperJ_eq :
    plumbingPaperJ B τ S P e₁ e₂ he₁ he₂ hcharts A Ω α β =
      4 * (plumbingSpinPaperLogDet B τ S P e₁ e₂ he₁ he₂ hcharts A +
        surfaceStructureConst
          (plumbingDifferentialAtlas B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂))
          (plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A) / 2 -
        Real.log (thetaCharNormSq Ω α β)) := rfl

/-- O and S on the plumbing fibre use the same grafted area density. -/
theorem plumbing_same_area (i : S.ι ⊕ Unit) (z : ℂ) :
    (surfaceScalarArea
      (plumbingDifferentialAtlas B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂))
      (plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A)).weight
        i z = (plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A).weight i z := rfl

/-- The plumbing spin metric is `ρ^{1/2}` of that density. -/
theorem plumbing_spin_metric (i : S.ι ⊕ Unit) (z : ℂ) :
    (plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A).weight i z =
      1 / Real.sqrt ((plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A).weight i z) := rfl

end Plumbing

end ArithCoh.Archimedean.AtlasPort.PaperJ
