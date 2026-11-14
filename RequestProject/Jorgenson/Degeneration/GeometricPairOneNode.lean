module

public import RequestProject.Jorgenson.ForwardJorgensonGenusLawCurves
public import RequestProject.Jorgenson.ForwardJorgensonCitedInputs
public import RequestProject.Jorgenson.Surface.AtlasIndependencePlumbing
public import RequestProject.Jorgenson.Degeneration.FayActualOneNodePeriods
public import RequestProject.Jorgenson.Degeneration.PlumbingCoreGeodesic

/-!
# The anti-vacuity skeleton for D6: `GeometricOneNodePair`

Joint decision 3 of `docs/Jorgenson/ROADMAP.md` (review B1; `ROADMAP_REVIEW.md` §5, Phase 0
item 2; M7). `GenusLawCurves.OneNodePair` is only an interface: `OneNodePair.const` inhabits it
with free data. A pair counts for D6 only if it comes from **geometric** data through a map whose
analytic content is `rfl`-equal to named concrete definitions. This file provides that producer.

## The surfaces

`GeometricSurface` bundles what `surfacePaperJ` needs: a compact Hausdorff carrier, a finite
holomorphic atlas, a holomorphic spin structure on it, one conformal metric, and a period matrix
with a characteristic. Its invariant is `GeometricSurface.J := surfacePaperJ …` (Jorgenson's J in
the paper's normalization, review M8). The universe of surfaces for `OneNodePair` is this type.

* `fibreSurface`: the plumbing fibre `Fiber B τ` with Codex's differential atlas, plumbing spin
  atlas and grafted metric. `fibreSurface_J : J = plumbingPaperJ …` is `rfl`.
* `baseSurface`: the base `X` with its atlas `S`, spin data `Q` and background metric `A` read on
  `S` (`CitedInputs.baseAtlasMetric`), the compact endpoint (X′, µ′) of `ForwardJorgensonCitedInputs`.
  `baseSurface_J : J = surfacePaperJ S Q (baseAtlasMetric S hcharts A) …` is `rfl`.

## The structure (geometric fields only)

`GeometricOneNodePair X₁ X₀ ι₁ ι₀` has, for each member i ∈ {1, 0}: marked charts `Bᵢ`, a finite
atlas `Sᵢ` with marked indices `e₁ᵢ, e₂ᵢ`, a background metric `Aᵢ`, a spin atlas `Qᵢ`, and base
and fibre theta characteristics. Shared: the common plumbing parameters `τ n` (same rate, Def 3.7),
`τ n → 0`, and `MatchedMarkedDisks` (isometric collars). **No field is a limit, a determinant, a
period matrix or any other analytic quantity.**

## The producer

`toOneNodePair` sends a geometric pair, plus the hypotheses below, to
`GenusLawCurves.OneNodePair genus GeometricSurface.J g₁ g₀`, where
* `F₁ n = fibre₁ n`, `F₀ n = fibre₀ n` are the actual plumbing fibres at `τ n`, with period matrix
  the actual B-cycle period matrix `N.bPeriodMatrix` of Codex's D1b (`Fay*`);
* `B₁`, `B₀` are the bases with period matrix `P.oldPeriodMatrix`;
* `limit` is `GenusLawCurves.limit_of_analytic` applied to concrete quantities, with
  - Thm 2.4 from `NormalizedSeedCollection.actual_theta_norm_limit`,
  - Lemma 3.6 from `graftedCoreLength_lemma_3_6` (both members, same collar length),
  - Thm 3.11 from `CitedInputs.Theorem311Compact` (C3) on these fibres and bases,
  - Thm 3.12 from `CitedInputs.Theorem312Compact` (C4) on these fibres and bases.

The `rfl` lemmas `toOneNodePair_F₁_J`, `toOneNodePair_B₁_J`, `toOneNodePair_F₁_J_expand`, … show
that every J-value in the produced pair is literally the concrete one.

## What remains a hypothesis of `toOneNodePair`

* **C3** `p.C3` = `CitedInputs.Theorem311Compact` on the pair (cited; `c3_of_citedInputC3`
  derives it from the universal `CitedInputC3` for connected bases).
* **C4** `p.C4` = `CitedInputs.Theorem312Compact` on the pair (target; `c4_of_targetC4` derives it
  from `TargetC4` given h⁰(X′ᵢ, S) = 0).
* **Normalization bridge** `p.ScalarZetaZeroShift`, `p.SpinZetaZeroShift`. C3 and C4 are stated
  for AtlasPort's `∂̄*∂̄`, J for the paper's `4 • ∂̄*∂̄`; log det(4Δ) = log det Δ + ζ(0) log 4
  (`paperLogDet_eq`). So the paper-normalized limits need the ζ(0) differences to converge to the
  base difference. (Reason: ζ_O(0), ζ_S(0) depend only on the genus, and both members drop the
  genus by one; this genus formula is not formalized.)
* **Thm 2.4's fixed-base data**: `N₁ N₀ : NormalizedSeedCollection`, `P₁ P₀ : FixedBPeriodData`,
  positivity of Im of the base period matrix `hpos`, and θ ≠ 0 at the base `htheta`.
* **Index matching of parameters** `hτ₁ : ∀ n, N₁.parameter (n + k₁) = τ n` (and for 0): the Fay
  construction fixes its own parameter tail. `exists_common_parameter` shows this is always
  satisfiable (both tails are shifts of the same sequence `1/(m+1)`).
* **Characteristics**: `CharacteristicMatching` (fibre characteristic = base characteristic
  extended by 0 in the node direction) and `ZeroBaseCharacteristic` (Codex's Thm 2.4 is the
  zero-characteristic theorem). The correspondence between the spin atlas `Qᵢ` and the theta
  characteristic is **not** formalized; the characteristic is marking data.
* **Genus**: `genus` is a parameter (to be `ArithCoh.Theta.genus` of the Faltings package), and
  `GenusData` says the fibres have genus gᵢ and the bases gᵢ − 1.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.PaperJ
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Theta

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.GeometricPair

/-! ### Surfaces carrying the data of J -/

/-- A compact surface with the data on which Jorgenson's J (`surfacePaperJ`) is defined: a finite
holomorphic atlas, a holomorphic spin structure, one conformal metric, and a period matrix with a
theta characteristic. -/
structure GeometricSurface : Type 1 where
  carrier : Type
  [top : TopologicalSpace carrier]
  [compact : CompactSpace carrier]
  [t2 : T2Space carrier]
  atlas : FiniteHolAtlas carrier
  spin : SpinAtlas atlas
  metric : AtlasMetric atlas.chart
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  period : Matrix ι ι ℂ
  charα : ι → ℝ
  charβ : ι → ℝ

attribute [instance] GeometricSurface.top GeometricSurface.compact GeometricSurface.t2
  GeometricSurface.fintype GeometricSurface.decEq

/-- Jorgenson's J of a `GeometricSurface`, in the paper's normalization. -/
def GeometricSurface.J (Y : GeometricSurface) : ℝ :=
  surfacePaperJ Y.atlas Y.spin Y.metric Y.period Y.charα Y.charβ

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (Q : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  {ι : Type} [Fintype ι] [DecidableEq ι] (Ω : Matrix ι ι ℂ) (α β : ι → ℝ)

/-- The plumbing fibre `Fiber B τ` with Codex's differential atlas, the plumbed spin atlas and the
grafted metric (the data of `plumbingPaperJ`). -/
def fibreSurface : GeometricSurface where
  carrier := Fiber B τ
  atlas := plumbingDifferentialAtlas B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)
  spin := plumbingSpinAtlas B τ S Q e₁ e₂ he₁ he₂ hcharts
  metric := plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A
  ι := ι
  period := Ω
  charα := α
  charβ := β

theorem fibreSurface_J :
    (fibreSurface B τ S Q e₁ e₂ he₁ he₂ hcharts A Ω α β).J =
      plumbingPaperJ B τ S Q e₁ e₂ he₁ he₂ hcharts A Ω α β := rfl

/-- The base `X` with atlas `S`, spin data `Q` and background metric `A` read on `S`: the compact
endpoint (X′, µ′) of `ForwardJorgensonCitedInputs`. -/
def baseSurface : GeometricSurface where
  carrier := X
  atlas := S
  spin := Q
  metric := CitedInputs.baseAtlasMetric S hcharts A
  ι := ι
  period := Ω
  charα := α
  charβ := β

theorem baseSurface_J :
    (baseSurface S Q hcharts A Ω α β).J =
      surfacePaperJ S Q (CitedInputs.baseAtlasMetric S hcharts A) Ω α β := rfl

end Fibre

/-! ### Normalization: paper versus AtlasPort -/

section Normalization

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- The paper's structure constant is AtlasPort's plus ζ(0) log 4. -/
theorem paperStructureConst_eq_structureConst :
    paperStructureConst 𝔛 P A H =
      Lemma62Surface.structureConst 𝔛 P A H + Real.log 4 * Lemma62Surface.zetaZero 𝔛 P A H := by
  unfold paperStructureConst Lemma62Surface.structureConst
  rw [paperLogDet_eq]
  ring

end Normalization

/-! ### Geometric one-node pairs -/

/-- **A same-rate pair of one-node plumbing families, given by geometric data only.** For each
member: marked charts, a finite atlas with marked indices, a background metric, a spin atlas, and
base/fibre theta characteristics (marking data). Shared: the common plumbing parameters `τ n → 0`
and isometric collars (`MatchedMarkedDisks`). There is no analytic field. -/
structure GeometricOneNodePair
    (X₁ : Type) [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
    [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
    (X₀ : Type) [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
    [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
    (ι₁ ι₀ : Type) where
  /-- marked coordinate disks of the genus-g₁ base -/
  B₁ : BaseCharts X₁
  /-- finite holomorphic atlas of the genus-g₁ base -/
  S₁ : FiniteHolAtlas X₁
  hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁
  e₁₁ : S₁.ι
  e₂₁ : S₁.ι
  he₁₁ : S₁.chart e₁₁ = B₁.first
  he₂₁ : S₁.chart e₂₁ = B₁.second
  /-- background area density of the genus-g₁ base -/
  A₁ : AtlasMetric (baseMetricChart (X := X₁))
  /-- spin structure of the genus-g₁ base -/
  Q₁ : SpinAtlas S₁
  /-- theta characteristic of the genus-g₁ base (marking data) -/
  baseα₁ : ι₁ → ℝ
  baseβ₁ : ι₁ → ℝ
  /-- theta characteristic of the genus-g₁ fibres (marking data) -/
  fibreα₁ : ι₁ ⊕ Unit → ℝ
  fibreβ₁ : ι₁ ⊕ Unit → ℝ
  B₀ : BaseCharts X₀
  S₀ : FiniteHolAtlas X₀
  hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀
  e₁₀ : S₀.ι
  e₂₀ : S₀.ι
  he₁₀ : S₀.chart e₁₀ = B₀.first
  he₂₀ : S₀.chart e₂₀ = B₀.second
  A₀ : AtlasMetric (baseMetricChart (X := X₀))
  Q₀ : SpinAtlas S₀
  baseα₀ : ι₀ → ℝ
  baseβ₀ : ι₀ → ℝ
  fibreα₀ : ι₀ ⊕ Unit → ℝ
  fibreβ₀ : ι₀ ⊕ Unit → ℝ
  /-- the common plumbing parameters (same rate, Def 3.7) -/
  τ : ℕ → Parameter
  τ_tendsto : Tendsto (fun n => (τ n).value) atTop (𝓝 0)
  /-- isometric collars: the background metrics agree on the marked unit disks -/
  matched : CitedInputs.MatchedMarkedDisks B₁ (he₁₁ ▸ hcharts₁ e₁₁) (he₂₁ ▸ hcharts₁ e₂₁) A₁
    B₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) A₀

namespace GeometricOneNodePair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀)

theorem hfirst₁ : p.B₁.first ∈ complexGroupoid.maximalAtlas X₁ := p.he₁₁ ▸ p.hcharts₁ p.e₁₁
theorem hsecond₁ : p.B₁.second ∈ complexGroupoid.maximalAtlas X₁ := p.he₂₁ ▸ p.hcharts₁ p.e₂₁
theorem hfirst₀ : p.B₀.first ∈ complexGroupoid.maximalAtlas X₀ := p.he₁₀ ▸ p.hcharts₀ p.e₁₀
theorem hsecond₀ : p.B₀.second ∈ complexGroupoid.maximalAtlas X₀ := p.he₂₀ ▸ p.hcharts₀ p.e₂₀

/-! #### Named hypotheses (all `Prop`s about the concrete objects of `p`) -/

/-- **C3** on this pair: `CitedInputs.Theorem311Compact` for its fibres and bases. -/
def C3 : Prop :=
  CitedInputs.Theorem311Compact p.B₁ p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁
    p.B₀ p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀ p.τ

/-- **C4** on this pair: `CitedInputs.Theorem312Compact` for its fibres, bases and spin data. -/
def C4 : Prop :=
  CitedInputs.Theorem312Compact p.B₁ p.S₁ p.hcharts₁ p.A₁ p.B₀ p.S₀ p.hcharts₀ p.A₀ p.τ
    p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀

/-- **Scalar normalization bridge.** The ζ_O(0)-difference of the fibres (AtlasPort data of C3)
converges to that of the bases. -/
def ScalarZetaZeroShift : Prop :=
  Tendsto (fun n =>
      Lemma62Surface.zetaZero
          (plumbingLineAtlas p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
          (plumbingPartition p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
          (plumbingArea p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
          (plumbingUnitMetric p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁) -
        Lemma62Surface.zetaZero
          (plumbingLineAtlas p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
          (plumbingPartition p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
          (plumbingArea p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
          (plumbingUnitMetric p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)) atTop
    (𝓝 (Lemma62Surface.zetaZero (CitedInputs.baseLineAtlas p.S₁ p.hcharts₁ p.A₁)
          (CitedInputs.basePartition p.S₁ p.hcharts₁ p.A₁)
          (CitedInputs.baseArea p.S₁ p.hcharts₁ p.A₁)
          (CitedInputs.baseUnitMetric p.S₁ p.hcharts₁ p.A₁) -
        Lemma62Surface.zetaZero (CitedInputs.baseLineAtlas p.S₀ p.hcharts₀ p.A₀)
          (CitedInputs.basePartition p.S₀ p.hcharts₀ p.A₀)
          (CitedInputs.baseArea p.S₀ p.hcharts₀ p.A₀)
          (CitedInputs.baseUnitMetric p.S₀ p.hcharts₀ p.A₀)))

/-- **Spin normalization bridge.** The ζ_S(0)-difference of the fibres (AtlasPort data of C4)
converges to that of the bases. -/
def SpinZetaZeroShift : Prop :=
  Tendsto (fun n =>
      Lemma62Surface.zetaZero
          (plumbingSpinLineAtlas p.B₁ (p.τ n) p.S₁ p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.hcharts₁)
          (plumbingSpinAnalyticPartition p.B₁ (p.τ n) p.S₁ p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁
            p.hcharts₁)
          (plumbingSpinAnalyticArea p.B₁ (p.τ n) p.S₁ p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.hcharts₁
            p.A₁)
          (plumbingSpinAnalyticMetric p.B₁ (p.τ n) p.S₁ p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.hcharts₁
            p.A₁) -
        Lemma62Surface.zetaZero
          (plumbingSpinLineAtlas p.B₀ (p.τ n) p.S₀ p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ p.hcharts₀)
          (plumbingSpinAnalyticPartition p.B₀ (p.τ n) p.S₀ p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀
            p.hcharts₀)
          (plumbingSpinAnalyticArea p.B₀ (p.τ n) p.S₀ p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ p.hcharts₀
            p.A₀)
          (plumbingSpinAnalyticMetric p.B₀ (p.τ n) p.S₀ p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ p.hcharts₀
            p.A₀)) atTop
    (𝓝 (Lemma62Surface.zetaZero (spinLineAtlas p.Q₁) (spinAnalyticPartition p.Q₁)
          (spinAnalyticArea p.Q₁ (CitedInputs.baseAtlasMetric p.S₁ p.hcharts₁ p.A₁))
          (spinAnalyticMetric p.Q₁ (CitedInputs.baseAtlasMetric p.S₁ p.hcharts₁ p.A₁)) -
        Lemma62Surface.zetaZero (spinLineAtlas p.Q₀) (spinAnalyticPartition p.Q₀)
          (spinAnalyticArea p.Q₀ (CitedInputs.baseAtlasMetric p.S₀ p.hcharts₀ p.A₀))
          (spinAnalyticMetric p.Q₀ (CitedInputs.baseAtlasMetric p.S₀ p.hcharts₀ p.A₀))))

/-- **Characteristic matching.** The fibre characteristic is the base characteristic extended by
0 in the direction of the vanishing cycle. -/
def CharacteristicMatching : Prop :=
  p.fibreα₁ = Sum.elim p.baseα₁ 0 ∧ p.fibreβ₁ = Sum.elim p.baseβ₁ 0 ∧
    p.fibreα₀ = Sum.elim p.baseα₀ 0 ∧ p.fibreβ₀ = Sum.elim p.baseβ₀ 0

/-- **Zero base characteristic**: the case covered by Codex's Thm 2.4
(`actual_theta_norm_limit` is stated for θ = θ[0,0]). -/
def ZeroBaseCharacteristic : Prop :=
  p.baseα₁ = 0 ∧ p.baseβ₁ = 0 ∧ p.baseα₀ = 0 ∧ p.baseβ₀ = 0

/-! #### The concrete surfaces of the pair -/

open ArithCoh.Jorgenson.Degeneration.Fay

section Surfaces

variable {r₁ : ℝ} {hr₁ : 1 / 4 < r₁} {hr1₁ : r₁ < 1}
  {r₀ : ℝ} {hr₀ : 1 / 4 < r₀} {hr1₀ : r₀ < 1}
  (N₁ : NormalizedSeedCollection (ι := ι₁) p.B₁ p.S₁ p.e₁₁ p.e₂₁)
  (P₁ : FixedBPeriodData N₁ r₁ hr₁ hr1₁) (k₁ : ℕ)
  (N₀ : NormalizedSeedCollection (ι := ι₀) p.B₀ p.S₀ p.e₁₀ p.e₂₀)
  (P₀ : FixedBPeriodData N₀ r₀ hr₀ hr1₀) (k₀ : ℕ)

/-- The actual B-cycle period matrix (D1b) of the genus-g₁ fibre at `τ n`, read at Fay's index
`n + k₁` (`hτ₁` identifies the parameters). -/
def period₁ (n : ℕ) : Matrix (ι₁ ⊕ Unit) (ι₁ ⊕ Unit) ℂ :=
  N₁.bPeriodMatrix P₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ (n + k₁)

def period₀ (n : ℕ) : Matrix (ι₀ ⊕ Unit) (ι₀ ⊕ Unit) ℂ :=
  N₀.bPeriodMatrix P₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ (n + k₀)

/-- The genus-g₁ plumbing fibre at `τ n`. -/
def fibre₁ (n : ℕ) : GeometricSurface :=
  fibreSurface p.B₁ (p.τ n) p.S₁ p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.hcharts₁ p.A₁
    (p.period₁ N₁ P₁ k₁ n) p.fibreα₁ p.fibreβ₁

/-- The genus-g₀ plumbing fibre at `τ n`. -/
def fibre₀ (n : ℕ) : GeometricSurface :=
  fibreSurface p.B₀ (p.τ n) p.S₀ p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ p.hcharts₀ p.A₀
    (p.period₀ N₀ P₀ k₀ n) p.fibreα₀ p.fibreβ₀

/-- The genus-(g₁ − 1) base, with its fixed period matrix. -/
def base₁ : GeometricSurface :=
  baseSurface p.S₁ p.Q₁ p.hcharts₁ p.A₁ P₁.oldPeriodMatrix p.baseα₁ p.baseβ₁

/-- The genus-(g₀ − 1) base, with its fixed period matrix. -/
def base₀ : GeometricSurface :=
  baseSurface p.S₀ p.Q₀ p.hcharts₀ p.A₀ P₀.oldPeriodMatrix p.baseα₀ p.baseβ₀

/-- **Genus data** for a genus function on `GeometricSurface`. -/
def GenusData (genus : GeometricSurface → ℕ) (g₁ g₀ : ℕ) : Prop :=
  (∀ᶠ n in atTop, genus (p.fibre₁ N₁ P₁ k₁ n) = g₁) ∧
    (∀ᶠ n in atTop, genus (p.fibre₀ N₀ P₀ k₀ n) = g₀) ∧
    genus (p.base₁ N₁ P₁) + 1 = g₁ ∧ genus (p.base₀ N₀ P₀) + 1 = g₀

/-! #### The concrete analytic inputs -/

/-- **Thm 2.4 on the genus-g₁ fibres**, from `actual_theta_norm_limit` on these fibres. -/
theorem thm24₁ (hτ₁ : ∀ n, N₁.parameter (n + k₁) = p.τ n)
    (hchar : p.CharacteristicMatching) (hzero : p.ZeroBaseCharacteristic)
    (hpos₁ : ∀ x : ι₁ → ℝ, x ≠ 0 → 0 < quad (imMat P₁.oldPeriodMatrix) x)
    (htheta₁ : 0 < thetaNormSq P₁.oldPeriodMatrix) :
    Tendsto (fun n => -Real.log (thetaCharNormSq (p.period₁ N₁ P₁ k₁ n) p.fibreα₁ p.fibreβ₁) -
      (Real.log (2 * Real.pi / -Real.log (‖(p.τ n).value‖ ^ 2)) / 2 + Real.log 2 / 2 +
        -Real.log (thetaCharNormSq P₁.oldPeriodMatrix p.baseα₁ p.baseβ₁))) atTop (𝓝 0) := by
  have hfα : p.fibreα₁ = 0 := by
    rw [hchar.1, hzero.1]; funext x; cases x <;> rfl
  have hfβ : p.fibreβ₁ = 0 := by
    rw [hchar.2.1, hzero.2.1]; funext x; cases x <;> rfl
  have h := (N₁.actual_theta_norm_limit P₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ hpos₁ htheta₁).comp
    (tendsto_add_atTop_nat k₁)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [hτ₁ n, hfα, hfβ, hzero.1, hzero.2.1, thetaCharNormSq_zero, thetaCharNormSq_zero]
  unfold period₁
  ring

/-- **Thm 2.4 on the genus-g₀ fibres**. -/
theorem thm24₀ (hτ₀ : ∀ n, N₀.parameter (n + k₀) = p.τ n)
    (hchar : p.CharacteristicMatching) (hzero : p.ZeroBaseCharacteristic)
    (hpos₀ : ∀ x : ι₀ → ℝ, x ≠ 0 → 0 < quad (imMat P₀.oldPeriodMatrix) x)
    (htheta₀ : 0 < thetaNormSq P₀.oldPeriodMatrix) :
    Tendsto (fun n => -Real.log (thetaCharNormSq (p.period₀ N₀ P₀ k₀ n) p.fibreα₀ p.fibreβ₀) -
      (Real.log (2 * Real.pi / -Real.log (‖(p.τ n).value‖ ^ 2)) / 2 + Real.log 2 / 2 +
        -Real.log (thetaCharNormSq P₀.oldPeriodMatrix p.baseα₀ p.baseβ₀))) atTop (𝓝 0) := by
  have hfα : p.fibreα₀ = 0 := by
    rw [hchar.2.2.1, hzero.2.2.1]; funext x; cases x <;> rfl
  have hfβ : p.fibreβ₀ = 0 := by
    rw [hchar.2.2.2, hzero.2.2.2]; funext x; cases x <;> rfl
  have h := (N₀.actual_theta_norm_limit P₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ hpos₀ htheta₀).comp
    (tendsto_add_atTop_nat k₀)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [hτ₀ n, hfα, hfβ, hzero.2.2.1, hzero.2.2.2, thetaCharNormSq_zero, thetaCharNormSq_zero]
  unfold period₀
  ring

end Surfaces

/-- **Lemma 3.6, genus-g₁ member**, from `graftedCoreLength_lemma_3_6` on these fibres. -/
theorem lemma36₁ :
    Tendsto (fun n => (2 * Real.pi / -Real.log (‖(p.τ n).value‖ ^ 2)) /
      graftedCoreLength p.B₁ (p.τ n) p.hfirst₁ p.hsecond₁ p.A₁) atTop
      (𝓝 (1 / (2 * Real.pi))) :=
  graftedCoreLength_lemma_3_6 p.B₁ p.hfirst₁ p.hsecond₁ p.A₁ atTop p.τ

/-- Same rate: the two members' core geodesics have the same length at every `τ n`. -/
theorem coreLength_eq (n : ℕ) :
    graftedCoreLength p.B₀ (p.τ n) p.hfirst₀ p.hsecond₀ p.A₀ =
      graftedCoreLength p.B₁ (p.τ n) p.hfirst₁ p.hsecond₁ p.A₁ := by
  rw [graftedCoreLength_exact, graftedCoreLength_exact]

/-- **Lemma 3.6, genus-g₀ member**, from `graftedCoreLength_lemma_3_6` on its own fibres, read
against the common length ℓ (the genus-g₁ core length; `coreLength_eq`). -/
theorem lemma36₀ :
    Tendsto (fun n => (2 * Real.pi / -Real.log (‖(p.τ n).value‖ ^ 2)) /
      graftedCoreLength p.B₁ (p.τ n) p.hfirst₁ p.hsecond₁ p.A₁) atTop
      (𝓝 (1 / (2 * Real.pi))) :=
  (graftedCoreLength_lemma_3_6 p.B₀ p.hfirst₀ p.hsecond₀ p.A₀ atTop p.τ).congr fun n => by
    rw [p.coreLength_eq n]

/-- **Thm 3.11 in the paper's normalization** on this pair: from C3 and the scalar ζ(0) bridge. -/
theorem thm311 (hC3 : p.C3) (hζO : p.ScalarZetaZeroShift) :
    Tendsto (fun n =>
        surfaceStructureConst
            (plumbingDifferentialAtlas p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁)
            (plumbingSpinAtlasMetric p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁) -
          surfaceStructureConst
            (plumbingDifferentialAtlas p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀)
            (plumbingSpinAtlasMetric p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀))
      atTop
      (𝓝 (surfaceStructureConst p.S₁ (CitedInputs.baseAtlasMetric p.S₁ p.hcharts₁ p.A₁) -
        surfaceStructureConst p.S₀ (CitedInputs.baseAtlasMetric p.S₀ p.hcharts₀ p.A₀))) := by
  have h := (show CitedInputs.Theorem311Compact _ _ _ _ _ _ _ _ _ _ _ _ _ from hC3).add
    (hζO.const_mul (Real.log 4))
  have hb₁ : surfaceStructureConst p.S₁ (CitedInputs.baseAtlasMetric p.S₁ p.hcharts₁ p.A₁) =
      CitedInputs.baseStructureConst p.S₁ p.hcharts₁ p.A₁ +
        Real.log 4 * Lemma62Surface.zetaZero (CitedInputs.baseLineAtlas p.S₁ p.hcharts₁ p.A₁)
          (CitedInputs.basePartition p.S₁ p.hcharts₁ p.A₁)
          (CitedInputs.baseArea p.S₁ p.hcharts₁ p.A₁)
          (CitedInputs.baseUnitMetric p.S₁ p.hcharts₁ p.A₁) :=
    paperStructureConst_eq_structureConst _ _ _ _
  have hb₀ : surfaceStructureConst p.S₀ (CitedInputs.baseAtlasMetric p.S₀ p.hcharts₀ p.A₀) =
      CitedInputs.baseStructureConst p.S₀ p.hcharts₀ p.A₀ +
        Real.log 4 * Lemma62Surface.zetaZero (CitedInputs.baseLineAtlas p.S₀ p.hcharts₀ p.A₀)
          (CitedInputs.basePartition p.S₀ p.hcharts₀ p.A₀)
          (CitedInputs.baseArea p.S₀ p.hcharts₀ p.A₀)
          (CitedInputs.baseUnitMetric p.S₀ p.hcharts₀ p.A₀) :=
    paperStructureConst_eq_structureConst _ _ _ _
  rw [hb₁, hb₀]
  convert h using 1
  · funext n
    rw [AtlasIndependence.plumbing_surfaceStructureConst_eq,
      AtlasIndependence.plumbing_surfaceStructureConst_eq,
      paperStructureConst_eq_structureConst, paperStructureConst_eq_structureConst]
    unfold CitedInputs.plumbingStructureConst
    ring
  · congr 1
    ring

/-- **Thm 3.12 for S in the paper's normalization** on this pair: from C4 and the spin ζ(0)
bridge. -/
theorem thm312 (hC4 : p.C4) (hζS : p.SpinZetaZeroShift) :
    Tendsto (fun n =>
        plumbingSpinPaperLogDet p.B₁ (p.τ n) p.S₁ p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.hcharts₁ p.A₁ -
          plumbingSpinPaperLogDet p.B₀ (p.τ n) p.S₀ p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ p.hcharts₀
            p.A₀) atTop
      (𝓝 (surfaceSpinPaperLogDet p.S₁ p.Q₁ (CitedInputs.baseAtlasMetric p.S₁ p.hcharts₁ p.A₁) -
        surfaceSpinPaperLogDet p.S₀ p.Q₀ (CitedInputs.baseAtlasMetric p.S₀ p.hcharts₀ p.A₀))) := by
  have hC4' := hC4
  unfold C4 CitedInputs.Theorem312Compact at hC4'
  have h := hC4'.add (hζS.const_mul (Real.log 4))
  convert h using 1
  · funext n
    unfold plumbingSpinPaperLogDet CitedInputs.plumbingSpinLogDet
    rw [paperLogDet_eq, paperLogDet_eq]
    unfold Lemma62Surface.logDet
    ring
  · unfold surfaceSpinPaperLogDet CitedInputs.baseSpinLogDet
    rw [paperLogDet_eq, paperLogDet_eq]
    unfold Lemma62Surface.logDet
    congr 1
    ring

/-! #### Theorem 3.11 / 3.12 from the universal statements -/

/-- C3 on the pair from the universal cited input `CitedInputC3` (connected bases). -/
theorem c3_of_citedInputC3 [ConnectedSpace X₁] [ConnectedSpace X₀]
    (h : CitedInputs.CitedInputC3) : p.C3 :=
  h X₁ X₀ p.B₁ p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁ p.B₀ p.S₀ p.hcharts₀ p.hfirst₀
    p.hsecond₀ p.A₀ p.τ p.matched p.τ_tendsto

/-- C4 on the pair from the target `TargetC4` (connected bases, h⁰(X′ᵢ, S) = 0). -/
theorem c4_of_targetC4 [ConnectedSpace X₁] [ConnectedSpace X₀]
    (h : CitedInputs.TargetC4)
    (h₁ : CitedInputs.BaseSpinNoHarmonic p.S₁ p.hcharts₁ p.A₁ p.Q₁)
    (h₀ : CitedInputs.BaseSpinNoHarmonic p.S₀ p.hcharts₀ p.A₀ p.Q₀) : p.C4 :=
  h X₁ X₀ p.B₁ p.S₁ p.hcharts₁ p.A₁ p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.B₀ p.S₀ p.hcharts₀ p.A₀
    p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ p.τ p.matched p.τ_tendsto h₁ h₀

/-! #### The producer -/

section Producer

variable {r₁ : ℝ} {hr₁ : 1 / 4 < r₁} {hr1₁ : r₁ < 1}
  {r₀ : ℝ} {hr₀ : 1 / 4 < r₀} {hr1₀ : r₀ < 1}
  (N₁ : NormalizedSeedCollection (ι := ι₁) p.B₁ p.S₁ p.e₁₁ p.e₂₁)
  (P₁ : FixedBPeriodData N₁ r₁ hr₁ hr1₁) (k₁ : ℕ)
  (N₀ : NormalizedSeedCollection (ι := ι₀) p.B₀ p.S₀ p.e₁₀ p.e₂₀)
  (P₀ : FixedBPeriodData N₀ r₀ hr₀ hr1₀) (k₀ : ℕ)

/-- **The limit relation of the pair, from `GenusLawCurves.limit_of_analytic`.** Every input is a
concrete quantity of the fibres/bases of `p`; the analytic hypotheses are named. -/
theorem limit (hτ₁ : ∀ n, N₁.parameter (n + k₁) = p.τ n)
    (hτ₀ : ∀ n, N₀.parameter (n + k₀) = p.τ n)
    (hpos₁ : ∀ x : ι₁ → ℝ, x ≠ 0 → 0 < quad (imMat P₁.oldPeriodMatrix) x)
    (htheta₁ : 0 < thetaNormSq P₁.oldPeriodMatrix)
    (hpos₀ : ∀ x : ι₀ → ℝ, x ≠ 0 → 0 < quad (imMat P₀.oldPeriodMatrix) x)
    (htheta₀ : 0 < thetaNormSq P₀.oldPeriodMatrix)
    (hchar : p.CharacteristicMatching) (hzero : p.ZeroBaseCharacteristic)
    (hC3 : p.C3) (hC4 : p.C4) (hζO : p.ScalarZetaZeroShift) (hζS : p.SpinZetaZeroShift) :
    Tendsto (fun n => (p.fibre₁ N₁ P₁ k₁ n).J - (p.fibre₀ N₀ P₀ k₀ n).J) atTop
      (𝓝 ((p.base₁ N₁ P₁).J - (p.base₀ N₀ P₀).J)) :=
  GenusLawCurves.limit_of_analytic
    (fun n => (p.fibre₁ N₁ P₁ k₁ n).J) (fun n => (p.fibre₀ N₀ P₀ k₀ n).J)
    (p.base₁ N₁ P₁).J (p.base₀ N₀ P₀).J
    (fun n => graftedCoreLength p.B₁ (p.τ n) p.hfirst₁ p.hsecond₁ p.A₁)
    (fun n => plumbingSpinPaperLogDet p.B₁ (p.τ n) p.S₁ p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁
      p.hcharts₁ p.A₁)
    (fun n => plumbingSpinPaperLogDet p.B₀ (p.τ n) p.S₀ p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀
      p.hcharts₀ p.A₀)
    (fun n => surfaceStructureConst
      (plumbingDifferentialAtlas p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁)
      (plumbingSpinAtlasMetric p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁))
    (fun n => surfaceStructureConst
      (plumbingDifferentialAtlas p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀)
      (plumbingSpinAtlasMetric p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀))
    (fun n => -Real.log (thetaCharNormSq (p.period₁ N₁ P₁ k₁ n) p.fibreα₁ p.fibreβ₁))
    (fun n => -Real.log (thetaCharNormSq (p.period₀ N₀ P₀ k₀ n) p.fibreα₀ p.fibreβ₀))
    (fun n => 2 * Real.pi / -Real.log (‖(p.τ n).value‖ ^ 2))
    (fun n => 2 * Real.pi / -Real.log (‖(p.τ n).value‖ ^ 2))
    (surfaceSpinPaperLogDet p.S₁ p.Q₁ (CitedInputs.baseAtlasMetric p.S₁ p.hcharts₁ p.A₁))
    (surfaceSpinPaperLogDet p.S₀ p.Q₀ (CitedInputs.baseAtlasMetric p.S₀ p.hcharts₀ p.A₀))
    (surfaceStructureConst p.S₁ (CitedInputs.baseAtlasMetric p.S₁ p.hcharts₁ p.A₁))
    (surfaceStructureConst p.S₀ (CitedInputs.baseAtlasMetric p.S₀ p.hcharts₀ p.A₀))
    (-Real.log (thetaCharNormSq P₁.oldPeriodMatrix p.baseα₁ p.baseβ₁))
    (-Real.log (thetaCharNormSq P₀.oldPeriodMatrix p.baseα₀ p.baseβ₀))
    (Eventually.of_forall fun _ => congrArg (fun x => 4 * x) (sub_eq_add_neg _ _))
    (Eventually.of_forall fun _ => congrArg (fun x => 4 * x) (sub_eq_add_neg _ _))
    (congrArg (fun x => 4 * x) (sub_eq_add_neg _ _))
    (congrArg (fun x => 4 * x) (sub_eq_add_neg _ _))
    (p.thm312 hC4 hζS) (p.thm311 hC3 hζO)
    (p.thm24₁ N₁ P₁ k₁ hτ₁ hchar hzero hpos₁ htheta₁)
    (p.thm24₀ N₀ P₀ k₀ hτ₀ hchar hzero hpos₀ htheta₀)
    (Eventually.of_forall fun _ => graftedCoreLength_pos _ _ _ _ _)
    p.lemma36₁ p.lemma36₀

/-- **`toOneNodePair`.** The geometric pair, with its named hypotheses, as a
`GenusLawCurves.OneNodePair` for `J = GeometricSurface.J` (= `plumbingPaperJ` on the fibres,
`surfacePaperJ` on the bases). -/
def toOneNodePair (genus : GeometricSurface → ℕ) (g₁ g₀ : ℕ)
    (hgenus : p.GenusData N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀)
    (hτ₁ : ∀ n, N₁.parameter (n + k₁) = p.τ n)
    (hτ₀ : ∀ n, N₀.parameter (n + k₀) = p.τ n)
    (hpos₁ : ∀ x : ι₁ → ℝ, x ≠ 0 → 0 < quad (imMat P₁.oldPeriodMatrix) x)
    (htheta₁ : 0 < thetaNormSq P₁.oldPeriodMatrix)
    (hpos₀ : ∀ x : ι₀ → ℝ, x ≠ 0 → 0 < quad (imMat P₀.oldPeriodMatrix) x)
    (htheta₀ : 0 < thetaNormSq P₀.oldPeriodMatrix)
    (hchar : p.CharacteristicMatching) (hzero : p.ZeroBaseCharacteristic)
    (hC3 : p.C3) (hC4 : p.C4) (hζO : p.ScalarZetaZeroShift) (hζS : p.SpinZetaZeroShift) :
    GenusLawCurves.OneNodePair genus GeometricSurface.J g₁ g₀ where
  α := ℕ
  L := atTop
  neBot := inferInstance
  F₁ := p.fibre₁ N₁ P₁ k₁
  F₀ := p.fibre₀ N₀ P₀ k₀
  B₁ := p.base₁ N₁ P₁
  B₀ := p.base₀ N₀ P₀
  genus_F₁ := hgenus.1
  genus_F₀ := hgenus.2.1
  genus_B₁ := hgenus.2.2.1
  genus_B₀ := hgenus.2.2.2
  limit := p.limit N₁ P₁ k₁ N₀ P₀ k₀ hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀ hchar hzero hC3 hC4
    hζO hζS

/-! #### Audit: every analytic quantity of the produced pair is the concrete one (`rfl`) -/

variable (genus : GeometricSurface → ℕ) (g₁ g₀ : ℕ)
  (hgenus : p.GenusData N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀)
  (hτ₁ : ∀ n, N₁.parameter (n + k₁) = p.τ n)
  (hτ₀ : ∀ n, N₀.parameter (n + k₀) = p.τ n)
  (hpos₁ : ∀ x : ι₁ → ℝ, x ≠ 0 → 0 < quad (imMat P₁.oldPeriodMatrix) x)
  (htheta₁ : 0 < thetaNormSq P₁.oldPeriodMatrix)
  (hpos₀ : ∀ x : ι₀ → ℝ, x ≠ 0 → 0 < quad (imMat P₀.oldPeriodMatrix) x)
  (htheta₀ : 0 < thetaNormSq P₀.oldPeriodMatrix)
  (hchar : p.CharacteristicMatching) (hzero : p.ZeroBaseCharacteristic)
  (hC3 : p.C3) (hC4 : p.C4) (hζO : p.ScalarZetaZeroShift) (hζS : p.SpinZetaZeroShift)

theorem toOneNodePair_L :
    (p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
      hchar hzero hC3 hC4 hζO hζS).L = (atTop : Filter ℕ) := rfl

/-- `F₁ n` is the plumbing fibre `Fiber B₁ (τ n)` with Codex's atlas, spin atlas, grafted metric
and actual B-cycle period matrix. -/
theorem toOneNodePair_F₁ (n : ℕ) :
    (p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
      hchar hzero hC3 hC4 hζO hζS).F₁ n =
      fibreSurface p.B₁ (p.τ n) p.S₁ p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.hcharts₁ p.A₁
        (N₁.bPeriodMatrix P₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ (n + k₁)) p.fibreα₁ p.fibreβ₁ := rfl

theorem toOneNodePair_F₀ (n : ℕ) :
    (p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
      hchar hzero hC3 hC4 hζO hζS).F₀ n =
      fibreSurface p.B₀ (p.τ n) p.S₀ p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ p.hcharts₀ p.A₀
        (N₀.bPeriodMatrix P₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ (n + k₀)) p.fibreα₀ p.fibreβ₀ := rfl

/-- The carrier of `F₁ n` is literally the plumbing fibre. -/
theorem toOneNodePair_F₁_carrier (n : ℕ) :
    ((p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
      hchar hzero hC3 hC4 hζO hζS).F₁ n).carrier = Fiber p.B₁ (p.τ n) := rfl

theorem toOneNodePair_F₀_carrier (n : ℕ) :
    ((p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
      hchar hzero hC3 hC4 hζO hζS).F₀ n).carrier = Fiber p.B₀ (p.τ n) := rfl

theorem toOneNodePair_B₁_carrier :
    (p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
      hchar hzero hC3 hC4 hζO hζS).B₁.carrier = X₁ := rfl

theorem toOneNodePair_B₀_carrier :
    (p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
      hchar hzero hC3 hC4 hζO hζS).B₀.carrier = X₀ := rfl

/-- **J on `F₁ n` is `plumbingPaperJ`** of the fibre (Codex's plumbing data). -/
theorem toOneNodePair_F₁_J (n : ℕ) :
    ((p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
      hchar hzero hC3 hC4 hζO hζS).F₁ n).J =
      plumbingPaperJ p.B₁ (p.τ n) p.S₁ p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.hcharts₁ p.A₁
        (N₁.bPeriodMatrix P₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ (n + k₁)) p.fibreα₁ p.fibreβ₁ := rfl

theorem toOneNodePair_F₀_J (n : ℕ) :
    ((p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
      hchar hzero hC3 hC4 hζO hζS).F₀ n).J =
      plumbingPaperJ p.B₀ (p.τ n) p.S₀ p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ p.hcharts₀ p.A₀
        (N₀.bPeriodMatrix P₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ (n + k₀)) p.fibreα₀ p.fibreβ₀ := rfl

/-- **J on `F₁ n`, expanded**: the paper spin log-determinant of Codex's plumbing spin line, the
structure constant of the grafted metric, and the theta norm of the actual B-period matrix. -/
theorem toOneNodePair_F₁_J_expand (n : ℕ) :
    ((p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
      hchar hzero hC3 hC4 hζO hζS).F₁ n).J =
      4 * (plumbingSpinPaperLogDet p.B₁ (p.τ n) p.S₁ p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.hcharts₁
          p.A₁ +
        surfaceStructureConst
            (plumbingDifferentialAtlas p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁)
            (plumbingSpinAtlasMetric p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁) / 2 -
        Real.log (thetaCharNormSq
          (N₁.bPeriodMatrix P₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ (n + k₁)) p.fibreα₁ p.fibreβ₁)) :=
  rfl

theorem toOneNodePair_F₀_J_expand (n : ℕ) :
    ((p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
      hchar hzero hC3 hC4 hζO hζS).F₀ n).J =
      4 * (plumbingSpinPaperLogDet p.B₀ (p.τ n) p.S₀ p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ p.hcharts₀
          p.A₀ +
        surfaceStructureConst
            (plumbingDifferentialAtlas p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀)
            (plumbingSpinAtlasMetric p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀) / 2 -
        Real.log (thetaCharNormSq
          (N₀.bPeriodMatrix P₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ (n + k₀)) p.fibreα₀ p.fibreβ₀)) :=
  rfl

/-- **J on `B₁`** is `surfacePaperJ` of the base with its background metric and fixed period
matrix. -/
theorem toOneNodePair_B₁_J :
    (p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
      hchar hzero hC3 hC4 hζO hζS).B₁.J =
      surfacePaperJ p.S₁ p.Q₁ (CitedInputs.baseAtlasMetric p.S₁ p.hcharts₁ p.A₁)
        P₁.oldPeriodMatrix p.baseα₁ p.baseβ₁ := rfl

theorem toOneNodePair_B₀_J :
    (p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
      hchar hzero hC3 hC4 hζO hζS).B₀.J =
      surfacePaperJ p.S₀ p.Q₀ (CitedInputs.baseAtlasMetric p.S₀ p.hcharts₀ p.A₀)
        P₀.oldPeriodMatrix p.baseα₀ p.baseβ₀ := rfl

/-- **J on `B₁`, expanded.** -/
theorem toOneNodePair_B₁_J_expand :
    (p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
      hchar hzero hC3 hC4 hζO hζS).B₁.J =
      4 * (surfaceSpinPaperLogDet p.S₁ p.Q₁ (CitedInputs.baseAtlasMetric p.S₁ p.hcharts₁ p.A₁) +
        surfaceStructureConst p.S₁ (CitedInputs.baseAtlasMetric p.S₁ p.hcharts₁ p.A₁) / 2 -
        Real.log (thetaCharNormSq P₁.oldPeriodMatrix p.baseα₁ p.baseβ₁)) := rfl

theorem toOneNodePair_B₀_J_expand :
    (p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
      hchar hzero hC3 hC4 hζO hζS).B₀.J =
      4 * (surfaceSpinPaperLogDet p.S₀ p.Q₀ (CitedInputs.baseAtlasMetric p.S₀ p.hcharts₀ p.A₀) +
        surfaceStructureConst p.S₀ (CitedInputs.baseAtlasMetric p.S₀ p.hcharts₀ p.A₀) / 2 -
        Real.log (thetaCharNormSq P₀.oldPeriodMatrix p.baseα₀ p.baseβ₀)) := rfl

/-- The fibre period matrix entries are actual integrals of the constructed normalized forms over
the actual closed B-cycles (D1b, `oneNodePeriods_matrix`). -/
theorem toOneNodePair_F₁_period (n : ℕ) (i j : ι₁ ⊕ Unit) :
    ((p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
      hchar hzero hC3 hC4 hζO hζS).F₁ n).period i j =
      (N₁.bCycles P₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ (n + k₁) i).integral
        (N₁.form p.hcharts₁ p.hfirst₁ p.hsecond₁ (n + k₁) j) := rfl

/-- The base period matrix entries are integrals of the normalized seeds over the fixed
B-cycles. -/
theorem toOneNodePair_B₁_period (i j : ι₁) :
    (p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
      hchar hzero hC3 hC4 hζO hζS).B₁.period i j =
      (P₁.oldB i).integral (N₁.data (Sum.inl j)).seed := rfl

/-- The limit field of the produced pair is the statement of `limit` (built by
`limit_of_analytic`). -/
theorem toOneNodePair_limit :
    (p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
      hchar hzero hC3 hC4 hζO hζS).limit =
      p.limit N₁ P₁ k₁ N₀ P₀ k₀ hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀ hchar hzero hC3 hC4 hζO hζS :=
  rfl

end Producer

/-! #### The parameter-matching hypothesis is satisfiable -/

open ArithCoh.Jorgenson.Degeneration.Fay in
/-- Two Fay seed collections always admit a common parameter tail: both are shifts of
`1/(m+1)`. So `hτ₁`, `hτ₀` of `toOneNodePair` can always be met by choosing `τ`. -/
theorem exists_common_parameter
    {Y₁ : Type} [TopologicalSpace Y₁] [T2Space Y₁] {Y₀ : Type} [TopologicalSpace Y₀] [T2Space Y₀]
    {B₁ : BaseCharts Y₁} {S₁ : FiniteHolAtlas Y₁} {e₁₁ e₂₁ : S₁.ι}
    {B₀ : BaseCharts Y₀} {S₀ : FiniteHolAtlas Y₀} {e₁₀ e₂₀ : S₀.ι}
    (N₁ : NormalizedSeedCollection (ι := ι₁) B₁ S₁ e₁₁ e₂₁)
    (N₀ : NormalizedSeedCollection (ι := ι₀) B₀ S₀ e₁₀ e₂₀) :
    ∃ (τ : ℕ → Parameter) (k₁ k₀ : ℕ),
      (∀ n, N₁.parameter (n + k₁) = τ n) ∧ (∀ n, N₀.parameter (n + k₀) = τ n) ∧
        Tendsto (fun n => (τ n).value) atTop (𝓝 0) := by
  have hext : ∀ a b : Parameter, a.value = b.value → a = b := by
    rintro ⟨v, _, _⟩ ⟨w, _, _⟩ h
    simp only at h
    subst h
    rfl
  set c₁ := commonCutoff (fun i => (N₁.fixed i).sewingRegion)
  set c₀ := commonCutoff (fun i => (N₀.fixed i).sewingRegion)
  refine ⟨fun n => N₁.parameter (n + c₀), c₀, c₁, fun n => rfl, fun n => hext _ _ ?_, ?_⟩
  · show parameterValue (n + c₁ + c₀) = parameterValue (n + c₀ + c₁)
    rw [Nat.add_right_comm]
  · exact (sequenceParameter_tendsto N₁.fixed).comp (tendsto_add_atTop_nat c₀)

end GeometricOneNodePair

end ArithCoh.Jorgenson.Degeneration.GeometricPair
