module

public import RequestProject.Archimedean.XSigmaJConstant
public import RequestProject.Archimedean.ComplexFibreCompact
public import RequestProject.Archimedean.ComplexFibreHausdorff
public import RequestProject.Jorgenson.Degeneration.ConformalAtlasMetric

/-!
# `XSigmaSurfaceData`: the data of `xSigmaJ`, transported to shared atlas-level objects

A plain record bundling the inputs of `xSigmaJ` (line `L`, frame partition `P`, spin datum `S`,
frame partition `PO` of `O`, area density `A`, symplectic marking `m`), together with its
image in objects declared identically on `codex/mumford-branch` and `jorgenson/branch`
(`FiniteHolAtlas`, `ArithCoh.Theta.LineCocycle` / `SpinData`, `SymplecticMarking`, `HalfChar`,
`thetaChar`, `periodMatrix`, `Conformal.AtlasMetric`, `AtlasPort.LineAtlas`):

* `D.atlas` (the frame atlas of `P`), `D.spinCocycle`, `D.spinH`, `D.spinData`;
* `D.metric : AtlasMetric D.atlas.chart`: the area density `A` read on the charts of `D.atlas`;
* `D.atlasO`, `D.metricO`: the same for the frame atlas of `PO` (the `O`-part of `J`);
* `D.lineAtlas`, `D.lineAtlasO`: the two lines as the shared `AtlasPort.LineAtlas`
  (`LineCocycle.toLineAtlas`), the input type of the AtlasPort spectral stack;
* `D.spinWeight`: the `S`-metric `(|hₖ|² / Aₖ)^{1/2}` as a plain chart function;
* `D.period`, `D.char`, `D.charα`, `D.charβ`: the period matrix and the spin characteristic,
  with `charα i = εᵢ/2`, `charβ i = ε'ᵢ/2` as real vectors.

The carrier is `ComplexRationalPoint C σ` with `complexRationalPointTopology C σ`; it is compact
and Hausdorff (`xSigmaSurface_compactSpace`, `xSigmaSurface_t2Space`). Connectedness is not
proved on this branch (it is a hypothesis of `XSigmaJConstant`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Jorgenson.Degeneration.Conformal

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance xSigmaSurfaceDataTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The carrier of every `XSigmaSurfaceData` is compact. -/
theorem xSigmaSurface_compactSpace :
    letI := complexRationalPointTopology C σ
    CompactSpace (ComplexRationalPoint C σ) := complexRationalPoint_compactSpace C σ

/-- The carrier of every `XSigmaSurfaceData` is Hausdorff. -/
theorem xSigmaSurface_t2Space :
    letI := complexRationalPointTopology C σ
    T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ

/-- **The inputs of `xSigmaJ`, bundled.** `κ` indexes the symplectic basis. -/
structure XSigmaSurfaceData (κ : Type) [Fintype κ] [DecidableEq κ] where
  L : C.X.Modules
  P : ComplexFibreFiniteFramePartition C σ hSmooth L
  S : XSigmaSpinDatum C σ hSmooth L
  PO : ComplexFibreFiniteFramePartition C σ hSmooth O
  A : ComplexFibreSmoothAreaDensity C σ hSmooth O
  m : ArithCoh.Theta.SymplecticMarking (xSigmaLineHolAtlas C σ hSmooth L P) κ

namespace XSigmaSurfaceData

variable {C σ hSmooth} {κ : Type} [Fintype κ] [DecidableEq κ]
  (D : XSigmaSurfaceData C σ hSmooth κ)

/-! ### The `S`-side: atlas, cocycle, spin structure -/

/-- The finite holomorphic atlas (frame charts of `D.P`). -/
abbrev atlas : ArithCoh.Jorgenson.Surface.FiniteHolAtlas (ComplexRationalPoint C σ) :=
  xSigmaLineHolAtlas C σ hSmooth D.L D.P

/-- The line cocycle of `L` on `D.atlas`. -/
def spinCocycle : ArithCoh.Theta.LineCocycle D.atlas := xSigmaLineCocycle C σ hSmooth D.L D.P

/-- The spin isomorphism in the charts of `D.atlas`: `eₖ ⊗ eₖ ↦ hₖ dzₖ`. -/
def spinH : D.atlas.ι → ℂ → ℂ := fun k => D.S.h k.val

theorem spinH_holo (k : D.atlas.ι) : DifferentiableOn ℂ (D.spinH k) (D.atlas.chart k).target :=
  D.S.holo k.val

theorem spinH_ne_zero (k : D.atlas.ι) (z : ℂ) (hz : z ∈ (D.atlas.chart k).target) :
    D.spinH k z ≠ 0 := D.S.ne_zero k.val z hz

/-- The spin law in shared terms: `hₖ cₖₗ² = Kₖₗ · (hₗ ∘ Tₖₗ)`. -/
theorem spinH_spin (k l : D.atlas.ι) (z : ℂ) (hz : z ∈ (transition D.atlas.chart k l).source) :
    D.spinH k z * D.spinCocycle.coeff k l z ^ 2 =
      (ArithCoh.Theta.canonicalCocycle D.atlas).coeff k l z *
        D.spinH l (transition D.atlas.chart k l z) := by
  rw [ArithCoh.Theta.canonicalCocycle_coeff_of_mem _ hz]
  exact D.S.spin k.val l.val z hz

/-- The spin structure, as the shared `SpinData`. -/
theorem spinData : ArithCoh.Theta.SpinData D.atlas D.spinCocycle := D.S.spinData D.P

/-! ### The area density as `AtlasMetric`s -/

/-- `A` on the charts of `D.atlas`: the weight of `A` on the unit chart at the same center. -/
def areaWeight : D.atlas.ι → ℂ → ℝ := fun k => D.A.weight (xSigmaUnitChartAt C σ D.L k.val)

/-- **The area density `A` as a conformal metric on `D.atlas`.** -/
def metric : AtlasMetric D.atlas.chart where
  cover := D.atlas.cover
  holomorphic := D.atlas.holo
  weight := D.areaWeight
  smooth k := (xSigmaAreaToLine C σ hSmooth D.L D.A).smooth k.val
  positive k := (xSigmaAreaToLine C σ hSmooth D.L D.A).positive k.val
  transform k l := (xSigmaAreaToLine C σ hSmooth D.L D.A).transition k.val l.val

theorem metric_weight (k : D.atlas.ι) (z : ℂ) :
    D.metric.weight k z = (xSigmaAreaToLine C σ hSmooth D.L D.A).weight k.val z := rfl

/-- The frame atlas of `D.PO` (the atlas of the `O`-determinant). -/
abbrev atlasO : ArithCoh.Jorgenson.Surface.FiniteHolAtlas (ComplexRationalPoint C σ) :=
  xSigmaLineHolAtlas C σ hSmooth O D.PO

/-- **The area density `A` as a conformal metric on `D.atlasO`.** -/
def metricO : AtlasMetric D.atlasO.chart where
  cover := D.atlasO.cover
  holomorphic := D.atlasO.holo
  weight k := D.A.weight k.val
  smooth k := D.A.smooth k.val
  positive k := D.A.positive k.val
  transform k l := D.A.transition k.val l.val

theorem metricO_weight (k : D.atlasO.ι) (z : ℂ) : D.metricO.weight k z = D.A.weight k.val z :=
  rfl

/-! ### The spin metric -/

/-- The `S`-metric in the charts of `D.atlas`: `‖eₖ‖² = (|hₖ|² / Aₖ)^{1/2}`. -/
def spinWeight (k : D.atlas.ι) (z : ℂ) : ℝ :=
  Real.sqrt (‖D.spinH k z‖ ^ 2 / D.metric.weight k z)

theorem spinWeight_eq (k : D.atlas.ι) (z : ℂ) :
    D.spinWeight k z =
      (xSigmaSpinMetric D.S (xSigmaAreaToLine C σ hSmooth D.L D.A)).weight k.val z := rfl

theorem spinWeight_positive (k : D.atlas.ι) (z : ℂ) (hz : z ∈ (D.atlas.chart k).target) :
    0 < D.spinWeight k z :=
  xSigmaSpinMetricWeight_positive D.S (xSigmaAreaToLine C σ hSmooth D.L D.A) k.val z hz

/-- Transformation law of the `S`-metric (a line metric: by `|c|²` of the reverse cocycle). -/
theorem spinWeight_transition (k l : D.atlas.ι) (z : ℂ)
    (hz : z ∈ (transition D.atlas.chart k l).source) :
    D.spinWeight k z = Complex.normSq (D.spinCocycle.coeff l k (transition D.atlas.chart k l z)) *
      D.spinWeight l (transition D.atlas.chart k l z) :=
  xSigmaSpinMetricWeight_transition D.S (xSigmaAreaToLine C σ hSmooth D.L D.A) k.val l.val z hz

/-! ### The shared `LineAtlas` form (input of the AtlasPort spectral stack) -/

/-- `L` on `D.atlas` as the shared `AtlasPort.LineAtlas` (via `LineCocycle.toLineAtlas`). -/
def lineAtlas : ArithCoh.Archimedean.AtlasPort.LineAtlas (ComplexRationalPoint C σ) :=
  letI := xSigmaSurface_compactSpace C σ; letI := xSigmaSurface_t2Space C σ
  D.spinCocycle.toLineAtlas

/-- `O` on `D.atlasO` as the shared `AtlasPort.LineAtlas`. -/
def lineAtlasO : ArithCoh.Archimedean.AtlasPort.LineAtlas (ComplexRationalPoint C σ) :=
  letI := xSigmaSurface_compactSpace C σ; letI := xSigmaSurface_t2Space C σ
  (xSigmaLineCocycle C σ hSmooth O D.PO).toLineAtlas

/-! ### Period matrix and characteristic -/

/-- The period matrix of the marking. -/
def period : Matrix κ κ ℂ := ArithCoh.Theta.periodMatrix D.atlas D.m

/-- The spin characteristic `ε` of `S` with respect to `m`. -/
def char : ArithCoh.Theta.HalfChar κ := xSigmaSpinCharacteristic D.S D.P D.m

theorem char_spec :
    ArithCoh.Theta.IsSpinCharacteristic D.atlas D.m D.spinCocycle D.spinData D.char := rfl

/-- `α = ε/2` as a real vector. -/
def charα (i : κ) : ℝ := ((D.char.1 i).val : ℝ) / 2

/-- `β = ε'/2` as a real vector. -/
def charβ (i : κ) : ℝ := ((D.char.2 i).val : ℝ) / 2

theorem char_theta (z : κ → ℂ) :
    D.char.theta D.period z = ArithCoh.Theta.thetaChar D.charα D.charβ D.period z := rfl

end XSigmaSurfaceData

end ArithCoh.Archimedean
