module

public import RequestProject.Theta.Core.Statements
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedResolventHilbertBasis
public import RequestProject.Jorgenson.Surface.AtlasScalar

/-!
# `AnalyticSurfaceData`: a compact Riemann surface with an analytic spin structure

The carrier-generic version of `XSigmaAnalyticSurfaceData`: `M` is any compact Hausdorff space
with a finite holomorphic atlas (`FiniteHolAtlas`). Nothing scheme-theoretic is involved. The
spin structure is a `LineCocycle` on the atlas, with a spin isomorphism `hₖ : Lₖ ⊗ Lₖ ≅ Kₖ`.

Everything the spectral stack needs is *derived*, through the AtlasPort `LineAtlas` layer:
* `O`: `D.lineAtlasO`, the trivial line on the charts (`AtlasPort.scalarLineAtlas`, which is the
  `LineAtlas` of the trivial `LineCocycle`, `trivialCocycle_toLineAtlas`), with the unit metric
  `D.metricO` (weight `1`), the partition `D.partition` and the area density `D.A`;
* `S`: `D.lineAtlas` (the spin cocycle), with `D.partition`, `D.A` read on its (identical) charts
  and the spin metric `‖eₖ‖² = (|hₖ|²/Aₖ)^{1/2}` (`D.metricS`);
* `D.char`: the spin characteristic, *the* `ε` with `IsSpinCharacteristic`.
-/

@[expose] public noncomputable section

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open scoped ContDiff

namespace ArithCoh.Archimedean

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]

/-- The trivial line cocycle `g_ij = 1` on overlaps: the fields of `AtlasPort.scalarLineAtlas`. -/
def trivialCocycle (S : FiniteHolAtlas M) : ArithCoh.Theta.LineCocycle S where
  coeff := (AtlasPort.scalarLineAtlas S.chart S.cover S.holo).coeff
  coeff_zero := (AtlasPort.scalarLineAtlas S.chart S.cover S.holo).coeff_zero
  coeff_analytic := (AtlasPort.scalarLineAtlas S.chart S.cover S.holo).coeff_analytic
  coeff_self := (AtlasPort.scalarLineAtlas S.chart S.cover S.holo).coeff_self
  coeff_comp := (AtlasPort.scalarLineAtlas S.chart S.cover S.holo).coeff_comp

theorem trivialCocycle_toLineAtlas (S : FiniteHolAtlas M) :
    (trivialCocycle S).toLineAtlas = AtlasPort.scalarLineAtlas S.chart S.cover S.holo := rfl

/-- **A compact Riemann surface with an analytic spin structure and the metric data of `J`.**
`κ` indexes the symplectic basis; `spin` is `S` as a cocycle, `h` the spin isomorphism
`eₖ ⊗ eₖ ↦ hₖ dzₖ`; `partition`, `A` live on the charts of `atlas` (via the trivial line). -/
structure AnalyticSurfaceData (M : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M]
    (κ : Type) [Fintype κ] [DecidableEq κ] where
  atlas : FiniteHolAtlas M
  spin : ArithCoh.Theta.LineCocycle atlas
  h : atlas.ι → ℂ → ℂ
  h_holo : ∀ k, DifferentiableOn ℂ (h k) (atlas.chart k).target
  h_ne_zero : ∀ k z, z ∈ (atlas.chart k).target → h k z ≠ 0
  h_spin : ∀ k l z, z ∈ (transition atlas.chart k l).source →
    h k z * spin.coeff k l z ^ 2 =
      (ArithCoh.Theta.canonicalCocycle atlas).coeff k l z * h l (transition atlas.chart k l z)
  partition : AtlasPort.ComplexFibreFiniteFramePartition
    (AtlasPort.scalarLineAtlas atlas.chart atlas.cover atlas.holo)
  A : AtlasPort.ComplexFibreSmoothAreaDensity
    (AtlasPort.scalarLineAtlas atlas.chart atlas.cover atlas.holo)
  m : ArithCoh.Theta.SymplecticMarking atlas κ

namespace AnalyticSurfaceData

variable {κ : Type} [Fintype κ] [DecidableEq κ] (D : AnalyticSurfaceData M κ)

/-- The spin structure, as the shared `SpinData` (witness `D.h`). -/
theorem hspin : ArithCoh.Theta.SpinData D.atlas D.spin :=
  ⟨D.h, fun k => ⟨D.h_holo k, D.h_ne_zero k⟩, D.h_spin⟩

/-- The spin characteristic `ε = (q(aᵢ), q(bᵢ))` of `D.hspin` with respect to `D.m`. -/
def char : ArithCoh.Theta.HalfChar κ :=
  (fun i => ArithCoh.Theta.spinQuadratic D.atlas D.spin D.hspin (D.m.a i).toImmersedLoop,
    fun i => ArithCoh.Theta.spinQuadratic D.atlas D.spin D.hspin (D.m.b i).toImmersedLoop)

theorem char_spec : ArithCoh.Theta.IsSpinCharacteristic D.atlas D.m D.spin D.hspin D.char := rfl

theorem char_unique (ε : ArithCoh.Theta.HalfChar κ)
    (hε : ArithCoh.Theta.IsSpinCharacteristic D.atlas D.m D.spin D.hspin ε) : ε = D.char := hε

/-- The period matrix of the marking. -/
def period : Matrix κ κ ℂ := ArithCoh.Theta.periodMatrix D.atlas D.m

/-! ### `O`: the trivial line with the unit metric -/

/-- The trivial line `O` on the charts of `D.atlas`. -/
abbrev lineAtlasO : AtlasPort.LineAtlas M :=
  AtlasPort.scalarLineAtlas D.atlas.chart D.atlas.cover D.atlas.holo

theorem lineAtlasO_eq_trivialCocycle : D.lineAtlasO = (trivialCocycle D.atlas).toLineAtlas := rfl

/-- The canonical unit metric on `O`: the constant section `1` has length `1`. -/
def metricO : AtlasPort.ComplexFibreSmoothLineCoefficientMetric D.lineAtlasO :=
  AtlasPort.scalarUnitLineMetric D.atlas.chart D.atlas.cover D.atlas.holo

theorem metricO_weight (k : D.atlas.ι) (z : ℂ) : D.metricO.weight k z = 1 := rfl

/-- The eigenvalues of `D*D = ∂̄*∂̄` on `O` (with zero modes). -/
abbrev eigenvalueO : AtlasPort.ComplexFibreIntegratedResolventBasisIndex D.lineAtlasO
    D.partition D.A D.metricO → ℝ :=
  AtlasPort.complexFibreIntegratedResolventBasisLaplacianEigenvalue D.lineAtlasO
    D.partition D.A D.metricO

/-! ### `S`: the spin line with the spin metric -/

/-- The spin cocycle as the shared `AtlasPort.LineAtlas`. -/
def lineAtlas : AtlasPort.LineAtlas M := D.spin.toLineAtlas

/-- `D.partition` read on `D.lineAtlas` (same charts, same weights). -/
def partitionS : AtlasPort.ComplexFibreFiniteFramePartition D.lineAtlas where
  frames := D.partition.frames
  cover := D.partition.cover
  weight := D.partition.weight
  smooth := D.partition.smooth
  nonneg := D.partition.nonneg
  sum_one := D.partition.sum_one
  support := D.partition.support

/-- `D.A` read on `D.lineAtlas` (same charts, same weights). -/
def areaS : AtlasPort.ComplexFibreSmoothAreaDensity D.lineAtlas where
  weight := D.A.weight
  smooth := D.A.smooth
  positive := D.A.positive
  transition := D.A.transition

/-- The spin metric weight `‖eₖ‖² = (|hₖ|² / Aₖ)^{1/2}`. -/
def spinWeight (k : D.atlas.ι) (z : ℂ) : ℝ := Real.sqrt (‖D.h k z‖ ^ 2 / D.A.weight k z)

theorem spinWeight_positive (k : D.atlas.ι) (z : ℂ) (hz : z ∈ (D.atlas.chart k).target) :
    0 < D.spinWeight k z :=
  Real.sqrt_pos.mpr (div_pos (pow_pos (norm_pos_iff.mpr (D.h_ne_zero k z hz)) 2)
    (D.A.positive k z hz))

theorem spinWeight_smooth (k : D.atlas.ι) :
    ContDiffOn ℝ ∞ (D.spinWeight k) (D.atlas.chart k).target := by
  have ho := (D.atlas.chart k).open_target
  have hh : ContDiffOn ℝ ∞ (D.h k) (D.atlas.chart k).target :=
    ((D.h_holo k).contDiffOn ho).restrict_scalars ℝ
  refine ((hh.norm_sq ℝ).div (D.A.smooth k) fun z hz => (D.A.positive k z hz).ne').sqrt ?_
  intro z hz
  exact (div_pos (pow_pos (norm_pos_iff.mpr (D.h_ne_zero k z hz)) 2) (D.A.positive k z hz)).ne'

theorem spinWeight_transition (i j : D.atlas.ι) (z : ℂ)
    (hz : z ∈ (transition D.atlas.chart i j).source) :
    D.spinWeight i z = Complex.normSq (D.spin.coeff j i (transition D.atlas.chart i j z)) *
      D.spinWeight j (transition D.atlas.chart i j z) := by
  unfold spinWeight
  have hTz : transition D.atlas.chart i j z ∈ (D.atlas.chart j).target :=
    (D.atlas.chart j).map_source hz.2
  have hrev : D.spin.coeff i j z * D.spin.coeff j i (transition D.atlas.chart i j z) = 1 := by
    rw [D.spin.coeff_comp i j i z hz ((D.atlas.chart i).map_target hz.1)]
    exact D.spin.coeff_self i z hz.1
  have hspin := congrArg (fun w : ℂ => ‖w‖ ^ 2) (D.h_spin i j z hz)
  rw [ArithCoh.Theta.canonicalCocycle_coeff_of_mem _ hz] at hspin
  have hA := D.A.transition i j z hz
  have hAi := D.A.positive i z hz.1
  change D.A.weight i z = Complex.normSq (deriv (transition D.atlas.chart i j) z) *
    D.A.weight j (transition D.atlas.chart i j z) at hA
  set T := transition D.atlas.chart i j
  simp only [norm_mul, norm_pow] at hspin
  rw [Complex.normSq_eq_norm_sq] at hA ⊢
  set g := ‖D.spin.coeff i j z‖
  set g' := ‖D.spin.coeff j i (T z)‖
  have hgg : g * g' = 1 := by
    have := congrArg norm hrev
    rwa [norm_mul, norm_one] at this
  have hd : 0 < ‖deriv T z‖ ^ 2 := by
    rcases (sq_nonneg ‖deriv T z‖).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hA; exact absurd hA hAi.ne'
  have hg0 : 0 ≤ g' := norm_nonneg _
  have key : ‖D.h i z‖ ^ 2 / D.A.weight i z =
      (g' ^ 2) ^ 2 * (‖D.h j (T z)‖ ^ 2 / D.A.weight j (T z)) := by
    have e1 : ‖D.h i z‖ ^ 2 = (g' ^ 2) ^ 2 * (‖deriv T z‖ ^ 2 * ‖D.h j (T z)‖ ^ 2) := by
      calc ‖D.h i z‖ ^ 2 = ‖D.h i z‖ ^ 2 * (g * g') ^ 4 := by rw [hgg]; ring
        _ = (g' ^ 2) ^ 2 * (‖D.h i z‖ * g ^ 2) ^ 2 := by ring
        _ = _ := by rw [hspin]; ring
    have hd' : ‖deriv T z‖ ≠ 0 := fun h0 => by rw [h0] at hd; simp at hd
    rw [hA, e1]
    field_simp
  rw [key, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- **The spin metric on `D.lineAtlas`**, determined by `A` through the spin isomorphism `h`. -/
def metricS : AtlasPort.ComplexFibreSmoothLineCoefficientMetric D.lineAtlas where
  weight := D.spinWeight
  smooth := D.spinWeight_smooth
  positive := D.spinWeight_positive
  transition := D.spinWeight_transition

/-- The eigenvalues of `D*D = ∂̄*∂̄` on `S` (with zero modes). -/
abbrev eigenvalueS : AtlasPort.ComplexFibreIntegratedResolventBasisIndex D.lineAtlas
    D.partitionS D.areaS D.metricS → ℝ :=
  AtlasPort.complexFibreIntegratedResolventBasisLaplacianEigenvalue D.lineAtlas
    D.partitionS D.areaS D.metricS

/-- The hypotheses of `AnalyticJConstant g`. -/
def Admissible (g : ℕ) : Prop :=
  ConnectedSpace M ∧ D.spin.h0 = 0 ∧ ArithCoh.Theta.genus D.atlas = g

end AnalyticSurfaceData

end ArithCoh.Archimedean
