module

public import RequestProject.Archimedean.XSigmaSurfaceData
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedResolventHilbertBasis

/-!
# `XSigmaAnalyticSurfaceData`: an analytic spin structure on `X_σ`, with no algebraic line

The analytic-spin variant of `XSigmaSurfaceData`. The spin structure is given analytically, as a
`LineCocycle` on the holomorphic atlas of `X_σ` formed by the frame charts of a frame partition
`PO` of `O` (`xSigmaLineHolAtlas C σ hSmooth O PO`), together with a spin isomorphism
`hₖ : Lₖ ⊗ Lₖ ≅ Kₖ` on that cocycle. No line `L : C.X.Modules` is involved.

Everything the spectral stack needs is *derived*, not chosen:
* `D.lineAtlas`: the spin cocycle as an `AtlasPort.LineAtlas` (`LineCocycle.toLineAtlas`);
* `D.partitionS`: `PO` itself, read as a partition of `D.lineAtlas` (same charts, same weights);
* `D.areaS`: `A` read on the charts of `D.lineAtlas` (same weights);
* `D.metricS`: the spin metric `‖eₖ‖² = (|hₖ|²/Aₖ)^{1/2}` (as `xSigmaSpinMetric`);
* `D.char`: the spin characteristic, *the* `ε` with `IsSpinCharacteristic` (`char_spec`/`_unique`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Jorgenson.Degeneration.Conformal
open scoped ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance xSigmaAnalyticSurfaceDataTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- **An analytic spin structure on `X_σ`, with the metric data of `J`.** `κ` indexes the
symplectic basis. The atlas is the frame atlas of `PO`; `spin` is the line `S` as a cocycle on it
and `h` the spin isomorphism `eₖ ⊗ eₖ ↦ hₖ dzₖ`. -/
structure XSigmaAnalyticSurfaceData (κ : Type) [Fintype κ] [DecidableEq κ] where
  PO : ComplexFibreFiniteFramePartition C σ hSmooth O
  A : ComplexFibreSmoothAreaDensity C σ hSmooth O
  spin : ArithCoh.Theta.LineCocycle (xSigmaLineHolAtlas C σ hSmooth O PO)
  h : (xSigmaLineHolAtlas C σ hSmooth O PO).ι → ℂ → ℂ
  h_holo : ∀ k, DifferentiableOn ℂ (h k) ((xSigmaLineHolAtlas C σ hSmooth O PO).chart k).target
  h_ne_zero : ∀ k z, z ∈ ((xSigmaLineHolAtlas C σ hSmooth O PO).chart k).target → h k z ≠ 0
  h_spin : ∀ k l z, z ∈ (transition (xSigmaLineHolAtlas C σ hSmooth O PO).chart k l).source →
    h k z * spin.coeff k l z ^ 2 =
      (ArithCoh.Theta.canonicalCocycle (xSigmaLineHolAtlas C σ hSmooth O PO)).coeff k l z *
        h l (transition (xSigmaLineHolAtlas C σ hSmooth O PO).chart k l z)
  m : ArithCoh.Theta.SymplecticMarking (xSigmaLineHolAtlas C σ hSmooth O PO) κ

namespace XSigmaAnalyticSurfaceData

variable {C σ hSmooth} {κ : Type} [Fintype κ] [DecidableEq κ]
  (D : XSigmaAnalyticSurfaceData C σ hSmooth κ)

/-- The holomorphic atlas of `X_σ` (frame charts of `D.PO`). -/
abbrev atlas : ArithCoh.Jorgenson.Surface.FiniteHolAtlas (ComplexRationalPoint C σ) :=
  xSigmaLineHolAtlas C σ hSmooth O D.PO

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

/-! ### The spin line as an `AtlasPort.LineAtlas`, with its derived metric data -/

instance compactSpace : CompactSpace (ComplexRationalPoint C σ) := xSigmaSurface_compactSpace C σ
instance t2Space : T2Space (ComplexRationalPoint C σ) := xSigmaSurface_t2Space C σ

/-- The spin cocycle as the shared `AtlasPort.LineAtlas`. -/
def lineAtlas : AtlasPort.LineAtlas (ComplexRationalPoint C σ) := D.spin.toLineAtlas

/-- `D.PO` read as a partition of `D.lineAtlas` (same charts, same weights). -/
def partitionS : AtlasPort.ComplexFibreFiniteFramePartition D.lineAtlas :=
  letI : Fintype D.lineAtlas.ι := D.atlas.fintype
  { frames := Finset.univ
    cover := fun p => by
      obtain ⟨i, hi, hp⟩ := D.PO.cover p
      exact ⟨⟨i, hi⟩, Finset.mem_univ _, hp⟩
    weight := fun k => D.PO.weight k.val
    smooth := fun k i => D.PO.smooth k.val i.val
    nonneg := fun k p => D.PO.nonneg k.val p
    sum_one := fun p => (Finset.sum_coe_sort _ (fun k => D.PO.weight k p)).trans (D.PO.sum_one p)
    support := fun k => D.PO.support k.val }

/-- `A` read on the charts of `D.lineAtlas`. -/
def areaS : AtlasPort.ComplexFibreSmoothAreaDensity D.lineAtlas where
  weight k := D.A.weight k.val
  smooth k := D.A.smooth k.val
  positive k := D.A.positive k.val
  transition k l := D.A.transition k.val l.val

/-- The spin metric weight `‖eₖ‖² = (|hₖ|² / Aₖ)^{1/2}`. -/
def spinWeight (k : D.atlas.ι) (z : ℂ) : ℝ := Real.sqrt (‖D.h k z‖ ^ 2 / D.A.weight k.val z)

theorem spinWeight_positive (k : D.atlas.ι) (z : ℂ) (hz : z ∈ (D.atlas.chart k).target) :
    0 < D.spinWeight k z :=
  Real.sqrt_pos.mpr (div_pos (pow_pos (norm_pos_iff.mpr (D.h_ne_zero k z hz)) 2)
    (D.A.positive k.val z hz))

theorem spinWeight_smooth (k : D.atlas.ι) :
    ContDiffOn ℝ ∞ (D.spinWeight k) (D.atlas.chart k).target := by
  have ho := (D.atlas.chart k).open_target
  have hh : ContDiffOn ℝ ∞ (D.h k) (D.atlas.chart k).target :=
    ((D.h_holo k).contDiffOn ho).restrict_scalars ℝ
  refine ((hh.norm_sq ℝ).div (D.A.smooth k.val) fun z hz =>
    (D.A.positive k.val z hz).ne').sqrt ?_
  intro z hz
  exact (div_pos (pow_pos (norm_pos_iff.mpr (D.h_ne_zero k z hz)) 2)
    (D.A.positive k.val z hz)).ne'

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
  have hA := D.A.transition i.val j.val z hz
  have hAi := D.A.positive i.val z hz.1
  have hAj := D.A.positive j.val _ hTz
  change D.A.weight i.val z = Complex.normSq (deriv (transition D.atlas.chart i j) z) *
    D.A.weight j.val (transition D.atlas.chart i j z) at hA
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
  have key : ‖D.h i z‖ ^ 2 / D.A.weight i.val z =
      (g' ^ 2) ^ 2 * (‖D.h j (T z)‖ ^ 2 / D.A.weight j.val (T z)) := by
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

/-- The eigenvalues of `D*D = ∂̄*∂̄` on `S` (with zero modes), from the vendored AtlasPort stack. -/
abbrev eigenvalueS : AtlasPort.ComplexFibreIntegratedResolventBasisIndex D.lineAtlas
    D.partitionS D.areaS D.metricS → ℝ :=
  AtlasPort.complexFibreIntegratedResolventBasisLaplacianEigenvalue D.lineAtlas
    D.partitionS D.areaS D.metricS

/-- The hypotheses of `XSigmaAnalyticJConstant g`. -/
def Admissible (g : ℕ) : Prop :=
  ConnectedSpace (ComplexRationalPoint C σ) ∧ D.spin.h0 = 0 ∧ ArithCoh.Theta.genus D.atlas = g

end XSigmaAnalyticSurfaceData

end ArithCoh.Archimedean
