module

public import RequestProject.Jorgenson.Degeneration.FayBaseTateInputs
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinContinuousSquare

/-!
# Background metric and spin structures on the marked flat torus `torusBaseAtlas`

The genus-1 base of the (2,1) pair (`PairZeroPair`) is the marked rectangular flat torus
`torusBase b hb` with the six-chart atlas `torusBaseAtlas b hb` (four flat charts, two marked
charts `z = (W − pₖ)/ε`) of `FayBaseTateAtlas`. Every chart has `(chart i).symm z = proj (flat i z)`
with `flat i z = shift i + scale i · z`.

* `torusMarkedFlat b hb : AtlasMetric (torusBaseAtlas b hb).chart`: the flat metric `|dW|²`,
  i.e. weight `|scale i|²` in chart `i` (`1` in the flat charts, `ε²` in the marked charts);
* `torusBaseMetric b hb : AtlasMetric (baseMetricChart (X := FlatTorus))` (for the charted space
  `torusChartedSpace b hb`): the same metric read in every chart of the maximal atlas;
* `torusBaseMetric_first`, `torusBaseMetric_second`: in both marked charts the weight is the
  constant `ε²` on the whole chart target (in particular on the closed unit disk);
* `torusMarkedSpin b hb ε δ : SpinAtlas (torusBaseAtlas b hb)`: the flat spin line of the
  character `(m, n) ↦ (−1)^{εm+δn}` (as `torusSpin` on the four-chart atlas), with the constant
  factor `√(scale j)/√(scale i)` for the affine marked charts:
  `change i j p = (√sⱼ/√sᵢ) · exp(πi(ε Δx + δ Δy))`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex
open scoped ContDiff Manifold
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Degeneration.FayBaseTate

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

variable (b : ℝ) (hb : 0 < b)

/-! ### The flat metric -/

include hb in
theorem normSq_chartScale_pos (i : Idx) : 0 < Complex.normSq (chartScale b i) :=
  Complex.normSq_pos.mpr (chartScale_ne_zero b hb i)

/-- The flat metric `|dW|²` on the marked atlas: weight `|scale i|²` in chart `i`. -/
def torusMarkedFlat : AtlasMetric (torusBaseAtlas b hb).chart where
  cover := (torusBaseAtlas b hb).cover
  holomorphic := (torusBaseAtlas b hb).holo
  weight i _ := Complex.normSq (chartScale b i)
  smooth _ := contDiffOn_const
  positive i _ _ := normSq_chartScale_pos b hb i
  transform i j z hz := by
    change Complex.normSq (chartScale b i) =
      Complex.normSq (deriv (transition (baseChart b hb) i j) z) * Complex.normSq (chartScale b j)
    rw [transition_deriv b hb i j hz, map_div₀]
    have := (normSq_chartScale_pos b hb j).ne'
    field_simp

theorem torus_union_holo :
    letI := torusChartedSpace b hb
    ∀ i j : Idx ⊕ BaseMetricIndex FlatTorus,
      transition (Sum.elim (torusBaseAtlas b hb).chart (baseMetricChart (X := FlatTorus))) i j ∈
        complexGroupoid := by
  letI := torusChartedSpace b hb
  have hall : ∀ k : Idx ⊕ BaseMetricIndex FlatTorus,
      Sum.elim (torusBaseAtlas b hb).chart (baseMetricChart (X := FlatTorus)) k ∈
        complexGroupoid.maximalAtlas FlatTorus := by
    rintro (k | k)
    · exact torusBaseAtlas_mem b hb k
    · exact k.property
  intro i j
  exact complexGroupoid.compatible_of_mem_maximalAtlas (hall i) (hall j)

/-- The flat metric read in every chart of the maximal atlas. -/
def torusBaseMetric :
    letI := torusChartedSpace b hb
    AtlasMetric (baseMetricChart (X := FlatTorus)) :=
  letI := torusChartedSpace b hb
  (torusMarkedFlat b hb).rechart (baseMetricChart (X := FlatTorus)) (torus_union_holo b hb)
    (fun p => let ⟨s, hs⟩ := (torusBaseAtlas b hb).cover p;
      ⟨⟨(torusBaseAtlas b hb).chart s, torusBaseAtlas_mem b hb s⟩, hs⟩)

theorem torusBaseMetric_marked (j : Idx) (hj : j = markedFirst ∨ j = markedSecond) {u : ℂ}
    (hu : u ∈ ((torusBaseAtlas b hb).chart j).target) :
    letI := torusChartedSpace b hb
    (torusBaseMetric b hb).weight ⟨(torusBaseAtlas b hb).chart j, torusBaseAtlas_mem b hb j⟩ u =
      Complex.normSq (eps b : ℂ) := by
  letI := torusChartedSpace b hb
  have hsrc : ((torusBaseAtlas b hb).chart j).symm u ∈ ((torusBaseAtlas b hb).chart j).source :=
    ((torusBaseAtlas b hb).chart j).map_target hu
  change (torusMarkedFlat b hb).readWeight (baseMetricChart (X := FlatTorus))
    ⟨(torusBaseAtlas b hb).chart j, torusBaseAtlas_mem b hb j⟩ u = _
  rw [AtlasMetric.readWeight_eq (torusMarkedFlat b hb) (baseMetricChart (X := FlatTorus))
    (torus_union_holo b hb) ⟨(torusBaseAtlas b hb).chart j, torusBaseAtlas_mem b hb j⟩ hu j hsrc]
  have hd : deriv (transition (Sum.elim (torusBaseAtlas b hb).chart
      (baseMetricChart (X := FlatTorus)))
      (.inr ⟨(torusBaseAtlas b hb).chart j, torusBaseAtlas_mem b hb j⟩) (.inl j)) u = 1 :=
    transition_deriv_self (torusBaseAtlas b hb).chart j hu
  rw [hd, map_one, one_mul]
  rcases hj with rfl | rfl <;> rfl

/-- In the first marked chart the background weight is the constant `ε²`. -/
theorem torusBaseMetric_first {u : ℂ} (hu : u ∈ (torusBase b hb).first.target) :
    letI := torusChartedSpace b hb
    (torusBaseMetric b hb).weight ⟨(torusBase b hb).first, torusBaseAtlas_mem b hb markedFirst⟩ u =
      Complex.normSq (eps b : ℂ) :=
  torusBaseMetric_marked b hb markedFirst (Or.inl rfl) hu

/-- In the second marked chart the background weight is the constant `ε²`. -/
theorem torusBaseMetric_second {u : ℂ} (hu : u ∈ (torusBase b hb).second.target) :
    letI := torusChartedSpace b hb
    (torusBaseMetric b hb).weight
        ⟨(torusBase b hb).second, torusBaseAtlas_mem b hb markedSecond⟩ u =
      Complex.normSq (eps b : ℂ) :=
  torusBaseMetric_marked b hb markedSecond (Or.inr rfl) hu

/-! ### Spin structures -/

/-- The flat chart containing chart `i` (the marked charts are restrictions of flat charts). -/
def flatIdx : Idx → Bool × Bool
  | .inl k => k
  | .inr false => (false, true)
  | .inr true => (true, true)

theorem source_subset_flat (i : Idx) :
    ((torusBaseAtlas b hb).chart i).source ⊆ (torusChart 0 b hb (flatIdx i)).source := by
  rcases i with k | (_ | _)
  · exact subset_rfl
  · intro P hP; exact (markedChart_source b hb hP).1
  · intro P hP; exact (markedChart_source b hb hP).1

/-- `√(scale i)`: `1` for the flat charts, `√ε` for the marked charts. -/
def chartRootT : Idx → ℂ
  | .inl _ => 1
  | .inr _ => (Real.sqrt (eps b) : ℂ)

include hb in
theorem chartRootT_sq (i : Idx) : chartRootT b i ^ 2 = chartScale b i := by
  rcases i with k | (_ | _)
  · simp [chartRootT, chartScale]
  · simp only [chartRootT, chartScale]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (eps_pos b hb).le]
  · simp only [chartRootT, chartScale]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (eps_pos b hb).le]

include hb in
theorem chartRootT_ne_zero (i : Idx) : chartRootT b i ≠ 0 := by
  intro h
  have := chartRootT_sq b hb i
  rw [h, zero_pow two_ne_zero] at this
  exact chartScale_ne_zero b hb i this.symm

/-- The spin transition functions of the character `(ε, δ)` on the marked atlas. -/
def torusMarkedSpinChange (ε δ : Bool) (i j : Idx) (p : FlatTorus) : ℂ :=
  chartRootT b j / chartRootT b i * charExp ε δ (lift (flatIdx j) p - lift (flatIdx i) p)

/-- **The flat spin structure of the character `(ε, δ)` on the marked atlas `torusBaseAtlas`.**
For `(ε, δ) ≠ (false, false)` it is one of the three even spin structures. -/
def torusMarkedSpin (ε δ : Bool) : SpinAtlas (torusBaseAtlas b hb) :=
  spinAtlasOfContinuousSquare (torusBaseAtlas b hb) (torusMarkedSpinChange b ε δ)
    (by
      intro i j
      have hsub : ((torusBaseAtlas b hb).chart i).source ∩ ((torusBaseAtlas b hb).chart j).source ⊆
          (torusChart 0 b hb (flatIdx i)).source ∩ (torusChart 0 b hb (flatIdx j)).source :=
        fun p hp => ⟨source_subset_flat b hb i hp.1, source_subset_flat b hb j hp.2⟩
      have h : ContinuousOn (fun p => lift (flatIdx j) p - lift (flatIdx i) p)
          ((torusChart 0 b hb (flatIdx i)).source ∩ (torusChart 0 b hb (flatIdx j)).source) :=
        ((lift_continuousOn 0 b hb (flatIdx j)).mono fun _ hp => hp.2).sub
          ((lift_continuousOn 0 b hb (flatIdx i)).mono fun _ hp => hp.1)
      have h2 : ContinuousOn (fun p => ((bit ε * (lift (flatIdx j) p - lift (flatIdx i) p).1 +
          bit δ * (lift (flatIdx j) p - lift (flatIdx i) p).2 : ℝ) : ℂ))
          ((torusChart 0 b hb (flatIdx i)).source ∩ (torusChart 0 b hb (flatIdx j)).source) :=
        Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.mul (continuous_fst.comp_continuousOn h)).add
            (continuousOn_const.mul (continuous_snd.comp_continuousOn h)))
      exact (continuousOn_const.mul
        (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul h2))).mono hsub)
    (by
      intro i p _
      simp only [torusMarkedSpinChange, sub_self]
      rw [div_self (chartRootT_ne_zero b hb i), one_mul]
      simp [charExp])
    (by
      intro i j k p _
      simp only [torusMarkedSpinChange]
      have hj := chartRootT_ne_zero b hb j
      have hi := chartRootT_ne_zero b hb i
      rw [show chartRootT b k / chartRootT b j * charExp ε δ (lift (flatIdx k) p - lift (flatIdx j) p) *
          (chartRootT b j / chartRootT b i * charExp ε δ (lift (flatIdx j) p - lift (flatIdx i) p)) =
          chartRootT b k / chartRootT b i * (charExp ε δ (lift (flatIdx k) p - lift (flatIdx j) p) *
            charExp ε δ (lift (flatIdx j) p - lift (flatIdx i) p)) by field_simp]
      rw [charExp_mul]
      congr 2
      abel)
    (by
      intro i j p hp
      have hi := source_subset_flat b hb i hp.1
      have hj := source_subset_flat b hb j hp.2
      obtain ⟨m, n, h⟩ := lift_sub_int 0 b hb hi hj
      have hz : (torusBaseAtlas b hb).chart j p ∈
          (transition (torusBaseAtlas b hb).chart j i).source := by
        refine ⟨((torusBaseAtlas b hb).chart j).map_source hp.2, ?_⟩
        change ((torusBaseAtlas b hb).chart j).symm (((torusBaseAtlas b hb).chart j) p) ∈
          ((torusBaseAtlas b hb).chart i).source
        rw [((torusBaseAtlas b hb).chart j).left_inv hp.2]
        exact hp.1
      change (chartRootT b j / chartRootT b i *
          charExp ε δ (lift (flatIdx j) p - lift (flatIdx i) p)) ^ 2 = _
      rw [mul_pow, h, charExp_sq_int, mul_one, div_pow, chartRootT_sq b hb,
        chartRootT_sq b hb]
      exact (transition_deriv b hb j i hz).symm)

theorem torusMarkedSpin_change (ε δ : Bool) (i j : Idx) (p : FlatTorus) :
    (torusMarkedSpin b hb ε δ).change i j p =
      chartRootT b j / chartRootT b i * charExp ε δ (lift (flatIdx j) p - lift (flatIdx i) p) :=
  rfl

end ArithCoh.Jorgenson.Degeneration.PairZero
