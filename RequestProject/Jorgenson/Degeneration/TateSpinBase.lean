module

public import RequestProject.Jorgenson.Degeneration.TatePlumbingBase
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinContinuousSquare
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinTransitionProperties

/-!
# The base spin data for the Tate plumbing: P¹ with S = O(−1) on a marked atlas

Codex's spin line on a plumbing fibre (`plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts`) needs a
finite holomorphic atlas `S` of the base **containing the two marked charts** (`S.chart e₁ =
B.first`, `S.chart e₂ = B.second`) and spin data `P` on it. `p1Atlas = {chartN, chartS}` does not
contain the scaled marked charts of `tateBase`, so we use the four-chart atlas

  `tateP1Atlas`, index `(s, k) : Bool × Bool`:  chart `(s, false) = p1Chart s`,
  chart `(s, true) = scaledChart (p1Chart s)` (coordinate multiplied by 2),

with `e₁ = (false, true)` (`= tateBase.first`, by `rfl`) and `e₂ = (true, true)`
(`= tateBase.second`, by `rfl`).

**Spin data.** `tateP1Spin` is the P¹ spin structure `p1Spin` (S = O(−1), the unique one) read on
this atlas: `change (s,k) (s',k') x = (c k / c k') · p1SpinChange s s' x` with `c false = 1`,
`c true = √2` (`c k² = σ k`, the chart scale). The square law comes from
`transition (s',k') → (s,k) = σ k · T_{s' s}(σ k'⁻¹ ·)` (`tateP1_transition_eq`). Since P¹ has a
unique spin structure, this is no choice.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff Manifold

namespace ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing

open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

/-! ### The four charts -/

/-- `(s, false) ↦ p1Chart s`, `(s, true) ↦ 2 · p1Chart s` (restricted to `|·| < 2`). -/
def tateP1Chart : Bool × Bool → OpenPartialHomeomorph ProjLine ℂ
  | (s, false) => p1Chart s
  | (s, true) => scaledChart (p1Chart s)

/-- The chart scale `σ k ∈ {1, 2}`. -/
def chartSigma : Bool → ℂ
  | false => 1
  | true => 2

/-- The spin scale `c k ∈ {1, √2}`, `c k ^ 2 = σ k`. -/
def chartRoot : Bool → ℂ
  | false => 1
  | true => (Real.sqrt 2 : ℂ)

theorem chartSigma_ne_zero (k : Bool) : chartSigma k ≠ 0 := by
  cases k <;> norm_num [chartSigma]

theorem chartRoot_sq (k : Bool) : chartRoot k ^ 2 = chartSigma k := by
  cases k
  · simp [chartRoot, chartSigma]
  · simp only [chartRoot, chartSigma]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num

theorem chartRoot_ne_zero (k : Bool) : chartRoot k ≠ 0 := by
  intro h
  have := chartRoot_sq k
  rw [h, zero_pow two_ne_zero] at this
  exact chartSigma_ne_zero k this.symm

theorem tateP1Chart_apply (i : Bool × Bool) (y : ProjLine) :
    tateP1Chart i y = chartSigma i.2 * p1Chart i.1 y := by
  obtain ⟨s, k⟩ := i
  cases k
  · simp [tateP1Chart, chartSigma]
  · rfl

theorem tateP1Chart_symm_apply (i : Bool × Bool) (w : ℂ) :
    (tateP1Chart i).symm w = (p1Chart i.1).symm ((chartSigma i.2)⁻¹ * w) := by
  obtain ⟨s, k⟩ := i
  cases k
  · simp [tateP1Chart, chartSigma]
  · change (p1Chart s).symm (2⁻¹ * w) = _
    rfl

theorem tateP1Chart_source_subset (i : Bool × Bool) :
    (tateP1Chart i).source ⊆ (p1Chart i.1).source := by
  obtain ⟨s, k⟩ := i
  cases k
  · exact subset_rfl
  · intro y hy
    exact (mem_scaledChart_source.mp hy).1

theorem p1Chart_mem_maximalAtlas (s : Bool) :
    p1Chart s ∈ complexGroupoid.maximalAtlas ProjLine := by
  cases s
  · exact chartN_mem_maximalAtlas
  · exact chartS_mem_maximalAtlas

theorem tateP1Chart_mem (i : Bool × Bool) :
    tateP1Chart i ∈ complexGroupoid.maximalAtlas ProjLine := by
  obtain ⟨s, k⟩ := i
  cases k
  · exact p1Chart_mem_maximalAtlas s
  · exact scaledChart_mem (p1Chart_mem_maximalAtlas s)

/-- The four-chart atlas of P¹ containing both marked charts of `tateBase`. -/
def tateP1Atlas : FiniteHolAtlas ProjLine where
  ι := Bool × Bool
  fintype := inferInstance
  chart := tateP1Chart
  cover p := by
    obtain ⟨s, hs⟩ := p1Atlas.cover p
    exact ⟨(s, false), hs⟩
  holo i j := complexGroupoid.compatible_of_mem_maximalAtlas (tateP1Chart_mem i) (tateP1Chart_mem j)

/-- `e₁`: the first marked chart. -/
abbrev tateE1 : tateP1Atlas.ι := (false, true)

/-- `e₂`: the second marked chart. -/
abbrev tateE2 : tateP1Atlas.ι := (true, true)

/-- The reference chart `chartN` (it contains the whole exterior). -/
abbrev tateNref : tateP1Atlas.ι := (false, false)

theorem tateP1_he₁ : tateP1Atlas.chart tateE1 = tateBase.first := rfl

theorem tateP1_he₂ : tateP1Atlas.chart tateE2 = tateBase.second := rfl

theorem tateP1_hcharts (i : tateP1Atlas.ι) :
    tateP1Atlas.chart i ∈ complexGroupoid.maximalAtlas ProjLine := tateP1Chart_mem i

/-! ### Transitions -/

theorem tateP1_transition_eq (i j : Bool × Bool) :
    (transition tateP1Atlas.chart j i : ℂ → ℂ) =
      fun w => chartSigma i.2 * transition p1Chart j.1 i.1 ((chartSigma j.2)⁻¹ * w) := by
  funext w
  change tateP1Chart i ((tateP1Chart j).symm w) = _
  rw [tateP1Chart_apply, tateP1Chart_symm_apply]
  rfl

theorem tateP1_deriv_transition (i j : Bool × Bool) {x : ProjLine}
    (hx : x ∈ (tateP1Chart i).source ∩ (tateP1Chart j).source) :
    deriv (transition tateP1Atlas.chart j i) (tateP1Atlas.chart j x) =
      chartSigma i.2 / chartSigma j.2 *
        deriv (transition p1Chart j.1 i.1) (p1Chart j.1 x) := by
  have hj := tateP1Chart_source_subset j hx.2
  have hi := tateP1Chart_source_subset i hx.1
  have hz : p1Chart j.1 x ∈ (transition p1Chart j.1 i.1).source := by
    refine ⟨(p1Chart j.1).map_source hj, ?_⟩
    change (p1Chart j.1).symm (p1Chart j.1 x) ∈ (p1Chart i.1).source
    rw [(p1Chart j.1).left_inv hj]
    exact hi
  have hT := transition_hasDerivAt p1Chart transition_mem_complexGroupoid j.1 i.1 hz
  have hs : (chartSigma j.2)⁻¹ * tateP1Atlas.chart j x = p1Chart j.1 x := by
    change (chartSigma j.2)⁻¹ * tateP1Chart j x = _
    rw [tateP1Chart_apply, ← mul_assoc, inv_mul_cancel₀ (chartSigma_ne_zero _), one_mul]
  have hlin : HasDerivAt (fun w : ℂ => (chartSigma j.2)⁻¹ * w) ((chartSigma j.2)⁻¹ * 1)
      (tateP1Atlas.chart j x) := (hasDerivAt_id _).const_mul _
  rw [← hs] at hT
  have hc := (hT.comp (tateP1Atlas.chart j x) hlin).const_mul (chartSigma i.2)
  rw [tateP1_transition_eq]
  rw [show (fun w => chartSigma i.2 * transition p1Chart j.1 i.1 ((chartSigma j.2)⁻¹ * w)) =
    (fun y => chartSigma i.2 * (transition p1Chart j.1 i.1 ∘ HMul.hMul (chartSigma j.2)⁻¹) y)
    from rfl, hc.deriv, hs]
  field_simp

/-! ### The spin data -/

/-- `change (s,k) (s',k') = (c k / c k') · p1SpinChange s s'`. -/
def tateP1SpinChange (i j : Bool × Bool) (x : ProjLine) : ℂ :=
  chartRoot i.2 / chartRoot j.2 * p1SpinChange i.1 j.1 x

/-- The spin structure S = O(−1) of P¹ on the marked atlas. -/
def tateP1Spin : SpinAtlas tateP1Atlas :=
  spinAtlasOfContinuousSquare tateP1Atlas tateP1SpinChange
    (by
      intro i j
      have h := p1Spin.change_continuousOn i.1 j.1
      exact continuousOn_const.mul (h.mono fun y hy =>
        ⟨tateP1Chart_source_subset i hy.1, tateP1Chart_source_subset j hy.2⟩))
    (by
      intro i x hx
      simp only [tateP1SpinChange]
      rw [div_self (chartRoot_ne_zero _), one_mul]
      exact p1Spin.self i.1 x (tateP1Chart_source_subset i hx))
    (by
      intro i j k x hx
      have hc := p1Spin.comp i.1 j.1 k.1 x
        ⟨⟨tateP1Chart_source_subset i hx.1.1, tateP1Chart_source_subset j hx.1.2⟩,
          tateP1Chart_source_subset k hx.2⟩
      change p1SpinChange j.1 k.1 x * p1SpinChange i.1 j.1 x = p1SpinChange i.1 k.1 x at hc
      simp only [tateP1SpinChange]
      rw [← hc]
      have := chartRoot_ne_zero j.2
      field_simp)
    (by
      intro i j x hx
      have hsq := p1Spin.square i.1 j.1 x
        ⟨tateP1Chart_source_subset i hx.1, tateP1Chart_source_subset j hx.2⟩
      change p1SpinChange i.1 j.1 x ^ 2 = deriv (transition p1Chart j.1 i.1) (p1Chart j.1 x) at hsq
      rw [tateP1_deriv_transition i j hx, ← hsq, tateP1SpinChange, mul_pow, div_pow,
        chartRoot_sq, chartRoot_sq])

theorem tateP1Spin_change (i j : Bool × Bool) (x : ProjLine) :
    tateP1Spin.change i j x = chartRoot i.2 / chartRoot j.2 * p1SpinChange i.1 j.1 x := rfl

/-- From the reference chart `chartN` to `e₁`: `1/√2`. -/
theorem tateP1Spin_Nref_e1 (x : ProjLine) :
    tateP1Spin.change tateNref tateE1 x = 1 / (Real.sqrt 2 : ℂ) := by
  simp [tateP1Spin_change, chartRoot, p1SpinChange]

/-- From the reference chart `chartN` to `e₂`: `(1/√2) · I · z`. -/
theorem tateP1Spin_Nref_e2 (x : ProjLine) :
    tateP1Spin.change tateNref tateE2 x = 1 / (Real.sqrt 2 : ℂ) * (Complex.I * chartN x) := by
  simp [tateP1Spin_change, chartRoot, p1SpinChange]

end ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
