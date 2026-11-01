module

public import RequestProject.Jorgenson.Degeneration.PairZeroTorus
public import RequestProject.Jorgenson.Degeneration.IteratedPlumbingBase

/-!
# The marked flat torus with two reserved charts (base data of the (3,2) pair)

The (3,2) pair (`PairOnePair`) uses, as its genus-2 base, a fixed plumbing fibre
`Fiber (torusBase 1) τ★` of the marked flat torus of the (2,1) pair. Its two new marked disks
(second-level marked charts, `IteratedPlumbing.secondLevelCharts`) are *reserved* charts of the
torus, away from the old marked disks. This file supplies them.

* `chart4 b hb : Idx4 → OpenPartialHomeomorph FlatTorus ℂ`, `Idx4 = Idx ⊕ Bool`: the six charts
  of `torusBaseAtlas b hb` plus two reserved charts `z = (W − pₖ)/ε` around `p₃ = 1/2 + ib/4`,
  `p₄ = 1 + ib/4`; every chart satisfies `(chart4 i).symm z = proj (flat4 i z)`, `flat4 i`
  affine (`chart4_symm`);
* `torusAtlas4 b hb : FiniteHolAtlas FlatTorus` (holomorphic transitions `transition4_mem`,
  derivative `transition4_deriv`), with `torusAtlas4_mem`: every chart is in the maximal atlas of
  `torusChartedSpace b hb` (the complex structure of the (2,1) pair);
* `torusReserved b hb : IteratedPlumbing.ReservedCharts (torusBase b hb) (torusAtlas4 b hb)`:
  the reserved pair, with domains disjoint from the old marked domains (an `Im`-argument);
* `torusBaseMetric_atlas4`: the flat background metric `torusBaseMetric` has weight `|scale i|²`
  in every chart of `torusAtlas4`, in particular `ε²` on the reserved charts; hence
  `torusReserved_matched : MatchedMarkedDisks (reserved) (torusBase)` for the same metric
  (`hm` of `IteratedPlumbing.closurePair`);
* `torusSpin4 b hb ε δ : SpinAtlas (torusAtlas4 b hb)`: the flat spin line of the character
  `(ε, δ)`, as `torusMarkedSpin` (factor `√sⱼ/√sᵢ · exp(πi(εΔx + δΔy))`).
-/

@[expose] public noncomputable section

open Set Topology Filter Complex
open scoped ContDiff Manifold
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Degeneration.FayBaseTate
open ArithCoh.Jorgenson.Degeneration.PairZero

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairOne

variable (b : ℝ) (hb : 0 < b)

/-! ### The reserved points and charts -/

/-- The two reserved points. -/
def pt₃ : ℂ := 1 / 2 + ((b / 4 : ℝ) : ℂ) * I
def pt₄ : ℂ := 1 + ((b / 4 : ℝ) : ℂ) * I

@[simp] theorem pt₃_re : (pt₃ b).re = 1 / 2 := by simp [pt₃]
@[simp] theorem pt₃_im : (pt₃ b).im = b / 4 := by simp [pt₃]
@[simp] theorem pt₄_re : (pt₄ b).re = 1 := by simp [pt₄]
@[simp] theorem pt₄_im : (pt₄ b).im = b / 4 := by simp [pt₄]

/-- Chart indices: the six charts of `torusBaseAtlas` and two reserved charts. -/
abbrev Idx4 : Type := Idx ⊕ Bool

abbrev reservedFirst : Idx4 := .inr false
abbrev reservedSecond : Idx4 := .inr true

def chart4 : Idx4 → OpenPartialHomeomorph FlatTorus ℂ
  | .inl i => baseChart b hb i
  | .inr false => markedChart b hb (false, false) (pt₃ b)
  | .inr true => markedChart b hb (true, false) (pt₄ b)

def shift4 : Idx4 → ℂ
  | .inl i => chartShift b i
  | .inr false => pt₃ b
  | .inr true => pt₄ b

def scale4 : Idx4 → ℂ
  | .inl i => chartScale b i
  | .inr _ => eps b

def flat4 (i : Idx4) (z : ℂ) : ℂ := shift4 b i + scale4 b i * z

include hb in
theorem scale4_ne_zero (i : Idx4) : scale4 b i ≠ 0 := by
  rcases i with i | (_ | _)
  · exact chartScale_ne_zero b hb i
  · exact eps_ne_zero b hb
  · exact eps_ne_zero b hb

theorem chart4_symm (i : Idx4) (z : ℂ) : (chart4 b hb i).symm z = proj b hb (flat4 b i z) := by
  rcases i with i | (_ | _)
  · exact baseChart_symm b hb i z
  · exact markedChart_symm_apply b hb _ _ _
  · exact markedChart_symm_apply b hb _ _ _

theorem continuous_flat4 (i : Idx4) : Continuous (flat4 b i) := by unfold flat4; fun_prop

theorem proj_flat4_chart (i : Idx4) {P : FlatTorus} (hP : P ∈ (chart4 b hb i).source) :
    proj b hb (flat4 b i (chart4 b hb i P)) = P := by
  rw [← chart4_symm]; exact (chart4 b hb i).left_inv hP

theorem transition4_proj (i j : Idx4) {z : ℂ} (hz : z ∈ (transition (chart4 b hb) i j).source) :
    proj b hb (flat4 b j (transition (chart4 b hb) i j z)) = proj b hb (flat4 b i z) := by
  have hz2 : (chart4 b hb i).symm z ∈ (chart4 b hb j).source := hz.2
  change proj b hb (flat4 b j (chart4 b hb j ((chart4 b hb i).symm z))) = _
  rw [proj_flat4_chart b hb j hz2, chart4_symm]

theorem transition4_sub_mem (i j : Idx4) {z : ℂ}
    (hz : z ∈ (transition (chart4 b hb) i j).source) :
    flat4 b j (transition (chart4 b hb) i j z) - flat4 b i z ∈ (lat b hb).lattice :=
  (proj_eq_proj_iff b hb).mp (transition4_proj b hb i j hz).symm

theorem transition4_locally (i j : Idx4) {z : ℂ}
    (hz : z ∈ (transition (chart4 b hb) i j).source) :
    (transition (chart4 b hb) i j : ℂ → ℂ) =ᶠ[𝓝 z] fun w =>
      (flat4 b i w + (flat4 b j (transition (chart4 b hb) i j z) - flat4 b i z) -
        shift4 b j) / scale4 b j := by
  set T := transition (chart4 b hb) i j
  have hopen : T.source ∈ 𝓝 z := T.open_source.mem_nhds hz
  have hcont : ContinuousAt (fun w => flat4 b j (T w) - flat4 b i w) z :=
    ((continuous_flat4 b j).continuousAt.comp (T.continuousAt hz)).sub
      (continuous_flat4 b i).continuousAt
  have hl := eventually_const_of_lat b hb hcont (by
    filter_upwards [hopen] with w hw
    exact transition4_sub_mem b hb i j hw)
  filter_upwards [hl] with w hw
  have hs := scale4_ne_zero b hb j
  rw [← hw]
  unfold flat4
  field_simp
  ring

theorem transition4_contDiffOn (i j : Idx4) :
    ContDiffOn ℂ ⊤ (transition (chart4 b hb) i j) (transition (chart4 b hb) i j).source := by
  intro z hz
  have h := transition4_locally b hb i j hz
  refine ContDiffAt.contDiffWithinAt ?_
  refine ContDiffAt.congr_of_eventuallyEq ?_ h
  unfold flat4
  fun_prop

theorem transition4_symm (i j : Idx4) :
    (transition (chart4 b hb) i j).symm = transition (chart4 b hb) j i := by
  unfold transition
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]

theorem transition4_mem (i j : Idx4) : transition (chart4 b hb) i j ∈ complexGroupoid := by
  apply ArithCoh.Archimedean.AtlasPort.PaperJ.P1.mem_complexGroupoid_of
  · exact (transition4_contDiffOn b hb i j).of_le le_top
  · rw [transition4_symm, ← transition4_symm b hb j i, OpenPartialHomeomorph.symm_target]
    exact (transition4_contDiffOn b hb j i).of_le le_top

theorem transition4_deriv (i j : Idx4) {z : ℂ}
    (hz : z ∈ (transition (chart4 b hb) i j).source) :
    deriv (transition (chart4 b hb) i j) z = scale4 b i / scale4 b j := by
  rw [(transition4_locally b hb i j hz).deriv_eq]
  have hs := scale4_ne_zero b hb j
  unfold flat4
  have : HasDerivAt (fun w => (shift4 b i + scale4 b i * w +
      (flat4 b j (transition (chart4 b hb) i j z) - flat4 b i z) - shift4 b j) /
        scale4 b j) (scale4 b i / scale4 b j) z := by
    have := ((((hasDerivAt_id z).const_mul (scale4 b i)).const_add (shift4 b i)).add_const
      (flat4 b j (transition (chart4 b hb) i j z) - flat4 b i z)).sub_const (shift4 b j)
    simpa using this.div_const (scale4 b j)
  exact this.deriv

/-- **The marked flat torus with two reserved charts** as a finite holomorphic atlas. -/
def torusAtlas4 : FiniteHolAtlas FlatTorus where
  ι := Idx4
  fintype := inferInstance
  chart := chart4 b hb
  cover p := by
    obtain ⟨k, hk⟩ := (torusBaseAtlas b hb).cover p
    exact ⟨.inl k, hk⟩
  holo := transition4_mem b hb

theorem torusAtlas4_chart_inl (i : Idx) :
    (torusAtlas4 b hb).chart (.inl i) = (torusBaseAtlas b hb).chart i := rfl

/-- Every chart of `torusAtlas4` is in the maximal atlas of the complex structure of the pair. -/
theorem torusAtlas4_mem (i : Idx4) :
    letI := torusChartedSpace b hb
    (torusAtlas4 b hb).chart i ∈ complexGroupoid.maximalAtlas FlatTorus := by
  letI := torusChartedSpace b hb
  rw [mem_maximalAtlas_iff]
  rintro _ ⟨j, rfl⟩
  exact ⟨transition4_mem b hb i (.inl j), transition4_mem b hb (.inl j) i⟩

/-! ### The reserved base charts -/

theorem ball_third :
    Metric.ball (pt₃ b) (2 * eps b) ⊆ (torusChart 0 b hb (false, false)).target := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h1 := (Complex.abs_re_le_norm (z - pt₃ b)).trans_lt hz
  have h2 := (Complex.abs_im_le_norm (z - pt₃ b)).trans_lt hz
  simp only [sub_re, sub_im, pt₃_re, pt₃_im] at h1 h2
  have he := eps_le_one b
  have he' := eps_le_b b
  rw [abs_lt] at h1 h2
  rw [mem_torusChart_target]
  simp only [offset]
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ hb]; linarith
  · rw [div_lt_iff₀ hb]; linarith

theorem ball_fourth :
    Metric.ball (pt₄ b) (2 * eps b) ⊆ (torusChart 0 b hb (true, false)).target := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h1 := (Complex.abs_re_le_norm (z - pt₄ b)).trans_lt hz
  have h2 := (Complex.abs_im_le_norm (z - pt₄ b)).trans_lt hz
  simp only [sub_re, sub_im, pt₄_re, pt₄_im] at h1 h2
  have he := eps_le_one b
  have he' := eps_le_b b
  rw [abs_lt] at h1 h2
  rw [mem_torusChart_target]
  simp only [offset]
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ hb]; linarith
  · rw [div_lt_iff₀ hb]; linarith

/-- Two marked-chart domains around points whose real parts differ by `1/2` are disjoint. -/
theorem markedChart_disjoint_re {k k' : Bool × Bool} {p p' : ℂ}
    (hre : p'.re - p.re = 1 / 2) :
    Disjoint (markedChart b hb k p).source (markedChart b hb k' p').source := by
  rw [Set.disjoint_left]
  intro P h1 h2
  obtain ⟨hs1, hb1⟩ := markedChart_source b hb h1
  obtain ⟨hs2, hb2⟩ := markedChart_source b hb h2
  have e1 : proj b hb (torusChart 0 b hb k P) = P := by
    rw [← torusChart_symm_eq_proj b hb k]; exact (torusChart 0 b hb _).left_inv hs1
  have e2 : proj b hb (torusChart 0 b hb k' P) = P := by
    rw [← torusChart_symm_eq_proj b hb k']; exact (torusChart 0 b hb _).left_inv hs2
  have hl := (proj_eq_proj_iff b hb).mp (e1.trans e2.symm)
  obtain ⟨m, n, hm, -⟩ := lat_re_im b hb hl
  rw [Metric.mem_ball, dist_eq_norm] at hb1 hb2
  have r1 := (Complex.abs_re_le_norm _).trans_lt hb1
  have r2 := (Complex.abs_re_le_norm _).trans_lt hb2
  simp only [sub_re] at r1 r2 hm
  rw [abs_lt] at r1 r2
  have he := eps_le_one b
  have hm1 : (m : ℝ) < 1 := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have : (0 : ℤ) < m := by exact_mod_cast hm0
  have : m < (1 : ℤ) := by exact_mod_cast hm1
  omega

/-- Two marked-chart domains around points whose imaginary parts differ by `b/2` are disjoint. -/
theorem markedChart_disjoint_im {k k' : Bool × Bool} {p p' : ℂ}
    (him : p'.im - p.im = b / 2) :
    Disjoint (markedChart b hb k p).source (markedChart b hb k' p').source := by
  rw [Set.disjoint_left]
  intro P h1 h2
  obtain ⟨hs1, hb1⟩ := markedChart_source b hb h1
  obtain ⟨hs2, hb2⟩ := markedChart_source b hb h2
  have e1 : proj b hb (torusChart 0 b hb k P) = P := by
    rw [← torusChart_symm_eq_proj b hb k]; exact (torusChart 0 b hb _).left_inv hs1
  have e2 : proj b hb (torusChart 0 b hb k' P) = P := by
    rw [← torusChart_symm_eq_proj b hb k']; exact (torusChart 0 b hb _).left_inv hs2
  have hl := (proj_eq_proj_iff b hb).mp (e1.trans e2.symm)
  obtain ⟨m, n, -, hn⟩ := lat_re_im b hb hl
  rw [Metric.mem_ball, dist_eq_norm] at hb1 hb2
  have r1 := (Complex.abs_im_le_norm _).trans_lt hb1
  have r2 := (Complex.abs_im_le_norm _).trans_lt hb2
  simp only [sub_im] at r1 r2 hn
  rw [abs_lt] at r1 r2
  have he := eps_le_b b
  have hn1 : ((n : ℝ) - 1 / 4) * b > 0 := by nlinarith
  have hn2 : (3 / 4 - (n : ℝ)) * b > 0 := by nlinarith
  have hn1' : (1 / 4 : ℝ) < n := by
    by_contra h; push_neg at h; nlinarith
  have hn2' : (n : ℝ) < 3 / 4 := by
    by_contra h; push_neg at h; nlinarith
  have h0 : (0 : ℤ) < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have h1 : n < (1 : ℤ) := by
    have : (n : ℝ) < 1 := by linarith
    exact_mod_cast this
  omega

/-- **The reserved marked pair** of the torus. -/
def torusReservedBase : BaseCharts FlatTorus where
  first := chart4 b hb reservedFirst
  second := chart4 b hb reservedSecond
  first_disk := closedBall_one_subset b hb (ball_third b hb)
  second_disk := closedBall_one_subset b hb (ball_fourth b hb)
  disjoint := markedChart_disjoint_re b hb (by simp; norm_num)

/-- **Reserved charts** of the marked torus in `torusAtlas4`, disjoint from the old marked disks. -/
def torusReserved :
    IteratedPlumbing.ReservedCharts (torusBase b hb) (torusAtlas4 b hb) where
  R := torusReservedBase b hb
  r₁ := reservedFirst
  r₂ := reservedSecond
  hr₁ := rfl
  hr₂ := rfl
  first_first := markedChart_disjoint_im b hb (by simp; ring)
  first_second := markedChart_disjoint_im b hb (by simp; ring)
  second_first := markedChart_disjoint_im b hb (by simp; ring)
  second_second := markedChart_disjoint_im b hb (by simp; ring)

/-- The old marked charts of the torus are the charts `inl markedFirst`, `inl markedSecond`. -/
theorem torusAtlas4_he₁ : (torusAtlas4 b hb).chart (.inl markedFirst) = (torusBase b hb).first :=
  rfl

theorem torusAtlas4_he₂ : (torusAtlas4 b hb).chart (.inl markedSecond) = (torusBase b hb).second :=
  rfl

/-! ### The flat background metric on the extended atlas -/

/-- In every chart of `torusAtlas4` the flat background metric has weight `|scale i|²`. -/
theorem torusBaseMetric_atlas4 (i : Idx4) {u : ℂ} (hu : u ∈ ((torusAtlas4 b hb).chart i).target) :
    letI := torusChartedSpace b hb
    (torusBaseMetric b hb).weight ⟨(torusAtlas4 b hb).chart i, torusAtlas4_mem b hb i⟩ u =
      Complex.normSq (scale4 b i) := by
  letI := torusChartedSpace b hb
  have hsrc : ((torusAtlas4 b hb).chart i).symm u ∈ ((torusAtlas4 b hb).chart i).source :=
    ((torusAtlas4 b hb).chart i).map_target hu
  obtain ⟨j, hj⟩ := (torusBaseAtlas b hb).cover (((torusAtlas4 b hb).chart i).symm u)
  change (torusMarkedFlat b hb).readWeight (baseMetricChart (X := FlatTorus))
    ⟨(torusAtlas4 b hb).chart i, torusAtlas4_mem b hb i⟩ u = _
  rw [AtlasMetric.readWeight_eq (torusMarkedFlat b hb) (baseMetricChart (X := FlatTorus))
    (torus_union_holo b hb) ⟨(torusAtlas4 b hb).chart i, torusAtlas4_mem b hb i⟩ hu j hj]
  have hz : u ∈ (transition (chart4 b hb) i (.inl j)).source := ⟨hu, hj⟩
  have hd : deriv (transition (Sum.elim (torusBaseAtlas b hb).chart
      (baseMetricChart (X := FlatTorus)))
      (.inr ⟨(torusAtlas4 b hb).chart i, torusAtlas4_mem b hb i⟩) (.inl j)) u =
      scale4 b i / chartScale b j :=
    transition4_deriv b hb i (.inl j) hz
  rw [hd]
  change Complex.normSq (scale4 b i / chartScale b j) * Complex.normSq (chartScale b j) = _
  rw [map_div₀]
  have := (normSq_chartScale_pos b hb j).ne'
  field_simp

/-- On the reserved charts the background weight is the constant `ε²`. -/
theorem torusBaseMetric_reserved (i : Idx4) (hi : i = reservedFirst ∨ i = reservedSecond)
    {u : ℂ} (hu : u ∈ ((torusAtlas4 b hb).chart i).target) :
    letI := torusChartedSpace b hb
    (torusBaseMetric b hb).weight ⟨(torusAtlas4 b hb).chart i, torusAtlas4_mem b hb i⟩ u =
      Complex.normSq (eps b : ℂ) := by
  rw [torusBaseMetric_atlas4 b hb i hu]
  rcases hi with rfl | rfl <;> rfl

/-- **Matched reserved disks**: the flat metric is `ε²` on the reserved disks and on the old
marked disks (the `hm` input of the second-level matched-disk lemmas). -/
theorem torusReserved_matched :
    letI := torusChartedSpace b hb
    CitedInputs.MatchedMarkedDisks (torusReserved b hb).R
      ((torusReserved b hb).first_mem (torusAtlas4_mem b hb))
      ((torusReserved b hb).second_mem (torusAtlas4_mem b hb)) (torusBaseMetric b hb)
      (torusBase b hb) (torusBaseAtlas_mem b hb markedFirst)
      (torusBaseAtlas_mem b hb markedSecond) (torusBaseMetric b hb) := by
  letI := torusChartedSpace b hb
  intro z hz
  exact ⟨(torusBaseMetric_reserved b hb reservedFirst (Or.inl rfl)
      ((torusReservedBase b hb).first_disk hz)).trans
      (torusBaseMetric_first b hb ((torusBase b hb).first_disk hz)).symm,
    (torusBaseMetric_reserved b hb reservedSecond (Or.inr rfl)
      ((torusReservedBase b hb).second_disk hz)).trans
      (torusBaseMetric_second b hb ((torusBase b hb).second_disk hz)).symm⟩

/-! ### Spin structures on the extended atlas -/

/-- The flat chart containing chart `i`. -/
def flatIdx4 : Idx4 → Bool × Bool
  | .inl i => flatIdx i
  | .inr false => (false, false)
  | .inr true => (true, false)

theorem source_subset_flat4 (i : Idx4) :
    ((torusAtlas4 b hb).chart i).source ⊆ (torusChart 0 b hb (flatIdx4 i)).source := by
  rcases i with i | (_ | _)
  · exact source_subset_flat b hb i
  · intro P hP; exact (markedChart_source b hb hP).1
  · intro P hP; exact (markedChart_source b hb hP).1

/-- `√(scale i)`. -/
def chartRoot4 : Idx4 → ℂ
  | .inl i => chartRootT b i
  | .inr _ => (Real.sqrt (eps b) : ℂ)

include hb in
theorem chartRoot4_sq (i : Idx4) : chartRoot4 b i ^ 2 = scale4 b i := by
  rcases i with i | (_ | _)
  · exact chartRootT_sq b hb i
  · simp only [chartRoot4, scale4]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (eps_pos b hb).le]
  · simp only [chartRoot4, scale4]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (eps_pos b hb).le]

include hb in
theorem chartRoot4_ne_zero (i : Idx4) : chartRoot4 b i ≠ 0 := by
  intro h
  have := chartRoot4_sq b hb i
  rw [h, zero_pow two_ne_zero] at this
  exact scale4_ne_zero b hb i this.symm

/-- The spin transition functions of the character `(ε, δ)` on `torusAtlas4`. -/
def torusSpin4Change (ε δ : Bool) (i j : Idx4) (p : FlatTorus) : ℂ :=
  chartRoot4 b j / chartRoot4 b i * charExp ε δ (lift (flatIdx4 j) p - lift (flatIdx4 i) p)

/-- **The flat spin structure of the character `(ε, δ)` on `torusAtlas4`.** -/
def torusSpin4 (ε δ : Bool) : SpinAtlas (torusAtlas4 b hb) :=
  spinAtlasOfContinuousSquare (torusAtlas4 b hb) (torusSpin4Change b ε δ)
    (by
      intro i j
      have hsub : ((torusAtlas4 b hb).chart i).source ∩ ((torusAtlas4 b hb).chart j).source ⊆
          (torusChart 0 b hb (flatIdx4 i)).source ∩ (torusChart 0 b hb (flatIdx4 j)).source :=
        fun p hp => ⟨source_subset_flat4 b hb i hp.1, source_subset_flat4 b hb j hp.2⟩
      have h : ContinuousOn (fun p => lift (flatIdx4 j) p - lift (flatIdx4 i) p)
          ((torusChart 0 b hb (flatIdx4 i)).source ∩ (torusChart 0 b hb (flatIdx4 j)).source) :=
        ((lift_continuousOn 0 b hb (flatIdx4 j)).mono fun _ hp => hp.2).sub
          ((lift_continuousOn 0 b hb (flatIdx4 i)).mono fun _ hp => hp.1)
      have h2 : ContinuousOn (fun p => ((bit ε * (lift (flatIdx4 j) p - lift (flatIdx4 i) p).1 +
          bit δ * (lift (flatIdx4 j) p - lift (flatIdx4 i) p).2 : ℝ) : ℂ))
          ((torusChart 0 b hb (flatIdx4 i)).source ∩ (torusChart 0 b hb (flatIdx4 j)).source) :=
        Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.mul (continuous_fst.comp_continuousOn h)).add
            (continuousOn_const.mul (continuous_snd.comp_continuousOn h)))
      exact (continuousOn_const.mul
        (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul h2))).mono hsub)
    (by
      intro i p _
      simp only [torusSpin4Change, sub_self]
      rw [div_self (chartRoot4_ne_zero b hb i), one_mul]
      simp [charExp])
    (by
      intro i j k p _
      simp only [torusSpin4Change]
      have hj := chartRoot4_ne_zero b hb j
      have hi := chartRoot4_ne_zero b hb i
      rw [show chartRoot4 b k / chartRoot4 b j *
            charExp ε δ (lift (flatIdx4 k) p - lift (flatIdx4 j) p) *
          (chartRoot4 b j / chartRoot4 b i *
            charExp ε δ (lift (flatIdx4 j) p - lift (flatIdx4 i) p)) =
          chartRoot4 b k / chartRoot4 b i *
            (charExp ε δ (lift (flatIdx4 k) p - lift (flatIdx4 j) p) *
            charExp ε δ (lift (flatIdx4 j) p - lift (flatIdx4 i) p)) by field_simp]
      rw [charExp_mul]
      congr 2
      abel)
    (by
      intro i j p hp
      have hi := source_subset_flat4 b hb i hp.1
      have hj := source_subset_flat4 b hb j hp.2
      obtain ⟨m, n, h⟩ := lift_sub_int 0 b hb hi hj
      have hz : (torusAtlas4 b hb).chart j p ∈
          (transition (torusAtlas4 b hb).chart j i).source := by
        refine ⟨((torusAtlas4 b hb).chart j).map_source hp.2, ?_⟩
        change ((torusAtlas4 b hb).chart j).symm (((torusAtlas4 b hb).chart j) p) ∈
          ((torusAtlas4 b hb).chart i).source
        rw [((torusAtlas4 b hb).chart j).left_inv hp.2]
        exact hp.1
      change (chartRoot4 b j / chartRoot4 b i *
          charExp ε δ (lift (flatIdx4 j) p - lift (flatIdx4 i) p)) ^ 2 = _
      rw [mul_pow, h, charExp_sq_int, mul_one, div_pow, chartRoot4_sq b hb,
        chartRoot4_sq b hb]
      exact (transition4_deriv b hb j i hz).symm)

end ArithCoh.Jorgenson.Degeneration.PairOne
