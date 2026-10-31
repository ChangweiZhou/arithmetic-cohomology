module

public import RequestProject.Jorgenson.Degeneration.PairOneTorusAtlas

/-!
# The marked flat torus with `d` reserved chart pairs (bottom of the plumbing tower)

Generalizes `PairOneTorusAtlas` (one reserved pair) to `d` reserved pairs. On the rectangular
flat torus `ℂ / (ℤ + ib ℤ)` with `d + 2 ≤ b` (so `ε = eps b = 1/16`), the reserved pair `k < d`
consists of the marked charts `z = (W − p)/ε` around

  `p(k, false) = 1/2 + i (b/4 + k/4)`,  `p(k, true) = 1 + i (b/4 + k/4)`.

Different heights differ by at least `1/4 ≥ 4ε` modulo `b`, and all heights differ from the old
marked height `3b/4` by at least `1/4` modulo `b`, so all `2d + 2` marked domains are pairwise
disjoint.

* `chartR b hb d : IdxR d → OpenPartialHomeomorph FlatTorus ℂ`, `IdxR d = Idx ⊕ (Fin d × Bool)`;
  every chart satisfies `(chartR i).symm z = proj (flatR i z)` with `flatR i` affine;
* `torusAtlasR b hb d : FiniteHolAtlas FlatTorus`, `torusAtlasR_mem`;
* `torusReservedR b hb d hbd k : ReservedCharts (torusBase b hb) (torusAtlasR b hb d)`, with
  `torusReservedR_pairwise` (pairwise disjoint domains) and `torusReservedR_matched`
  (the flat metric is `ε²` on all reserved and old marked disks);
* `torusSpinR b hb d ε δ : SpinAtlas (torusAtlasR b hb d)`.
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
open ArithCoh.Jorgenson.Degeneration.PairOne

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairTower

variable (b : ℝ) (hb : 0 < b) (d : ℕ)

/-! ### The reserved points and charts -/

/-- The height of the `k`-th reserved pair. -/
def rht (k : Fin d) : ℝ := b / 4 + (k : ℝ) / 4

/-- The reserved points: `p(k, false) = 1/2 + i h_k`, `p(k, true) = 1 + i h_k`. -/
def rpt (k : Fin d) (s : Bool) : ℂ := ((if s then 1 else 1 / 2 : ℝ) : ℂ) + ((rht b d k : ℝ) : ℂ) * I

@[simp] theorem rpt_re (k : Fin d) (s : Bool) :
    (rpt b d k s).re = if s then 1 else 1 / 2 := by simp [rpt]

@[simp] theorem rpt_im (k : Fin d) (s : Bool) : (rpt b d k s).im = rht b d k := by simp [rpt]

/-- Chart indices: the six charts of `torusBaseAtlas` and `2d` reserved charts. -/
abbrev IdxR : Type := Idx ⊕ (Fin d × Bool)

def chartR : IdxR d → OpenPartialHomeomorph FlatTorus ℂ
  | .inl i => baseChart b hb i
  | .inr (k, s) => markedChart b hb (s, false) (rpt b d k s)

def shiftR : IdxR d → ℂ
  | .inl i => chartShift b i
  | .inr (k, s) => rpt b d k s

def scaleR : IdxR d → ℂ
  | .inl i => chartScale b i
  | .inr _ => eps b

def flatR (i : IdxR d) (z : ℂ) : ℂ := shiftR b d i + scaleR b d i * z

include hb in
theorem scaleR_ne_zero (i : IdxR d) : scaleR b d i ≠ 0 := by
  rcases i with i | ⟨k, s⟩
  · exact chartScale_ne_zero b hb i
  · exact eps_ne_zero b hb

theorem chartR_symm (i : IdxR d) (z : ℂ) :
    (chartR b hb d i).symm z = proj b hb (flatR b d i z) := by
  rcases i with i | ⟨k, s⟩
  · exact baseChart_symm b hb i z
  · exact markedChart_symm_apply b hb _ _ _

theorem continuous_flatR (i : IdxR d) : Continuous (flatR b d i) := by unfold flatR; fun_prop

theorem proj_flatR_chart (i : IdxR d) {P : FlatTorus} (hP : P ∈ (chartR b hb d i).source) :
    proj b hb (flatR b d i (chartR b hb d i P)) = P := by
  rw [← chartR_symm]; exact (chartR b hb d i).left_inv hP

theorem transitionR_proj (i j : IdxR d) {z : ℂ}
    (hz : z ∈ (transition (chartR b hb d) i j).source) :
    proj b hb (flatR b d j (transition (chartR b hb d) i j z)) = proj b hb (flatR b d i z) := by
  have hz2 : (chartR b hb d i).symm z ∈ (chartR b hb d j).source := hz.2
  change proj b hb (flatR b d j (chartR b hb d j ((chartR b hb d i).symm z))) = _
  rw [proj_flatR_chart b hb d j hz2, chartR_symm]

theorem transitionR_sub_mem (i j : IdxR d) {z : ℂ}
    (hz : z ∈ (transition (chartR b hb d) i j).source) :
    flatR b d j (transition (chartR b hb d) i j z) - flatR b d i z ∈ (lat b hb).lattice :=
  (proj_eq_proj_iff b hb).mp (transitionR_proj b hb d i j hz).symm

theorem transitionR_locally (i j : IdxR d) {z : ℂ}
    (hz : z ∈ (transition (chartR b hb d) i j).source) :
    (transition (chartR b hb d) i j : ℂ → ℂ) =ᶠ[𝓝 z] fun w =>
      (flatR b d i w + (flatR b d j (transition (chartR b hb d) i j z) - flatR b d i z) -
        shiftR b d j) / scaleR b d j := by
  set T := transition (chartR b hb d) i j
  have hopen : T.source ∈ 𝓝 z := T.open_source.mem_nhds hz
  have hcont : ContinuousAt (fun w => flatR b d j (T w) - flatR b d i w) z :=
    ((continuous_flatR b d j).continuousAt.comp (T.continuousAt hz)).sub
      (continuous_flatR b d i).continuousAt
  have hl := eventually_const_of_lat b hb hcont (by
    filter_upwards [hopen] with w hw
    exact transitionR_sub_mem b hb d i j hw)
  filter_upwards [hl] with w hw
  have hs := scaleR_ne_zero b hb d j
  rw [← hw]
  unfold flatR
  field_simp
  ring

theorem transitionR_contDiffOn (i j : IdxR d) :
    ContDiffOn ℂ ⊤ (transition (chartR b hb d) i j) (transition (chartR b hb d) i j).source := by
  intro z hz
  have h := transitionR_locally b hb d i j hz
  refine ContDiffAt.contDiffWithinAt ?_
  refine ContDiffAt.congr_of_eventuallyEq ?_ h
  unfold flatR
  fun_prop

theorem transitionR_symm (i j : IdxR d) :
    (transition (chartR b hb d) i j).symm = transition (chartR b hb d) j i := by
  unfold transition
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]

theorem transitionR_mem (i j : IdxR d) : transition (chartR b hb d) i j ∈ complexGroupoid := by
  apply ArithCoh.Archimedean.AtlasPort.PaperJ.P1.mem_complexGroupoid_of
  · exact (transitionR_contDiffOn b hb d i j).of_le le_top
  · rw [transitionR_symm, ← transitionR_symm b hb d j i, OpenPartialHomeomorph.symm_target]
    exact (transitionR_contDiffOn b hb d j i).of_le le_top

theorem transitionR_deriv (i j : IdxR d) {z : ℂ}
    (hz : z ∈ (transition (chartR b hb d) i j).source) :
    deriv (transition (chartR b hb d) i j) z = scaleR b d i / scaleR b d j := by
  rw [(transitionR_locally b hb d i j hz).deriv_eq]
  have hs := scaleR_ne_zero b hb d j
  unfold flatR
  have : HasDerivAt (fun w => (shiftR b d i + scaleR b d i * w +
      (flatR b d j (transition (chartR b hb d) i j z) - flatR b d i z) - shiftR b d j) /
        scaleR b d j) (scaleR b d i / scaleR b d j) z := by
    have := ((((hasDerivAt_id z).const_mul (scaleR b d i)).const_add (shiftR b d i)).add_const
      (flatR b d j (transition (chartR b hb d) i j z) - flatR b d i z)).sub_const (shiftR b d j)
    simpa using this.div_const (scaleR b d j)
  exact this.deriv

/-- **The marked flat torus with `d` reserved pairs** as a finite holomorphic atlas. -/
def torusAtlasR : FiniteHolAtlas FlatTorus where
  ι := IdxR d
  fintype := inferInstance
  chart := chartR b hb d
  cover p := by
    obtain ⟨k, hk⟩ := (torusBaseAtlas b hb).cover p
    exact ⟨.inl k, hk⟩
  holo := transitionR_mem b hb d

theorem torusAtlasR_chart_inl (i : Idx) :
    (torusAtlasR b hb d).chart (.inl i) = (torusBaseAtlas b hb).chart i := rfl

/-- Every chart of `torusAtlasR` is in the maximal atlas of `torusChartedSpace b hb`. -/
theorem torusAtlasR_mem (i : IdxR d) :
    letI := torusChartedSpace b hb
    (torusAtlasR b hb d).chart i ∈ complexGroupoid.maximalAtlas FlatTorus := by
  letI := torusChartedSpace b hb
  rw [mem_maximalAtlas_iff]
  rintro _ ⟨j, rfl⟩
  exact ⟨transitionR_mem b hb d i (.inl j), transitionR_mem b hb d (.inl j) i⟩

theorem torusAtlasR_he₁ :
    (torusAtlasR b hb d).chart (.inl markedFirst) = (torusBase b hb).first := rfl

theorem torusAtlasR_he₂ :
    (torusAtlasR b hb d).chart (.inl markedSecond) = (torusBase b hb).second := rfl

/-! ### Geometry of the reserved points -/

variable {d}

theorem rht_lower (k : Fin d) : b / 4 ≤ rht b d k := by
  unfold rht; have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith

theorem rht_upper (hbd : (d : ℝ) + 2 ≤ b) (k : Fin d) : rht b d k ≤ b / 2 - 3 / 4 := by
  unfold rht
  have : (k : ℝ) + 1 ≤ d := by exact_mod_cast k.isLt
  linarith

theorem ball_reserved (hbd : (d : ℝ) + 2 ≤ b) (k : Fin d) (s : Bool) :
    Metric.ball (rpt b d k s) (2 * eps b) ⊆ (torusChart 0 b hb (s, false)).target := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h1 := (Complex.abs_re_le_norm (z - rpt b d k s)).trans_lt hz
  have h2 := (Complex.abs_im_le_norm (z - rpt b d k s)).trans_lt hz
  simp only [sub_re, sub_im, rpt_re, rpt_im] at h1 h2
  have he := eps_le_one b
  have hl := rht_lower b k
  have hu := rht_upper b hbd k
  rw [abs_lt] at h1 h2
  rw [mem_torusChart_target]
  have hb2 : (2 : ℝ) ≤ b := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith
  cases s
  · simp only [offset, Bool.false_eq_true, if_false] at h1 ⊢
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [lt_div_iff₀ hb]; linarith
    · rw [div_lt_iff₀ hb]; linarith
  · simp only [offset, if_true] at h1 ⊢
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [lt_div_iff₀ hb]; linarith
    · rw [div_lt_iff₀ hb]; linarith

/-- Two marked-chart domains around points whose heights differ, modulo `b`, by at least `4ε`
are disjoint. -/
theorem markedChart_disjoint_im_sep {k k' : Bool × Bool} {p p' : ℂ}
    (hsep : ∀ n : ℤ, 4 * eps b ≤ |p'.im - p.im - n * b|) :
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
  have h := hsep n
  rw [abs_lt] at r1 r2
  have : |p'.im - p.im - n * b| < 4 * eps b := by
    rw [abs_lt]; constructor <;> linarith
  linarith

theorem four_eps_le {x : ℝ} (h : 1 / 4 ≤ |x|) : 4 * eps b ≤ |x| := by
  have := eps_le_one b; linarith

/-- Separation of two reserved heights. -/
theorem rht_sep (hbd : (d : ℝ) + 2 ≤ b) {k l : Fin d} (hkl : k ≠ l) (n : ℤ) :
    1 / 4 ≤ |rht b d l - rht b d k - n * b| := by
  unfold rht
  have hk : (k : ℝ) + 1 ≤ d := by exact_mod_cast k.isLt
  have hl : (l : ℝ) + 1 ≤ d := by exact_mod_cast l.isLt
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hb2 : (2 : ℝ) ≤ b := by linarith
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr hn
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  · have hne : (k : ℕ) ≠ (l : ℕ) := fun h => hkl (Fin.ext h)
    simp only [Int.cast_zero, zero_mul, sub_zero]
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_of_neg (by nlinarith)]; nlinarith

/-- Separation of a reserved height from the old marked height `3b/4`. -/
theorem rht_sep_old (hbd : (d : ℝ) + 2 ≤ b) (k : Fin d) (n : ℤ) :
    1 / 4 ≤ |3 * b / 4 - rht b d k - n * b| := by
  have hl := rht_lower b k
  have hu := rht_upper b hbd k
  have hb2 : (2 : ℝ) ≤ b := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr hn
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  · simp only [Int.cast_zero, zero_mul, sub_zero]
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_of_neg (by nlinarith)]; nlinarith

/-! ### The reserved base charts -/

/-- The `k`-th reserved marked pair. -/
def torusReservedBaseR (hbd : (d : ℝ) + 2 ≤ b) (k : Fin d) : BaseCharts FlatTorus where
  first := chartR b hb d (.inr (k, false))
  second := chartR b hb d (.inr (k, true))
  first_disk := closedBall_one_subset b hb (ball_reserved b hb hbd k false)
  second_disk := closedBall_one_subset b hb (ball_reserved b hb hbd k true)
  disjoint := markedChart_disjoint_re b hb (by simp; norm_num)

theorem old_disjoint (hbd : (d : ℝ) + 2 ≤ b) (k : Fin d) (s s' : Bool) :
    Disjoint (chartR b hb d (.inr (k, s))).source (baseChart b hb (.inr s')).source := by
  cases s' <;>
  · refine markedChart_disjoint_im_sep b hb (fun n => four_eps_le b ?_)
    simpa [pt₁, pt₂] using rht_sep_old b hbd k n

/-- **The `k`-th reserved charts** of the marked torus in `torusAtlasR`, disjoint from the old
marked disks. -/
def torusReservedR (hbd : (d : ℝ) + 2 ≤ b) (k : Fin d) :
    IteratedPlumbing.ReservedCharts (torusBase b hb) (torusAtlasR b hb d) where
  R := torusReservedBaseR b hb hbd k
  r₁ := .inr (k, false)
  r₂ := .inr (k, true)
  hr₁ := rfl
  hr₂ := rfl
  first_first := old_disjoint b hb hbd k false false
  first_second := old_disjoint b hb hbd k false true
  second_first := old_disjoint b hb hbd k true false
  second_second := old_disjoint b hb hbd k true true

theorem reserved_disjoint (hbd : (d : ℝ) + 2 ≤ b) {k l : Fin d} (hkl : k ≠ l) (s s' : Bool) :
    Disjoint (chartR b hb d (.inr (k, s))).source (chartR b hb d (.inr (l, s'))).source :=
  markedChart_disjoint_im_sep b hb (fun n => four_eps_le b (by
    simpa using rht_sep b hbd hkl n))

/-- Distinct reserved pairs have pairwise disjoint domains. -/
theorem torusReservedR_pairwise (hbd : (d : ℝ) + 2 ≤ b) {k l : Fin d} (hkl : k ≠ l) :
    Disjoint (torusReservedR b hb hbd k).R.first.source (torusReservedR b hb hbd l).R.first.source ∧
    Disjoint (torusReservedR b hb hbd k).R.first.source (torusReservedR b hb hbd l).R.second.source ∧
    Disjoint (torusReservedR b hb hbd k).R.second.source (torusReservedR b hb hbd l).R.first.source ∧
    Disjoint (torusReservedR b hb hbd k).R.second.source
      (torusReservedR b hb hbd l).R.second.source :=
  ⟨reserved_disjoint b hb hbd hkl false false, reserved_disjoint b hb hbd hkl false true,
    reserved_disjoint b hb hbd hkl true false, reserved_disjoint b hb hbd hkl true true⟩

/-! ### The flat background metric on the extended atlas -/

variable (d)

/-- In every chart of `torusAtlasR` the flat background metric has weight `|scale i|²`. -/
theorem torusBaseMetric_atlasR (i : IdxR d) {u : ℂ}
    (hu : u ∈ ((torusAtlasR b hb d).chart i).target) :
    letI := torusChartedSpace b hb
    (torusBaseMetric b hb).weight ⟨(torusAtlasR b hb d).chart i, torusAtlasR_mem b hb d i⟩ u =
      Complex.normSq (scaleR b d i) := by
  letI := torusChartedSpace b hb
  obtain ⟨j, hj⟩ := (torusBaseAtlas b hb).cover (((torusAtlasR b hb d).chart i).symm u)
  change (torusMarkedFlat b hb).readWeight (baseMetricChart (X := FlatTorus))
    ⟨(torusAtlasR b hb d).chart i, torusAtlasR_mem b hb d i⟩ u = _
  rw [AtlasMetric.readWeight_eq (torusMarkedFlat b hb) (baseMetricChart (X := FlatTorus))
    (torus_union_holo b hb) ⟨(torusAtlasR b hb d).chart i, torusAtlasR_mem b hb d i⟩ hu j hj]
  have hz : u ∈ (transition (chartR b hb d) i (.inl j)).source := ⟨hu, hj⟩
  have hd : deriv (transition (Sum.elim (torusBaseAtlas b hb).chart
      (baseMetricChart (X := FlatTorus)))
      (.inr ⟨(torusAtlasR b hb d).chart i, torusAtlasR_mem b hb d i⟩) (.inl j)) u =
      scaleR b d i / chartScale b j :=
    transitionR_deriv b hb d i (.inl j) hz
  rw [hd]
  change Complex.normSq (scaleR b d i / chartScale b j) * Complex.normSq (chartScale b j) = _
  rw [map_div₀]
  have := (normSq_chartScale_pos b hb j).ne'
  field_simp

variable {d}

/-- **Matched reserved disks**: the flat metric is `ε²` on every reserved disk and on the old
marked disks. -/
theorem torusReservedR_matched (hbd : (d : ℝ) + 2 ≤ b) (k : Fin d) :
    letI := torusChartedSpace b hb
    CitedInputs.MatchedMarkedDisks (torusReservedR b hb hbd k).R
      ((torusReservedR b hb hbd k).first_mem (torusAtlasR_mem b hb d))
      ((torusReservedR b hb hbd k).second_mem (torusAtlasR_mem b hb d)) (torusBaseMetric b hb)
      (torusBase b hb) (torusBaseAtlas_mem b hb markedFirst)
      (torusBaseAtlas_mem b hb markedSecond) (torusBaseMetric b hb) := by
  letI := torusChartedSpace b hb
  intro z hz
  exact ⟨(torusBaseMetric_atlasR b hb d (.inr (k, false))
      ((torusReservedBaseR b hb hbd k).first_disk hz)).trans
      (torusBaseMetric_first b hb ((torusBase b hb).first_disk hz)).symm,
    (torusBaseMetric_atlasR b hb d (.inr (k, true))
      ((torusReservedBaseR b hb hbd k).second_disk hz)).trans
      (torusBaseMetric_second b hb ((torusBase b hb).second_disk hz)).symm⟩

/-! ### Spin structures on the extended atlas -/

variable (d)

/-- The flat chart containing chart `i`. -/
def flatIdxR : IdxR d → Bool × Bool
  | .inl i => flatIdx i
  | .inr (_, s) => (s, false)

theorem source_subset_flatR (i : IdxR d) :
    ((torusAtlasR b hb d).chart i).source ⊆ (torusChart 0 b hb (flatIdxR d i)).source := by
  rcases i with i | ⟨k, s⟩
  · exact source_subset_flat b hb i
  · intro P hP; exact (markedChart_source b hb hP).1

/-- `√(scale i)`. -/
def chartRootR : IdxR d → ℂ
  | .inl i => chartRootT b i
  | .inr _ => (Real.sqrt (eps b) : ℂ)

include hb in
theorem chartRootR_sq (i : IdxR d) : chartRootR b d i ^ 2 = scaleR b d i := by
  rcases i with i | ⟨k, s⟩
  · exact chartRootT_sq b hb i
  · simp only [chartRootR, scaleR]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (eps_pos b hb).le]

include hb in
theorem chartRootR_ne_zero (i : IdxR d) : chartRootR b d i ≠ 0 := by
  intro h
  have := chartRootR_sq b hb d i
  rw [h, zero_pow two_ne_zero] at this
  exact scaleR_ne_zero b hb d i this.symm

/-- The spin transition functions of the character `(ε, δ)` on `torusAtlasR`. -/
def torusSpinRChange (ε δ : Bool) (i j : IdxR d) (p : FlatTorus) : ℂ :=
  chartRootR b d j / chartRootR b d i *
    charExp ε δ (lift (flatIdxR d j) p - lift (flatIdxR d i) p)

/-- **The flat spin structure of the character `(ε, δ)` on `torusAtlasR`.** -/
def torusSpinR (ε δ : Bool) : SpinAtlas (torusAtlasR b hb d) :=
  spinAtlasOfContinuousSquare (torusAtlasR b hb d) (torusSpinRChange b d ε δ)
    (by
      intro i j
      have hsub : ((torusAtlasR b hb d).chart i).source ∩ ((torusAtlasR b hb d).chart j).source ⊆
          (torusChart 0 b hb (flatIdxR d i)).source ∩ (torusChart 0 b hb (flatIdxR d j)).source :=
        fun p hp => ⟨source_subset_flatR b hb d i hp.1, source_subset_flatR b hb d j hp.2⟩
      have h : ContinuousOn (fun p => lift (flatIdxR d j) p - lift (flatIdxR d i) p)
          ((torusChart 0 b hb (flatIdxR d i)).source ∩
            (torusChart 0 b hb (flatIdxR d j)).source) :=
        ((lift_continuousOn 0 b hb (flatIdxR d j)).mono fun _ hp => hp.2).sub
          ((lift_continuousOn 0 b hb (flatIdxR d i)).mono fun _ hp => hp.1)
      have h2 : ContinuousOn (fun p => ((bit ε * (lift (flatIdxR d j) p -
          lift (flatIdxR d i) p).1 +
          bit δ * (lift (flatIdxR d j) p - lift (flatIdxR d i) p).2 : ℝ) : ℂ))
          ((torusChart 0 b hb (flatIdxR d i)).source ∩
            (torusChart 0 b hb (flatIdxR d j)).source) :=
        Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.mul (continuous_fst.comp_continuousOn h)).add
            (continuousOn_const.mul (continuous_snd.comp_continuousOn h)))
      exact (continuousOn_const.mul
        (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul h2))).mono hsub)
    (by
      intro i p _
      simp only [torusSpinRChange, sub_self]
      rw [div_self (chartRootR_ne_zero b hb d i), one_mul]
      simp [charExp])
    (by
      intro i j k p _
      simp only [torusSpinRChange]
      have hj := chartRootR_ne_zero b hb d j
      have hi := chartRootR_ne_zero b hb d i
      rw [show chartRootR b d k / chartRootR b d j *
            charExp ε δ (lift (flatIdxR d k) p - lift (flatIdxR d j) p) *
          (chartRootR b d j / chartRootR b d i *
            charExp ε δ (lift (flatIdxR d j) p - lift (flatIdxR d i) p)) =
          chartRootR b d k / chartRootR b d i *
            (charExp ε δ (lift (flatIdxR d k) p - lift (flatIdxR d j) p) *
            charExp ε δ (lift (flatIdxR d j) p - lift (flatIdxR d i) p)) by field_simp]
      rw [charExp_mul]
      congr 2
      abel)
    (by
      intro i j p hp
      have hi := source_subset_flatR b hb d i hp.1
      have hj := source_subset_flatR b hb d j hp.2
      obtain ⟨m, n, h⟩ := lift_sub_int 0 b hb hi hj
      have hz : (torusAtlasR b hb d).chart j p ∈
          (transition (torusAtlasR b hb d).chart j i).source := by
        refine ⟨((torusAtlasR b hb d).chart j).map_source hp.2, ?_⟩
        change ((torusAtlasR b hb d).chart j).symm (((torusAtlasR b hb d).chart j) p) ∈
          ((torusAtlasR b hb d).chart i).source
        rw [((torusAtlasR b hb d).chart j).left_inv hp.2]
        exact hp.1
      change (chartRootR b d j / chartRootR b d i *
          charExp ε δ (lift (flatIdxR d j) p - lift (flatIdxR d i) p)) ^ 2 = _
      rw [mul_pow, h, charExp_sq_int, mul_one, div_pow, chartRootR_sq b hb d,
        chartRootR_sq b hb d]
      exact (transitionR_deriv b hb d j i hz).symm)

end ArithCoh.Jorgenson.Degeneration.PairTower
