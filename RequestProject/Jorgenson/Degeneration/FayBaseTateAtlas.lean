module

public import RequestProject.Jorgenson.Surface.PaperJTorus
public import RequestProject.Jorgenson.Degeneration.FayBaseTateZeta
public import RequestProject.Jorgenson.Degeneration.SurfaceChartChains
public import RequestProject.Jorgenson.Degeneration.SurfaceOpenDifferentials
public import RequestProject.Jorgenson.Degeneration.PlumbingFamily

/-!
# The rectangular flat torus with two marked charts, as a Fay plumbing base

Fix `b > 0`. The flat torus `FlatTorus = (ℝ/ℤ)²` with coordinate `W = x + i b y`
(`Surface/PaperJTorus`, `torusChart 0 b hb`) is `ℂ/Λ`, `Λ = ℤ + ibℤ` (`lat b hb`); for a real
Tate parameter (`tateA τ = 0`) this is exactly the model of the Tate fibre with `b = tateB τ`.

* `proj : ℂ → FlatTorus`, `proj_eq_proj_iff`: `proj W = proj W' ↔ W' - W ∈ Λ`;
* `torusBaseAtlas b hb : FiniteHolAtlas FlatTorus`: the four flat charts plus two marked charts
  `z = (W - pₖ)/ε` around `p₁ = 1/2 + 3ib/4`, `p₂ = 1 + 3ib/4`, `ε = min 1 b / 16`;
  every chart satisfies `(chart i).symm z = proj (flat i z)` with `flat i` affine;
* `torusBase b hb : BaseCharts FlatTorus`: the two marked charts (indices `markedFirst`,
  `markedSecond`);
* `flatDifferential`: a `Λ`-periodic function holomorphic on the preimage of an open set `U`
  is a holomorphic differential `f(W) dW` on `openAtlas torusBaseAtlas U`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.FayBaseTate

variable (b : ℝ) (hb : 0 < b)

/-! ### The lattice -/

/-- The rectangular period pair `(1, ib)`. -/
def lat : PeriodPair where
  ω₁ := 1
  ω₂ := (b : ℂ) * I
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    exact ⟨hre, by
      rcases him with h | h
      · exact h
      · exact absurd h hb.ne'⟩

theorem mem_lat_iff {z : ℂ} : z ∈ (lat b hb).lattice ↔ ∃ m n : ℤ, z = m + n * ((b : ℂ) * I) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by rw [← h]; simp [lat]⟩
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by rw [h]; simp [lat]⟩

theorem lat_re_im {z : ℂ} (hz : z ∈ (lat b hb).lattice) :
    ∃ m n : ℤ, z.re = m ∧ z.im = n * b := by
  obtain ⟨m, n, rfl⟩ := (mem_lat_iff b hb).mp hz
  exact ⟨m, n, by simp, by simp⟩

theorem mem_lat_of_re_im {z : ℂ} (m n : ℤ) (h1 : z.re = m) (h2 : z.im = n * b) :
    z ∈ (lat b hb).lattice :=
  (mem_lat_iff b hb).mpr ⟨m, n, Complex.ext (by simp [h1]) (by simp [h2])⟩

/-- Nonzero lattice vectors have length at least `min 1 b`. -/
theorem norm_ge_of_mem_lat {z : ℂ} (hz : z ∈ (lat b hb).lattice) (h0 : z ≠ 0) :
    min 1 b ≤ ‖z‖ := by
  obtain ⟨m, n, hm, hn⟩ := lat_re_im b hb hz
  by_cases hm0 : m = 0
  · have hn0 : n ≠ 0 := by
      rintro rfl
      apply h0
      apply Complex.ext <;> simp [hm, hn, hm0]
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
    calc min 1 b ≤ b := min_le_right _ _
      _ ≤ |(n : ℝ)| * b := le_mul_of_one_le_left hb.le h1
      _ = |z.im| := by rw [hn, abs_mul, abs_of_pos hb]
      _ ≤ ‖z‖ := Complex.abs_im_le_norm z
  · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm0
    calc min 1 b ≤ 1 := min_le_left _ _
      _ ≤ |z.re| := by rw [hm]; exact h1
      _ ≤ ‖z‖ := Complex.abs_re_le_norm z

/-- A continuous lattice-valued function is locally constant. -/
theorem eventually_const_of_lat {X : Type*} [TopologicalSpace X] {g : X → ℂ} {x : X}
    (hg : ContinuousAt g x) (hl : ∀ᶠ y in 𝓝 x, g y ∈ (lat b hb).lattice) :
    ∀ᶠ y in 𝓝 x, g y = g x := by
  have hre := eventually_eq_of_intValued (f := fun y => (g y).re)
    (Complex.continuous_re.continuousAt.comp hg) (by
      filter_upwards [hl] with y hy
      obtain ⟨m, n, hm, -⟩ := lat_re_im b hb hy
      exact ⟨m, hm⟩)
  have him := eventually_eq_of_intValued (f := fun y => (g y).im / b)
    ((Complex.continuous_im.continuousAt.comp hg).div_const b) (by
      filter_upwards [hl] with y hy
      obtain ⟨m, n, -, hn⟩ := lat_re_im b hb hy
      exact ⟨n, by rw [hn]; field_simp⟩)
  filter_upwards [hre, him] with y h1 h2
  apply Complex.ext h1
  have := h2
  simp only at this
  field_simp at this
  exact this

/-! ### The projection -/

/-- The quotient map `ℂ → ℂ/Λ = FlatTorus`. -/
def proj (W : ℂ) : FlatTorus := (torusChart 0 b hb (false, false)).symm W

theorem coordHomeo_symm_eq (W : ℂ) : (coordHomeo 0 b hb).symm W = (W.re, W.im / b) := by
  rw [Homeomorph.symm_apply_eq, coordHomeo_apply]
  apply Complex.ext <;> simp
  field_simp

theorem proj_apply (W : ℂ) :
    proj b hb W = (((W.re : ℝ) : UnitAddCircle), ((W.im / b : ℝ) : UnitAddCircle)) := by
  rw [proj, torusChart_symm_apply, coordHomeo_symm_eq]

theorem torusChart_symm_eq_proj (k : Bool × Bool) (W : ℂ) :
    (torusChart 0 b hb k).symm W = proj b hb W := by
  rw [proj, torusChart_symm_apply, torusChart_symm_apply]

theorem continuous_proj : Continuous (proj b hb) := by
  have : proj b hb = fun W => (((W.re : ℝ) : UnitAddCircle), ((W.im / b : ℝ) : UnitAddCircle)) :=
    funext (proj_apply b hb)
  rw [this]
  exact ((AddCircle.continuous_mk' (1 : ℝ)).comp Complex.continuous_re).prodMk
    ((AddCircle.continuous_mk' (1 : ℝ)).comp (Complex.continuous_im.div_const b))

theorem coe_eq_coe_of_sub_int {u v : ℝ} (m : ℤ) (h : v - u = m) :
    (u : UnitAddCircle) = (v : UnitAddCircle) := by
  rw [show v = u + m by linarith]
  have h0 : (((m : ℝ)) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩
  rw [AddCircle.coe_add, h0, add_zero]

theorem proj_eq_proj_iff {W W' : ℂ} : proj b hb W = proj b hb W' ↔ W' - W ∈ (lat b hb).lattice := by
  rw [proj_apply, proj_apply, Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨m, hm⟩ := exists_int_of_coe_eq h1
    obtain ⟨n, hn⟩ := exists_int_of_coe_eq h2
    refine mem_lat_of_re_im b hb m n (by simpa using hm) ?_
    simp only [sub_im]
    have : W'.im - W.im = (W'.im / b - W.im / b) * b := by field_simp
    rw [this, hn]
  · intro h
    obtain ⟨m, n, hm, hn⟩ := lat_re_im b hb h
    simp only [sub_re, sub_im] at hm hn
    refine ⟨coe_eq_coe_of_sub_int m hm, coe_eq_coe_of_sub_int n ?_⟩
    rw [show W'.im / b - W.im / b = (W'.im - W.im) / b by ring, hn]
    field_simp

theorem proj_add_lat (W : ℂ) {l : ℂ} (hl : l ∈ (lat b hb).lattice) :
    proj b hb (W + l) = proj b hb W :=
  ((proj_eq_proj_iff b hb).mpr (by simpa using hl)).symm

/-! ### Torus chart targets -/

theorem mem_torusChart_target {k : Bool × Bool} {z : ℂ} :
    z ∈ (torusChart 0 b hb k).target ↔
      (offset k.1 < z.re ∧ z.re < offset k.1 + 1) ∧ offset k.2 < z.im / b ∧
        z.im / b < offset k.2 + 1 := by
  simp [torusChart, circleChart, coordHomeo_symm_eq]

/-! ### Marked charts -/

/-- The marked-disk radius in the flat coordinate. -/
def eps : ℝ := min 1 b / 16

include hb in
theorem eps_pos : 0 < eps b := by unfold eps; have := lt_min one_pos hb; positivity

theorem eps_le_one : eps b ≤ 1 / 16 := by unfold eps; have := min_le_left 1 b; linarith

theorem eps_le_b : 16 * eps b ≤ b := by unfold eps; have := min_le_right 1 b; linarith

theorem sixteen_eps_le_min : 16 * eps b ≤ min 1 b := by unfold eps; linarith

include hb in
theorem eps_ne_zero : (eps b : ℂ) ≠ 0 := by exact_mod_cast (eps_pos b hb).ne'

/-- The two marked points. -/
def pt₁ : ℂ := 1 / 2 + ((3 * b / 4 : ℝ) : ℂ) * I
def pt₂ : ℂ := 1 + ((3 * b / 4 : ℝ) : ℂ) * I

@[simp] theorem pt₁_re : (pt₁ b).re = 1 / 2 := by simp [pt₁]
@[simp] theorem pt₁_im : (pt₁ b).im = 3 * b / 4 := by simp [pt₁]
@[simp] theorem pt₂_re : (pt₂ b).re = 1 := by simp [pt₂]
@[simp] theorem pt₂_im : (pt₂ b).im = 3 * b / 4 := by simp [pt₂]

/-- `z ↦ (z - p)/ε` as a homeomorphism. -/
def affineHomeo (p ε : ℂ) (hε : ε ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := (z - p) / ε
  invFun u := p + ε * u
  left_inv z := by simp only; field_simp; ring
  right_inv u := by simp only; field_simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The unrestricted marked chart. -/
def markedChart₀ (k : Bool × Bool) (p : ℂ) : OpenPartialHomeomorph FlatTorus ℂ :=
  (torusChart 0 b hb k).trans (affineHomeo p (eps b) (eps_ne_zero b hb)).toOpenPartialHomeomorph

/-- The marked chart `z = (W - p)/ε`, restricted to `|z| < 2`. -/
def markedChart (k : Bool × Bool) (p : ℂ) : OpenPartialHomeomorph FlatTorus ℂ :=
  (markedChart₀ b hb k p).restrOpen ((markedChart₀ b hb k p).source ∩
    markedChart₀ b hb k p ⁻¹' Metric.ball 0 2)
    ((markedChart₀ b hb k p).isOpen_inter_preimage Metric.isOpen_ball)

theorem markedChart_symm_apply (k : Bool × Bool) (p u : ℂ) :
    (markedChart b hb k p).symm u = proj b hb (p + eps b * u) := by
  change (torusChart 0 b hb k).symm (p + eps b * u) = _
  exact torusChart_symm_eq_proj b hb k _

theorem markedChart_apply (k : Bool × Bool) (p : ℂ) (P : FlatTorus) :
    markedChart b hb k p P = (torusChart 0 b hb k P - p) / eps b := rfl

theorem markedChart_source {k : Bool × Bool} {p : ℂ} {P : FlatTorus}
    (hP : P ∈ (markedChart b hb k p).source) :
    P ∈ (torusChart 0 b hb k).source ∧ torusChart 0 b hb k P ∈ Metric.ball p (2 * eps b) := by
  simp only [markedChart, OpenPartialHomeomorph.restrOpen_source, mem_inter_iff,
    mem_preimage, Metric.mem_ball, dist_zero_right] at hP
  refine ⟨hP.1.1, ?_⟩
  have h := hP.2.2
  rw [show markedChart₀ b hb k p P = (torusChart 0 b hb k P - p) / eps b from rfl, norm_div,
    Complex.norm_real, Real.norm_eq_abs] at h
  rw [abs_of_pos (eps_pos b hb), div_lt_iff₀ (eps_pos b hb)] at h
  rw [Metric.mem_ball, dist_eq_norm]
  linarith

theorem markedChart_target {k : Bool × Bool} {p u : ℂ}
    (hball : Metric.ball p (2 * eps b) ⊆ (torusChart 0 b hb k).target) (hu : ‖u‖ < 2) :
    u ∈ (markedChart b hb k p).target := by
  have hW : p + eps b * u ∈ (torusChart 0 b hb k).target := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (eps_pos b hb)]
    nlinarith [eps_pos b hb]
  have key : (markedChart b hb k p).target = (markedChart₀ b hb k p).target ∩
      (markedChart₀ b hb k p).symm ⁻¹' ((markedChart₀ b hb k p).source ∩
        markedChart₀ b hb k p ⁻¹' Metric.ball 0 2) := by
    simp [markedChart]
  have h0 : u ∈ (markedChart₀ b hb k p).target := by
    rw [markedChart₀, OpenPartialHomeomorph.trans_target]
    exact ⟨trivial, hW⟩
  rw [key]
  refine ⟨h0, (markedChart₀ b hb k p).map_target h0, ?_⟩
  rw [mem_preimage, (markedChart₀ b hb k p).right_inv h0]
  simpa using hu

/-! ### The atlas -/

/-- Chart indices: four flat charts and two marked charts. -/
abbrev Idx : Type := (Bool × Bool) ⊕ Bool

/-- The marked chart indices. -/
abbrev markedFirst : Idx := .inr false
abbrev markedSecond : Idx := .inr true

def baseChart : Idx → OpenPartialHomeomorph FlatTorus ℂ
  | .inl k => torusChart 0 b hb k
  | .inr false => markedChart b hb (false, true) (pt₁ b)
  | .inr true => markedChart b hb (true, true) (pt₂ b)

/-- The affine flat-coordinate map of each chart. -/
def chartShift : Idx → ℂ
  | .inl _ => 0
  | .inr false => pt₁ b
  | .inr true => pt₂ b

def chartScale : Idx → ℂ
  | .inl _ => 1
  | .inr _ => eps b

def flat (i : Idx) (z : ℂ) : ℂ := chartShift b i + chartScale b i * z

include hb in
theorem chartScale_ne_zero (i : Idx) : chartScale b i ≠ 0 := by
  rcases i with k | (_ | _)
  · simp [chartScale]
  · exact eps_ne_zero b hb
  · exact eps_ne_zero b hb

theorem baseChart_symm (i : Idx) (z : ℂ) : (baseChart b hb i).symm z = proj b hb (flat b i z) := by
  rcases i with k | (_ | _)
  · change (torusChart 0 b hb k).symm z = _
    rw [torusChart_symm_eq_proj]
    simp [flat, chartShift, chartScale]
  · exact markedChart_symm_apply b hb _ _ _
  · exact markedChart_symm_apply b hb _ _ _

theorem continuous_flat (i : Idx) : Continuous (flat b i) := by unfold flat; fun_prop

/-- Every chart point is the projection of its flat coordinate. -/
theorem proj_flat_chart (i : Idx) {P : FlatTorus} (hP : P ∈ (baseChart b hb i).source) :
    proj b hb (flat b i (baseChart b hb i P)) = P := by
  rw [← baseChart_symm]; exact (baseChart b hb i).left_inv hP

theorem transition_proj (i j : Idx) {z : ℂ} (hz : z ∈ (transition (baseChart b hb) i j).source) :
    proj b hb (flat b j (transition (baseChart b hb) i j z)) = proj b hb (flat b i z) := by
  have hz2 : (baseChart b hb i).symm z ∈ (baseChart b hb j).source := hz.2
  change proj b hb (flat b j (baseChart b hb j ((baseChart b hb i).symm z))) = _
  rw [proj_flat_chart b hb j hz2, baseChart_symm]

theorem transition_sub_mem (i j : Idx) {z : ℂ}
    (hz : z ∈ (transition (baseChart b hb) i j).source) :
    flat b j (transition (baseChart b hb) i j z) - flat b i z ∈ (lat b hb).lattice :=
  (proj_eq_proj_iff b hb).mp (transition_proj b hb i j hz).symm

/-- Every transition is locally affine. -/
theorem transition_locally (i j : Idx) {z : ℂ}
    (hz : z ∈ (transition (baseChart b hb) i j).source) :
    (transition (baseChart b hb) i j : ℂ → ℂ) =ᶠ[𝓝 z] fun w =>
      (flat b i w + (flat b j (transition (baseChart b hb) i j z) - flat b i z) -
        chartShift b j) / chartScale b j := by
  set T := transition (baseChart b hb) i j
  have hopen : T.source ∈ 𝓝 z := T.open_source.mem_nhds hz
  have hcont : ContinuousAt (fun w => flat b j (T w) - flat b i w) z :=
    ((continuous_flat b j).continuousAt.comp (T.continuousAt hz)).sub
      (continuous_flat b i).continuousAt
  have hl := eventually_const_of_lat b hb hcont (by
    filter_upwards [hopen] with w hw
    exact transition_sub_mem b hb i j hw)
  filter_upwards [hl] with w hw
  have hs := chartScale_ne_zero b hb j
  rw [← hw]
  unfold flat
  field_simp
  ring

theorem transition_contDiffOn (i j : Idx) :
    ContDiffOn ℂ ⊤ (transition (baseChart b hb) i j) (transition (baseChart b hb) i j).source := by
  intro z hz
  have h := transition_locally b hb i j hz
  refine ContDiffAt.contDiffWithinAt ?_
  refine ContDiffAt.congr_of_eventuallyEq ?_ h
  unfold flat
  fun_prop

theorem transition_symm (i j : Idx) :
    (transition (baseChart b hb) i j).symm = transition (baseChart b hb) j i := by
  unfold transition
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]

theorem transition_mem (i j : Idx) : transition (baseChart b hb) i j ∈ complexGroupoid := by
  apply ArithCoh.Archimedean.AtlasPort.PaperJ.P1.mem_complexGroupoid_of
  · exact (transition_contDiffOn b hb i j).of_le le_top
  · rw [transition_symm, ← transition_symm b hb j i, OpenPartialHomeomorph.symm_target]
    exact (transition_contDiffOn b hb j i).of_le le_top

theorem transition_deriv (i j : Idx) {z : ℂ}
    (hz : z ∈ (transition (baseChart b hb) i j).source) :
    deriv (transition (baseChart b hb) i j) z = chartScale b i / chartScale b j := by
  rw [(transition_locally b hb i j hz).deriv_eq]
  have hs := chartScale_ne_zero b hb j
  unfold flat
  have : HasDerivAt (fun w => (chartShift b i + chartScale b i * w +
      (flat b j (transition (baseChart b hb) i j z) - flat b i z) - chartShift b j) /
        chartScale b j) (chartScale b i / chartScale b j) z := by
    have := ((((hasDerivAt_id z).const_mul (chartScale b i)).const_add (chartShift b i)).add_const
      (flat b j (transition (baseChart b hb) i j z) - flat b i z)).sub_const (chartShift b j)
    simpa using this.div_const (chartScale b j)
  exact this.deriv

/-- **The flat torus with two marked charts as a finite holomorphic atlas.** -/
def torusBaseAtlas : FiniteHolAtlas FlatTorus where
  ι := Idx
  fintype := inferInstance
  chart := baseChart b hb
  cover p := by
    obtain ⟨k, hk⟩ := (torusAtlas 0 b hb).cover p
    exact ⟨.inl k, hk⟩
  holo := transition_mem b hb

theorem ball_first : Metric.ball (pt₁ b) (2 * eps b) ⊆ (torusChart 0 b hb (false, true)).target := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h1 := (Complex.abs_re_le_norm (z - pt₁ b)).trans_lt hz
  have h2 := (Complex.abs_im_le_norm (z - pt₁ b)).trans_lt hz
  simp only [sub_re, sub_im, pt₁_re, pt₁_im] at h1 h2
  have he := eps_le_one b
  have he' := eps_le_b b
  rw [abs_lt] at h1 h2
  rw [mem_torusChart_target]
  simp only [offset]
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ hb]; linarith
  · rw [div_lt_iff₀ hb]; linarith

theorem ball_second : Metric.ball (pt₂ b) (2 * eps b) ⊆ (torusChart 0 b hb (true, true)).target := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h1 := (Complex.abs_re_le_norm (z - pt₂ b)).trans_lt hz
  have h2 := (Complex.abs_im_le_norm (z - pt₂ b)).trans_lt hz
  simp only [sub_re, sub_im, pt₂_re, pt₂_im] at h1 h2
  have he := eps_le_one b
  have he' := eps_le_b b
  rw [abs_lt] at h1 h2
  rw [mem_torusChart_target]
  simp only [offset]
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ hb]; linarith
  · rw [div_lt_iff₀ hb]; linarith

theorem closedBall_one_subset {k : Bool × Bool} {p : ℂ}
    (hball : Metric.ball p (2 * eps b) ⊆ (torusChart 0 b hb k).target) :
    Metric.closedBall (0 : ℂ) 1 ⊆ (markedChart b hb k p).target := by
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  exact markedChart_target b hb hball (by linarith)

/-- **The marked base.** -/
def torusBase : BaseCharts FlatTorus where
  first := baseChart b hb markedFirst
  second := baseChart b hb markedSecond
  first_disk := closedBall_one_subset b hb (ball_first b hb)
  second_disk := closedBall_one_subset b hb (ball_second b hb)
  disjoint := by
    rw [Set.disjoint_left]
    intro P h1 h2
    obtain ⟨hs1, hb1⟩ := markedChart_source b hb h1
    obtain ⟨hs2, hb2⟩ := markedChart_source b hb h2
    have e1 : proj b hb (torusChart 0 b hb (false, true) P) = P := by
      rw [← torusChart_symm_eq_proj b hb (false, true)]; exact (torusChart 0 b hb _).left_inv hs1
    have e2 : proj b hb (torusChart 0 b hb (true, true) P) = P := by
      rw [← torusChart_symm_eq_proj b hb (true, true)]; exact (torusChart 0 b hb _).left_inv hs2
    have hl := (proj_eq_proj_iff b hb).mp (e1.trans e2.symm)
    obtain ⟨m, n, hm, -⟩ := lat_re_im b hb hl
    rw [Metric.mem_ball, dist_eq_norm] at hb1 hb2
    have r1 := (Complex.abs_re_le_norm _).trans_lt hb1
    have r2 := (Complex.abs_re_le_norm _).trans_lt hb2
    simp only [sub_re, pt₁_re, pt₂_re] at r1 r2 hm
    rw [abs_lt] at r1 r2
    have he := eps_le_one b
    have hm1 : (m : ℝ) < 1 := by linarith
    have hm0 : (0 : ℝ) < m := by linarith
    have : (0 : ℤ) < m := by exact_mod_cast hm0
    have : m < (1 : ℤ) := by exact_mod_cast hm1
    omega

theorem torusBase_first : (torusBase b hb).first = (torusBaseAtlas b hb).chart markedFirst := rfl
theorem torusBase_second : (torusBase b hb).second = (torusBaseAtlas b hb).chart markedSecond := rfl

/-! ### Flat differentials on open subsets -/

/-- The flat coefficient `s_i f(flat_i z)` of `f(W) dW` in chart `i`. -/
def flatCoeff (f : ℂ → ℂ) (i : Idx) (z : ℂ) : ℂ := chartScale b i * f (flat b i z)

theorem openAtlas_target {U : TopologicalSpace.Opens FlatTorus} (hU : Nonempty U) {i : Idx}
    {z : ℂ} (hz : z ∈ ((openAtlas (torusBaseAtlas b hb) U hU).chart i).target) :
    z ∈ (baseChart b hb i).target ∧ proj b hb (flat b i z) ∈ U := by
  have h1 : z ∈ (baseChart b hb i).target :=
    (baseChart b hb i).subtypeRestr_target_subset hU hz
  refine ⟨h1, ?_⟩
  have h2 := OpenPartialHomeomorph.subtypeRestr_symm_apply (baseChart b hb i) hU hz
  rw [← baseChart_symm, ← h2]
  exact ((((openAtlas (torusBaseAtlas b hb) U hU).chart i).symm z)).2

theorem openAtlas_transition {U : TopologicalSpace.Opens FlatTorus} (hU : Nonempty U) {i j : Idx}
    {z : ℂ} (hz : z ∈ (transition (openAtlas (torusBaseAtlas b hb) U hU).chart i j).source) :
    z ∈ (transition (baseChart b hb) i j).source ∧ proj b hb (flat b i z) ∈ U ∧
      (transition (openAtlas (torusBaseAtlas b hb) U hU).chart i j : ℂ → ℂ) =ᶠ[𝓝 z]
        transition (baseChart b hb) i j := by
  let T := transition (baseChart b hb) i j
  let R := transition (openAtlas (torusBaseAtlas b hb) U hU).chart i j
  let V := (baseChart b hb i).target ∩ (baseChart b hb i).symm ⁻¹' (U : Set FlatTorus)
  have heq : R ≈ T.restr V :=
    (baseChart b hb i).subtypeRestr_symm_trans_subtypeRestr hU (baseChart b hb j)
  have hr : z ∈ (T.restr V).source := by rw [← heq.1]; exact hz
  rw [OpenPartialHomeomorph.restr_source] at hr
  have hV : z ∈ V := interior_subset hr.2
  refine ⟨hr.1, ?_, ?_⟩
  · have := hV.2
    simp only [mem_preimage, baseChart_symm] at this
    exact this
  · filter_upwards [R.open_source.mem_nhds hz] with w hw
    exact heq.2 hw

/-- **A periodic function, holomorphic on the preimage of `U`, gives the differential
`f(W) dW` on `U`.** -/
def flatDifferential {U : TopologicalSpace.Opens FlatTorus} (hU : Nonempty U) (f : ℂ → ℂ)
    (hhol : DifferentiableOn ℂ f {W | proj b hb W ∈ U})
    (hper : ∀ W l, proj b hb W ∈ U → l ∈ (lat b hb).lattice → f (W + l) = f W) :
    Differential (openAtlas (torusBaseAtlas b hb) U hU) ℂ := by
  refine ⟨fun i z => flatCoeff b f i z, ?_, ?_⟩
  · intro i
    apply DifferentiableOn.const_mul
    refine hhol.comp (by unfold flat; fun_prop) ?_
    intro z hz
    exact (openAtlas_target b hb hU hz).2
  · intro i j z hz
    obtain ⟨hT, hU', hev⟩ := openAtlas_transition b hb hU hz
    change flatCoeff b f i z = deriv _ z • flatCoeff b f j _
    rw [hev.deriv_eq, hev.self_of_nhds, transition_deriv b hb i j hT, smul_eq_mul]
    unfold flatCoeff
    have hl := transition_sub_mem b hb i j hT
    have hf : f (flat b j (transition (baseChart b hb) i j z)) = f (flat b i z) := by
      rw [show flat b j (transition (baseChart b hb) i j z) =
        flat b i z + (flat b j (transition (baseChart b hb) i j z) - flat b i z) by ring]
      exact hper _ _ hU' hl
    rw [hf]
    have hs := chartScale_ne_zero b hb j
    field_simp

@[simp] theorem coefficient_flatDifferential {U : TopologicalSpace.Opens FlatTorus}
    (hU : Nonempty U) (f : ℂ → ℂ) (hhol) (hper) (i : Idx) (z : ℂ) :
    coefficient (flatDifferential b hb hU f hhol hper) i z = chartScale b i * f (flat b i z) := rfl

end ArithCoh.Jorgenson.Degeneration.FayBaseTate
