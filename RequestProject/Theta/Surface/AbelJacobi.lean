module

public import RequestProject.Theta.Surface.Bilinear
public import RequestProject.Jorgenson.Degeneration.SurfaceChartChainAppendIntegral
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import RequestProject.Theta.Analytic.JacobianMaps
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import RequestProject.Theta.Analytic.JacobianMaps
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Abel–Jacobi map (milestone T7, first half)

This file uses Jorgenson's `ChartChain.appendSegment`, vendored at commit `607420402` and frozen.

* `pointChain`, `segCurve`: the constant chain at a point and the straight segment in a chart;
* `exists_chartChain`: on a preconnected `M`, any two points are joined by a chart chain
  (the reachable set is clopen);
* `period_reverse`: reversing a segment negates its period; `exists_chain_sub`: from chains
  `C₁, C₂` with the same finish, a chain from `C₁.start` to `C₂.start` whose integral is
  `C₁ − C₂` (the reversed segments of `C₂` are appended one at a time);
* `abelJacobiVec_sub_mem`: for an A-normalised basis, the period vectors of two chains with the
  same endpoints differ by a lattice vector (property (γ) of the marking);
* **`abelJacobi m hN p₀ : M → Jac (periodMatrix S m)`**, well defined:
  `abelJacobi_eq` computes it along any chain from `p₀`.
-/

@[expose] public noncomputable section

open Set Complex
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-! ### Elementary chains -/

/-- The constant one-segment chain at `p`, in a chart containing `p`. -/
def pointChain (i : S.ι) (p : M) (hp : p ∈ (S.chart i).source) : ChartChain S 0 where
  index _ := i
  curve _ _ := S.chart i p
  smooth _ := contDiff_const
  mem _ _ _ := (S.chart i).map_source hp
  join k := k.elim0

theorem pointChain_start (i : S.ι) (p : M) (hp : p ∈ (S.chart i).source) :
    (pointChain i p hp).start = p := (S.chart i).left_inv hp

theorem pointChain_finish (i : S.ι) (p : M) (hp : p ∈ (S.chart i).source) :
    (pointChain i p hp).finish = p := (S.chart i).left_inv hp

/-- The straight segment from `a` to `b` in a chart. -/
def segCurve (a b : ℂ) (t : ℝ) : ℂ := a + (t : ℂ) * (b - a)

theorem contDiff_segCurve (a b : ℂ) : ContDiff ℝ 1 (segCurve a b) :=
  contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)

theorem segCurve_mem_ball {c a b : ℂ} {r : ℝ} (ha : a ∈ Metric.ball c r)
    (hb : b ∈ Metric.ball c r) : MapsTo (segCurve a b) (uIcc (0 : ℝ) 1) (Metric.ball c r) := by
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hconv := (convex_ball c r) ha hb (sub_nonneg.2 ht.2) ht.1 (by ring)
  convert hconv using 1
  show a + (t : ℂ) * (b - a) = (1 - t) • a + t • b
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- Extending a chain inside one chart disc. -/
theorem exists_extend {n : ℕ} (C : ChartChain S n) (i : S.ι) {r : ℝ}
    (hball : Metric.ball (S.chart i C.finish) r ⊆ (S.chart i).target)
    (hfin : C.finish ∈ (S.chart i).source) {z : ℂ} (hz : z ∈ Metric.ball (S.chart i C.finish) r) :
    ∃ C' : ChartChain S (n + 1), C'.start = C.start ∧ C'.finish = (S.chart i).symm z := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz
  have hmem := segCurve_mem_ball (Metric.mem_ball_self hr) hz
  refine ⟨C.appendSegment i (segCurve (S.chart i C.finish) z) (contDiff_segCurve _ _)
    (hmem.mono_right hball) ?_, ChartChain.appendSegment_start _ _ _ _ _ _, ?_⟩
  · simp [segCurve, (S.chart i).left_inv hfin]
  · simp [segCurve]

/-- **Chart chains connect any two points** of a preconnected surface. -/
theorem exists_chartChain [PreconnectedSpace M] (p₀ p : M) :
    ∃ n, ∃ C : ChartChain S n, C.start = p₀ ∧ C.finish = p := by
  set R : Set M := {q | ∃ n, ∃ C : ChartChain S n, C.start = p₀ ∧ C.finish = q}
  -- each point has a neighbourhood all of whose points are reachable from any one of them
  have hloc : ∀ q, ∃ U : Set M, IsOpen U ∧ q ∈ U ∧ ∀ a ∈ U, ∀ b ∈ U, a ∈ R → b ∈ R := by
    intro q
    obtain ⟨i, hi⟩ := S.cover q
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (S.chart i).open_target _
      ((S.chart i).map_source hi)
    set B := Metric.ball (S.chart i q) (ε / 4)
    refine ⟨(S.chart i).source ∩ (S.chart i) ⁻¹' B,
      (S.chart i).continuousOn.isOpen_inter_preimage (S.chart i).open_source Metric.isOpen_ball,
      ⟨hi, Metric.mem_ball_self (by linarith)⟩, fun a ha b hb hR => ?_⟩
    obtain ⟨n, C, hs, hf⟩ := hR
    have hsub : Metric.ball (S.chart i a) (ε / 2) ⊆ (S.chart i).target := by
      refine (Metric.ball_subset_ball' ?_).trans hball
      have := Metric.mem_ball.1 ha.2; linarith
    have hzb : S.chart i b ∈ Metric.ball (S.chart i a) (ε / 2) := by
      rw [Metric.mem_ball]
      have h1 : dist (S.chart i b) (S.chart i q) < ε / 4 := Metric.mem_ball.1 hb.2
      have h2 : dist (S.chart i a) (S.chart i q) < ε / 4 := Metric.mem_ball.1 ha.2
      have h3 := dist_triangle (S.chart i b) (S.chart i q) (S.chart i a)
      rw [dist_comm (S.chart i q) (S.chart i a)] at h3
      linarith
    rw [← hf] at hsub hzb
    obtain ⟨C', h1, h2⟩ := exists_extend C i hsub (hf ▸ ha.1) hzb
    exact ⟨n + 1, C', h1.trans hs, h2.trans ((S.chart i).left_inv hb.1)⟩
  have hR0 : p₀ ∈ R := by
    obtain ⟨i, hi⟩ := S.cover p₀
    exact ⟨0, pointChain i p₀ hi, pointChain_start i p₀ hi, pointChain_finish i p₀ hi⟩
  have hopen : IsOpen R := isOpen_iff_forall_mem_open.2 fun q hq => by
    obtain ⟨U, hU, hqU, h⟩ := hloc q
    exact ⟨U, fun b hb => h q hqU b hb hq, hU, hqU⟩
  have hclosed : IsClosed R := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_forall_mem_open.2 fun q hq => ?_
    obtain ⟨U, hU, hqU, h⟩ := hloc q
    exact ⟨U, fun b hb hbR => hq (h b hb q hqU hbR), hU, hqU⟩
  have hR : R = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨p₀, hR0⟩
  have hp : p ∈ R := by rw [hR]; trivial
  exact hp

/-! ### Reversal -/

/-- The reversed curve `t ↦ γ(1 − t)`. -/
def revCurve (γ : ℝ → ℂ) (t : ℝ) : ℂ := γ (1 - t)

theorem contDiff_revCurve {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) : ContDiff ℝ 1 (revCurve γ) :=
  hγ.comp (contDiff_const.sub contDiff_id)

theorem revCurve_mapsTo {γ : ℝ → ℂ} {T : Set ℂ} (h : MapsTo γ (uIcc (0 : ℝ) 1) T) :
    MapsTo (revCurve γ) (uIcc (0 : ℝ) 1) T := by
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact h (by rw [uIcc_of_le zero_le_one]; constructor <;> linarith [ht.1, ht.2])

theorem period_reverse (ω : Differential S ℂ) (i : S.ι) (γ : ℝ → ℂ) :
    period ω i (revCurve γ) = -period ω i γ := by
  unfold period revCurve
  simp_rw [deriv_comp_const_sub, neg_smul]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left
    (fun t => deriv γ t • coefficient ω i (γ t)) 1]
  norm_num

/-- The first `m + 1` segments of a chain with `m + 2` segments. -/
def truncChain {m : ℕ} (C : ChartChain S (m + 1)) : ChartChain S m where
  index k := C.index k.castSucc
  curve k := C.curve k.castSucc
  smooth k := C.smooth k.castSucc
  mem k := C.mem k.castSucc
  join k := C.join k.castSucc

theorem truncChain_integral {m : ℕ} (C : ChartChain S (m + 1)) (ω : Differential S ℂ) :
    C.integral ω = (truncChain C).integral ω +
      period ω (C.index (Fin.last (m + 1))) (C.curve (Fin.last (m + 1))) := by
  unfold ChartChain.integral
  rw [Fin.sum_univ_castSucc]
  rfl

/-- From `C₁, C₂` with the same finish, a chain from `C₁.start` to `C₂.start` with integral
`C₁ − C₂`. -/
theorem exists_chain_sub : ∀ (m : ℕ) (C₂ : ChartChain S m) {n : ℕ} (C₁ : ChartChain S n),
    C₁.finish = C₂.finish → ∃ k, ∃ L : ChartChain S k, L.start = C₁.start ∧
      L.finish = C₂.start ∧
      ∀ ω : Differential S ℂ, L.integral ω = C₁.integral ω - C₂.integral ω := by
  intro m
  induction m with
  | zero =>
    intro C₂ n C₁ h
    refine ⟨n + 1, C₁.appendSegment (C₂.index 0) (revCurve (C₂.curve 0))
      (contDiff_revCurve (C₂.smooth 0)) (revCurve_mapsTo (C₂.mem 0)) ?_,
      ChartChain.appendSegment_start _ _ _ _ _ _, ?_,
      fun ω => ?_⟩
    · rw [h]; simp [revCurve, ChartChain.finish]
    · simp [revCurve, ChartChain.start]
    · rw [ChartChain.appendSegment_integral, period_reverse]
      simp [ChartChain.integral, sub_eq_add_neg]
  | succ m ih =>
    intro C₂ n C₁ h
    set C₁' := C₁.appendSegment (C₂.index (Fin.last (m + 1)))
      (revCurve (C₂.curve (Fin.last (m + 1)))) (contDiff_revCurve (C₂.smooth _))
      (revCurve_mapsTo (C₂.mem _)) (by rw [h]; simp [revCurve, ChartChain.finish])
    have hfin : C₁'.finish = (truncChain C₂).finish := by
      simp only [C₁', ChartChain.appendSegment_finish, revCurve, sub_self]
      have := C₂.join (Fin.last m)
      simp only [Fin.succ_last] at this
      rw [← this]
      rfl
    obtain ⟨k, L, hs, hf, hi⟩ := ih (truncChain C₂) C₁' hfin
    refine ⟨k, L, by rw [hs]; simp [C₁'], hf.trans rfl, fun ω => ?_⟩
    rw [hi, ChartChain.appendSegment_integral, period_reverse, truncChain_integral C₂ ω]
    ring

/-! ### The Abel–Jacobi map -/

variable {κ : Type w} [Fintype κ] [DecidableEq κ]

/-- The period vector `(∫_C ωⱼ)ⱼ` of a chain. -/
def abelJacobiVec (f : κ → holForms S) {n : ℕ} (C : ChartChain S n) : κ → ℂ :=
  fun j => chartChainIntegral S C (f j)

/-- Two chains with the same endpoints have period vectors differing by a lattice vector. -/
theorem abelJacobiVec_sub_mem (m : SymplecticMarking S κ) {Ω : Matrix κ κ ℂ}
    {f : κ → holForms S} (hA : ∀ i j, m.A i (f j) = if i = j then 1 else 0)
    (hB : ∀ i j, Ω i j = m.B i (f j)) {n₁ n₂ : ℕ} (C₁ : ChartChain S n₁)
    (C₂ : ChartChain S n₂) (hs : C₁.start = C₂.start) (hf : C₁.finish = C₂.finish) :
    abelJacobiVec f C₁ - abelJacobiVec f C₂ ∈ periodLattice Ω := by
  obtain ⟨k, L, hLs, hLf, hLi⟩ := exists_chain_sub n₂ C₂ C₁ hf
  set γ : ChartLoop S := ⟨k, L, hLf.trans (hs.symm.trans hLs.symm)⟩
  rw [periodLattice_eq_span_loopPeriods m hA hB]
  have : abelJacobiVec f C₁ - abelJacobiVec f C₂ = loopPeriodVec f γ := by
    funext j
    simp only [Pi.sub_apply, abelJacobiVec, loopPeriodVec, chainIntegral, γ]
    exact (hLi _).symm
  rw [this]
  exact Submodule.subset_span ⟨γ, rfl⟩

/-- The A-normalised basis of a marking with a normalised period matrix. -/
def normalizedBasis (m : SymplecticMarking S κ) (hN : NormalizedBasisExists S m) :
    κ → holForms S :=
  (periodMatrix_spec S m hN).choose

theorem normalizedBasis_spec (m : SymplecticMarking S κ) (hN : NormalizedBasisExists S m) :
    (∀ i j, m.A i (normalizedBasis m hN j) = if i = j then 1 else 0) ∧
      ∀ i j, periodMatrix S m i j = m.B i (normalizedBasis m hN j) :=
  (periodMatrix_spec S m hN).choose_spec

/-- **The Abel–Jacobi map** `M → Jac Ω`, `p ↦ [(∫_{p₀}^{p} ωⱼ)ⱼ]`, along any chart chain. -/
def abelJacobi [PreconnectedSpace M] (m : SymplecticMarking S κ)
    (hN : NormalizedBasisExists S m) (p₀ : M) (p : M) : Jac (periodMatrix S m) :=
  Jac.mk _ (abelJacobiVec (normalizedBasis m hN)
    (exists_chartChain (S := S) p₀ p).choose_spec.choose)

/-- The Abel–Jacobi map can be computed along any chain from `p₀` to `p`. -/
theorem abelJacobi_eq [PreconnectedSpace M] (m : SymplecticMarking S κ)
    (hN : NormalizedBasisExists S m) (p₀ : M) {n : ℕ} (C : ChartChain S n)
    (hs : C.start = p₀) :
    abelJacobi m hN p₀ C.finish = Jac.mk _ (abelJacobiVec (normalizedBasis m hN) C) := by
  have hspec := (exists_chartChain (S := S) p₀ C.finish).choose_spec.choose_spec
  rw [abelJacobi, Jac.mk_eq_mk_iff]
  exact abelJacobiVec_sub_mem m (normalizedBasis_spec m hN).1 (normalizedBasis_spec m hN).2
    _ C (hspec.1.trans hs.symm) hspec.2

/-! ### Holomorphy in a chart disc -/

theorem hasDerivAt_segCurve (a b : ℂ) (t : ℝ) : HasDerivAt (segCurve a b) (b - a) t := by
  have h := (((hasDerivAt_id t).ofReal_comp).mul_const (b - a)).const_add a
  convert h using 1 <;> first | (funext s; simp [segCurve]) | simp

theorem deriv_segCurve (a b : ℂ) : deriv (segCurve a b) = fun _ => b - a :=
  funext fun t => (hasDerivAt_segCurve a b t).deriv

/-- The period of a segment is the difference of a primitive. -/
theorem integral_segCurve_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {g G : ℂ → E} {c a b : ℂ} {r : ℝ}
    (hG : ∀ z ∈ Metric.ball c r, HasDerivAt G (g z) z) (hg : ContinuousOn g (Metric.ball c r))
    (ha : a ∈ Metric.ball c r) (hb : b ∈ Metric.ball c r) :
    ∫ t in (0 : ℝ)..1, deriv (segCurve a b) t • g (segCurve a b t) = G b - G a := by
  have hmem := segCurve_mem_ball ha hb
  rw [deriv_segCurve]
  have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (G ∘ segCurve a b)
      ((b - a) • g (segCurve a b t)) t := fun t ht =>
    (hG _ (hmem ht)).scomp t (hasDerivAt_segCurve a b t)
  have hint : IntervalIntegrable (fun t => (b - a) • g (segCurve a b t)) MeasureTheory.volume 0 1 :=
    (continuousOn_const.smul (hg.comp (contDiff_segCurve a b).continuous.continuousOn hmem)
      ).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  simp [segCurve]

variable [CompactSpace M] [T2Space M]

open scoped Manifold ContDiff in
/-- **The Abel–Jacobi map is holomorphic in every chart disc**: on `D(φᵢ p, r) ⊆ targetᵢ`,
`z ↦ AJ(φᵢ⁻¹ z)` is complex-analytic into `Jac Ω`. -/
theorem abelJacobi_chart_contMDiffAt [PreconnectedSpace M] (m : SymplecticMarking S κ)
    (hN : NormalizedBasisExists S m) [Fact (IsSiegel (periodMatrix S m))] (p₀ : M)
    (i : S.ι) {p : M} (hp : p ∈ (S.chart i).source) {r : ℝ}
    (hball : Metric.ball (S.chart i p) r ⊆ (S.chart i).target) {z : ℂ}
    (hz : z ∈ Metric.ball (S.chart i p) r) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, κ → ℂ) ω
      (fun z => abelJacobi m hN p₀ ((S.chart i).symm z)) z := by
  set f := normalizedBasis m hN
  set B := Metric.ball (S.chart i p) r
  have hw : DifferentiableOn ℂ (fun z => fun j => (f j).1 i z) B :=
    differentiableOn_pi.2 fun j => ((f j).2.1 i).mono hball
  obtain ⟨F, hF⟩ := hw.isExactOn_ball
  have hFd : DifferentiableOn ℂ F B := fun w hw =>
    (hF w hw).differentiableAt.differentiableWithinAt
  obtain ⟨n, C, hs, hf⟩ := exists_chartChain (S := S) p₀ p
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz
  have hc : S.chart i p ∈ B := Metric.mem_ball_self hr
  -- the formula on the disc
  have hformula : ∀ z' ∈ B, abelJacobi m hN p₀ ((S.chart i).symm z') =
      Jac.mk _ (abelJacobiVec f C - F (S.chart i p) + F z') := by
    intro z' hz'
    have hmem := segCurve_mem_ball hc hz'
    have hjoin : C.finish = (S.chart i).symm (segCurve (S.chart i p) z' 0) := by
      simp [segCurve, hf, (S.chart i).left_inv hp]
    set C' := C.appendSegment i (segCurve (S.chart i p) z') (contDiff_segCurve _ _)
      (hmem.mono_right hball) hjoin
    have hfin : C'.finish = (S.chart i).symm z' := by
      simp [C', segCurve]
    rw [← hfin, abelJacobi_eq m hN p₀ C' (by simp [C', hs])]
    congr 1
    funext j
    simp only [abelJacobiVec, chartChainIntegral, LinearMap.coe_mk, AddHom.coe_mk, C',
      ChartChain.appendSegment_integral, Pi.add_apply, Pi.sub_apply]
    have hseg := integral_segCurve_primitive (E := ℂ) (g := fun z => (f j).1 i z)
      (G := fun z => F z j) (fun w hw => hasDerivAt_pi.1 (hF w hw) j)
      (((f j).2.1 i).continuousOn.mono hball) hc hz'
    rw [period]
    simp only [coefficient_holFormToDifferential]
    rw [hseg]
    ring
  have hev : (fun z => abelJacobi m hN p₀ ((S.chart i).symm z)) =ᶠ[nhds z]
      fun z' => Jac.mk _ (abelJacobiVec f C - F (S.chart i p) + F z') :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hformula
  exact (contMDiffAt_jacMk_comp _ Metric.isOpen_ball
    ((differentiableOn_const _).add hFd) hz).congr_of_eventuallyEq hev

end ArithCoh.Theta
