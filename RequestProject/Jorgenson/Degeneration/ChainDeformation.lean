module

public import RequestProject.Jorgenson.Degeneration.ChainDeformationPieces
public import RequestProject.Jorgenson.Degeneration.LiftCompletion

/-!
# The residual `ChainDeformation` (moving closed chains off the marked disks)

We prove `ChainDeformation` from `LiftCompletion.lean`.

**Construction.** Let `K₁, K₂` be the deleted disks (images of `|z| ≤ 1/4` under the marked
charts) and `W₁, W₂` the images of the open unit disks. Given a closed chart chain:

1. subdivide every segment (Lebesgue number lemma) so that each sub-piece lies either outside
   `K₁ ∪ K₂`, or inside `W₁`, or inside `W₂` (`Piece.exists_fine_subdivision`);
2. let `Φ : X → X` fix every point outside `K₁ ∪ K₂` and send `Kᵢ` to the point `cᵢ` with chart
   coordinate `1/2`; replace every piece inside `Wᵢ` (and not outside `K₁ ∪ K₂`) by the spiral arc
   in the annulus `1/4 < |z| < 1` of the marked chart from `Φ(start)` to `Φ(end)`, and keep the
   pieces outside `K₁ ∪ K₂`;
3. the result is a closed chain in the exterior. For a differential `ω`, with primitives `Fᵢ` of
   `ω` on the unit disks of the marked charts, every piece changes its period by
   `-(G(end) - G(start))` for the single function `G = Fᵢ ∘ eᵢ - Fᵢ ∘ eᵢ ∘ Φ` on `Kᵢ`, `G = 0`
   off `K₁ ∪ K₂`; the changes telescope to `0` along a closed chain.

No hypothesis of the residual turns out to be superfluous or false: the statement is proved as
stated (the `T2Space` hypothesis gives that the deleted disks are closed).
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Complex

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.ChainDeformation

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.Plumbing
open Classical

universe u
variable {X : Type u} [TopologicalSpace X]

/-! ### One marked chart -/

/-- The image of the open unit disk. -/
def unitW (e : OpenPartialHomeomorph X ℂ) : Set X := e.source ∩ e ⁻¹' Metric.ball 0 1

theorem isOpen_unitW (e : OpenPartialHomeomorph X ℂ) : IsOpen (unitW e) :=
  e.isOpen_inter_preimage Metric.isOpen_ball

theorem deletedDisk_subset_unitW {e : OpenPartialHomeomorph X ℂ}
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) : deletedDisk e ⊆ unitW e := by
  rintro x ⟨z, hz, rfl⟩
  have hz' := quarter_disk_subset he hz
  refine ⟨e.map_target hz', ?_⟩
  simp only [mem_preimage, e.right_inv hz', Metric.mem_ball, dist_zero_right]
  have : ‖z‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  linarith

theorem not_mem_deletedDisk {e : OpenPartialHomeomorph X ℂ}
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) {x : X} (h : 1 / 4 < ‖e x‖) :
    x ∉ deletedDisk e := by
  rintro ⟨z, hz, rfl⟩
  rw [e.right_inv (quarter_disk_subset he hz)] at h
  have : ‖z‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  linarith

theorem quarter_lt_of_not_mem {e : OpenPartialHomeomorph X ℂ} {x : X} (hx : x ∈ e.source)
    (h : x ∉ deletedDisk e) : 1 / 4 < ‖e x‖ := by
  by_contra h'
  exact h ⟨e x, by simpa [Metric.mem_closedBall, dist_zero_right] using le_of_not_gt h',
    e.left_inv hx⟩

/-- The spiral arc between two points of an annulus around `0`. -/
def arc (z₀ z₁ : ℂ) (t : ℝ) : ℂ :=
  (((1 - t) * ‖z₀‖ + t * ‖z₁‖ : ℝ) : ℂ) * exp ((((1 - t) * arg z₀ + t * arg z₁ : ℝ) : ℂ) * I)

theorem arc_contDiff (z₀ z₁ : ℂ) : ContDiff ℝ 1 (arc z₀ z₁) := by
  unfold arc
  have hr : ∀ a b : ℝ, ContDiff ℝ 1 (fun t : ℝ => (1 - t) * a + t * b) := fun a b =>
    ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
  have h1 : ContDiff ℝ 1 (fun t : ℝ => (((1 - t) * ‖z₀‖ + t * ‖z₁‖ : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp (hr _ _)
  have h2 : ContDiff ℝ 1 (fun t : ℝ => (((1 - t) * arg z₀ + t * arg z₁ : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp (hr _ _)
  exact h1.mul (h2.mul contDiff_const).cexp

theorem arc_zero (z₀ z₁ : ℂ) : arc z₀ z₁ 0 = z₀ := by
  simp [arc, norm_mul_exp_arg_mul_I]

theorem arc_one (z₀ z₁ : ℂ) : arc z₀ z₁ 1 = z₁ := by
  simp [arc, norm_mul_exp_arg_mul_I]

theorem arc_norm {z₀ z₁ : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖arc z₀ z₁ t‖ = (1 - t) * ‖z₀‖ + t * ‖z₁‖ := by
  unfold arc
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg]
  exact add_nonneg (mul_nonneg (by linarith [ht.2]) (norm_nonneg _))
    (mul_nonneg ht.1 (norm_nonneg _))

/-- The annulus `1/4 < |z| < 1`. -/
def Ann (z : ℂ) : Prop := 1 / 4 < ‖z‖ ∧ ‖z‖ < 1

theorem arc_ann {z₀ z₁ : ℂ} (h₀ : Ann z₀) (h₁ : Ann z₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Ann (arc z₀ z₁ t) := by
  rw [Ann, arc_norm ht]
  obtain ⟨h0, h1⟩ := ht
  obtain ⟨a0, a1⟩ := h₀
  obtain ⟨b0, b1⟩ := h₁
  have p1 : 0 ≤ (1 - t) * (‖z₀‖ - 1 / 4) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ t * (‖z₁‖ - 1 / 4) := mul_nonneg h0 (by linarith)
  have q1 : 0 ≤ (1 - t) * (1 - ‖z₀‖) := mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ t * (1 - ‖z₁‖) := mul_nonneg h0 (by linarith)
  rcases eq_or_lt_of_le h0 with rfl | ht0
  · constructor <;> simp <;> linarith
  · have p3 : 0 < t * (‖z₁‖ - 1 / 4) := mul_pos ht0 (by linarith)
    have q3 : 0 < t * (1 - ‖z₁‖) := mul_pos ht0 (by linarith)
    constructor <;> nlinarith

/-- The arc as a piece of the marked chart. -/
def arcPiece (S : FiniteHolAtlas X) (a : S.ι)
    (hd : Metric.closedBall (0 : ℂ) 1 ⊆ (S.chart a).target) {z₀ z₁ : ℂ} (h₀ : Ann z₀)
    (h₁ : Ann z₁) : Piece S where
  index := a
  curve := arc z₀ z₁
  smooth := arc_contDiff z₀ z₁
  mem t ht := hd (by
    simpa [Metric.mem_closedBall, dist_zero_right] using (arc_ann h₀ h₁ ht).2.le)

theorem arcPiece_pt (S : FiniteHolAtlas X) (a : S.ι)
    (hd : Metric.closedBall (0 : ℂ) 1 ⊆ (S.chart a).target) {z₀ z₁ : ℂ} (h₀ : Ann z₀)
    (h₁ : Ann z₁) (t : ℝ) :
    (arcPiece S a hd h₀ h₁).pt t = (S.chart a).symm (arc z₀ z₁ t) := rfl

theorem arcPiece_mem_unitW (S : FiniteHolAtlas X) (a : S.ι)
    (hd : Metric.closedBall (0 : ℂ) 1 ⊆ (S.chart a).target) {z₀ z₁ : ℂ} (h₀ : Ann z₀)
    (h₁ : Ann z₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (arcPiece S a hd h₀ h₁).pt t ∈ unitW (S.chart a) ∧
      1 / 4 < ‖S.chart a ((arcPiece S a hd h₀ h₁).pt t)‖ := by
  have hA := arc_ann h₀ h₁ ht
  have hT : arc z₀ z₁ t ∈ (S.chart a).target :=
    hd (by simpa [Metric.mem_closedBall, dist_zero_right] using hA.2.le)
  rw [arcPiece_pt]
  refine ⟨⟨(S.chart a).map_target hT, ?_⟩, ?_⟩
  · simp only [mem_preimage, (S.chart a).right_inv hT, Metric.mem_ball, dist_zero_right]
    exact hA.2
  · rw [(S.chart a).right_inv hT]
    exact hA.1

/-! ### Periods via primitives -/

theorem period_eq_sub_of_primitive' {S : FiniteHolAtlas X} (ω : Differential S ℂ) (i : S.ι)
    {U : Set ℂ} {F : ℂ → ℂ}
    (hF : ∀ z ∈ U, HasDerivAt F (coefficient ω i z) z) (hU : U ⊆ (S.chart i).target)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U) :
    period ω i γ = F (γ 1) - F (γ 0) := by
  have hγd : ∀ x, HasDerivAt γ (deriv γ x) x := fun x =>
    ((hγ.differentiable (by norm_num)) x).hasDerivAt
  unfold period
  have hG : ContinuousOn (fun t => deriv γ t • coefficient ω i (γ t)) (Icc 0 1) :=
    hγ.continuous_deriv_one.continuousOn.smul
      ((coefficient_holomorphic ω i).continuousOn.comp hγ.continuous.continuousOn
        (fun t ht => hU (hγU t ht)))
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => F (γ t)) ?_ ?_
  · intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h := (hF (γ t) (hγU t ht)).comp t (hγd t)
    rw [smul_eq_mul, mul_comm]
    exact h
  · exact hG.intervalIntegrable_of_Icc zero_le_one

/-- A primitive of `ω` on the unit disk of a chart. -/
def prim {S : FiniteHolAtlas X} (ω : Differential S ℂ) (a : S.ι)
    (hd : Metric.closedBall (0 : ℂ) 1 ⊆ (S.chart a).target) : ℂ → ℂ :=
  (((coefficient_holomorphic ω a).mono (Metric.ball_subset_closedBall.trans hd)).isExactOn_ball
    (c := 0) (r := 1)).choose

theorem prim_spec {S : FiniteHolAtlas X} (ω : Differential S ℂ) (a : S.ι)
    (hd : Metric.closedBall (0 : ℂ) 1 ⊆ (S.chart a).target) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (prim ω a hd) (coefficient ω a z) z :=
  (((coefficient_holomorphic ω a).mono (Metric.ball_subset_closedBall.trans hd)).isExactOn_ball
    (c := 0) (r := 1)).choose_spec

/-- **The period of a piece inside the unit disk of a chart** is the difference of the primitive
at the chart coordinates of its endpoints (whatever chart the piece is written in). -/
theorem per_eq_of_unitW {S : FiniteHolAtlas X} (ω : Differential S ℂ) (a : S.ι) {F : ℂ → ℂ}
    (hF : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (coefficient ω a z) z) (P : Piece S)
    (hP : ∀ t ∈ Icc (0 : ℝ) 1, P.pt t ∈ unitW (S.chart a)) :
    P.per ω = F (S.chart a P.tgt) - F (S.chart a P.src) := by
  set T := transition S.chart P.index a with hT
  set V : Set ℂ := {z | z ∈ T.source ∧ T z ∈ Metric.ball (0 : ℂ) 1} with hVdef
  have hV : V ⊆ (S.chart P.index).target := by
    intro z hz
    have h := hz.1
    rw [hT, transition, OpenPartialHomeomorph.trans_source] at h
    exact h.1
  have hH : ∀ z ∈ V, HasDerivAt (F ∘ T) (coefficient ω P.index z) z := by
    intro z hz
    have := (hF _ hz.2).comp z (transition_hasDerivAt S.chart S.holo P.index a hz.1)
    rw [coefficient_transform ω P.index a hz.1, smul_eq_mul, mul_comm]
    exact this
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, P.curve t ∈ V := by
    intro t ht
    refine ⟨?_, (hP t ht).2⟩
    rw [hT, transition, OpenPartialHomeomorph.trans_source]
    exact ⟨P.mem ht, (hP t ht).1⟩
  unfold Piece.per
  rw [period_eq_sub_of_primitive' ω P.index hH hV P.curve P.smooth hγ]
  rfl

/-! ### Two marked charts -/

/-- Two marked charts of the atlas containing the closed unit disks, with disjoint sources. -/
structure Marking (S : FiniteHolAtlas X) where
  a₁ : S.ι
  a₂ : S.ι
  disk₁ : Metric.closedBall (0 : ℂ) 1 ⊆ (S.chart a₁).target
  disk₂ : Metric.closedBall (0 : ℂ) 1 ⊆ (S.chart a₂).target
  disj : Disjoint (S.chart a₁).source (S.chart a₂).source

namespace Marking

variable {S : FiniteHolAtlas X} (D : Marking S)

def K₁ : Set X := deletedDisk (S.chart D.a₁)
def K₂ : Set X := deletedDisk (S.chart D.a₂)
def W₁ : Set X := unitW (S.chart D.a₁)
def W₂ : Set X := unitW (S.chart D.a₂)

/-- The chart point `1/2` of the first, resp. second marked chart. -/
def c₁ : X := (S.chart D.a₁).symm (1 / 2)
def c₂ : X := (S.chart D.a₂).symm (1 / 2)

theorem half_mem {a : S.ι} (hd : Metric.closedBall (0 : ℂ) 1 ⊆ (S.chart a).target) :
    (1 / 2 : ℂ) ∈ (S.chart a).target :=
  hd (by norm_num [Metric.mem_closedBall, dist_zero_right])

theorem chart_c₁ : S.chart D.a₁ D.c₁ = 1 / 2 := (S.chart D.a₁).right_inv (half_mem D.disk₁)
theorem chart_c₂ : S.chart D.a₂ D.c₂ = 1 / 2 := (S.chart D.a₂).right_inv (half_mem D.disk₂)

theorem c₁_source : D.c₁ ∈ (S.chart D.a₁).source := (S.chart D.a₁).map_target (half_mem D.disk₁)
theorem c₂_source : D.c₂ ∈ (S.chart D.a₂).source := (S.chart D.a₂).map_target (half_mem D.disk₂)

theorem K₁_W₁ : D.K₁ ⊆ D.W₁ := deletedDisk_subset_unitW D.disk₁
theorem K₂_W₂ : D.K₂ ⊆ D.W₂ := deletedDisk_subset_unitW D.disk₂

theorem not_K₂_of_W₁ {x : X} (hx : x ∈ D.W₁) : x ∉ D.K₂ := fun h =>
  Set.disjoint_left.mp D.disj hx.1 (D.K₂_W₂ h).1

theorem not_K₁_of_W₂ {x : X} (hx : x ∈ D.W₂) : x ∉ D.K₁ := fun h =>
  Set.disjoint_left.mp D.disj (D.K₁_W₁ h).1 hx.1

theorem c₁_not_K₁ : D.c₁ ∉ D.K₁ :=
  not_mem_deletedDisk D.disk₁ (by rw [chart_c₁]; norm_num)

theorem c₂_not_K₂ : D.c₂ ∉ D.K₂ :=
  not_mem_deletedDisk D.disk₂ (by rw [chart_c₂]; norm_num)

theorem c₁_W₁ : D.c₁ ∈ D.W₁ :=
  ⟨D.c₁_source, by simp only [mem_preimage, chart_c₁]; norm_num⟩

theorem c₂_W₂ : D.c₂ ∈ D.W₂ :=
  ⟨D.c₂_source, by simp only [mem_preimage, chart_c₂]; norm_num⟩

/-- The point map: identity off the deleted disks, `Kᵢ ↦ cᵢ`. -/
def Φ (x : X) : X := if x ∈ D.K₁ then D.c₁ else if x ∈ D.K₂ then D.c₂ else x

theorem Φ_of_not {x : X} (h : x ∉ D.K₁ ∪ D.K₂) : D.Φ x = x := by
  rw [mem_union, not_or] at h
  simp [Φ, h.1, h.2]

theorem Φ_not_mem (x : X) : D.Φ x ∉ D.K₁ ∪ D.K₂ := by
  unfold Φ
  split_ifs with h1 h2
  · exact fun h => h.elim D.c₁_not_K₁ (D.not_K₂_of_W₁ D.c₁_W₁)
  · exact fun h => h.elim (D.not_K₁_of_W₂ D.c₂_W₂) D.c₂_not_K₂
  · exact fun h => h.elim h1 h2

theorem Φ_W₁ {x : X} (hx : x ∈ D.W₁) : D.Φ x ∈ D.W₁ := by
  unfold Φ
  split_ifs with h1 h2
  · exact D.c₁_W₁
  · exact absurd h2 (D.not_K₂_of_W₁ hx)
  · exact hx

theorem Φ_W₂ {x : X} (hx : x ∈ D.W₂) : D.Φ x ∈ D.W₂ := by
  unfold Φ
  split_ifs with h1 h2
  · exact absurd h1 (D.not_K₁_of_W₂ hx)
  · exact D.c₂_W₂
  · exact hx

theorem ann₁ {x : X} (hx : x ∈ D.W₁) : Ann (S.chart D.a₁ (D.Φ x)) :=
  ⟨quarter_lt_of_not_mem (D.Φ_W₁ hx).1 (fun h => D.Φ_not_mem x (Or.inl h)),
    by simpa [Metric.mem_ball, dist_zero_right] using (D.Φ_W₁ hx).2⟩

theorem ann₂ {x : X} (hx : x ∈ D.W₂) : Ann (S.chart D.a₂ (D.Φ x)) :=
  ⟨quarter_lt_of_not_mem (D.Φ_W₂ hx).1 (fun h => D.Φ_not_mem x (Or.inr h)),
    by simpa [Metric.mem_ball, dist_zero_right] using (D.Φ_W₂ hx).2⟩

/-- Pieces avoiding the deleted disks. -/
def Out (P : Piece S) : Prop := ∀ t ∈ Icc (0 : ℝ) 1, P.pt t ∉ D.K₁ ∪ D.K₂

def In₁ (P : Piece S) : Prop := ∀ t ∈ Icc (0 : ℝ) 1, P.pt t ∈ D.W₁

def In₂ (P : Piece S) : Prop := ∀ t ∈ Icc (0 : ℝ) 1, P.pt t ∈ D.W₂

/-- The replacement of a piece. -/
def repl (P : Piece S) : Piece S :=
  if D.Out P then P
  else if h₁ : D.In₁ P then
    arcPiece S D.a₁ D.disk₁ (D.ann₁ (h₁ 0 (by norm_num))) (D.ann₁ (h₁ 1 (by norm_num)))
  else if h₂ : D.In₂ P then
    arcPiece S D.a₂ D.disk₂ (D.ann₂ (h₂ 0 (by norm_num))) (D.ann₂ (h₂ 1 (by norm_num)))
  else P

def Good (P : Piece S) : Prop := D.Out P ∨ D.In₁ P ∨ D.In₂ P

theorem arc_src (a : S.ι) (hd : Metric.closedBall (0 : ℂ) 1 ⊆ (S.chart a).target) {x y : X}
    (hx : x ∈ (S.chart a).source) (h₀ : Ann (S.chart a x)) (h₁ : Ann (S.chart a y)) :
    (arcPiece S a hd h₀ h₁).src = x := by
  rw [Piece.src, arcPiece_pt, arc_zero, (S.chart a).left_inv hx]

theorem arc_tgt (a : S.ι) (hd : Metric.closedBall (0 : ℂ) 1 ⊆ (S.chart a).target) {x y : X}
    (hy : y ∈ (S.chart a).source) (h₀ : Ann (S.chart a x)) (h₁ : Ann (S.chart a y)) :
    (arcPiece S a hd h₀ h₁).tgt = y := by
  rw [Piece.tgt, arcPiece_pt, arc_one, (S.chart a).left_inv hy]

theorem repl_ends {P : Piece S} (hP : D.Good P) :
    (D.repl P).src = D.Φ P.src ∧ (D.repl P).tgt = D.Φ P.tgt := by
  unfold repl
  by_cases hO : D.Out P
  · rw [if_pos hO, D.Φ_of_not (x := P.src) (hO 0 (by norm_num)),
      D.Φ_of_not (x := P.tgt) (hO 1 (by norm_num))]
    exact ⟨rfl, rfl⟩
  rw [if_neg hO]
  by_cases h₁ : D.In₁ P
  · rw [dif_pos h₁]
    exact ⟨arc_src _ _ (D.Φ_W₁ (h₁ 0 (by norm_num))).1 _ _,
      arc_tgt _ _ (D.Φ_W₁ (h₁ 1 (by norm_num))).1 _ _⟩
  rw [dif_neg h₁]
  have h₂ : D.In₂ P := (hP.resolve_left hO).resolve_left h₁
  rw [dif_pos h₂]
  exact ⟨arc_src _ _ (D.Φ_W₂ (h₂ 0 (by norm_num))).1 _ _,
    arc_tgt _ _ (D.Φ_W₂ (h₂ 1 (by norm_num))).1 _ _⟩

theorem repl_out {P : Piece S} (hP : D.Good P) : D.Out (D.repl P) := by
  unfold repl
  by_cases hO : D.Out P
  · rw [if_pos hO]; exact hO
  rw [if_neg hO]
  by_cases h₁ : D.In₁ P
  · rw [dif_pos h₁]
    intro t ht h
    obtain ⟨hW, hq⟩ := arcPiece_mem_unitW S D.a₁ D.disk₁ _ _ ht
    rcases h with h | h
    · exact not_mem_deletedDisk D.disk₁ hq h
    · exact D.not_K₂_of_W₁ hW h
  rw [dif_neg h₁]
  have h₂ : D.In₂ P := (hP.resolve_left hO).resolve_left h₁
  rw [dif_pos h₂]
  intro t ht h
  obtain ⟨hW, hq⟩ := arcPiece_mem_unitW S D.a₂ D.disk₂ _ _ ht
  rcases h with h | h
  · exact D.not_K₁_of_W₂ hW h
  · exact not_mem_deletedDisk D.disk₂ hq h

/-- The telescoping correction. -/
def G (ω : Differential S ℂ) (x : X) : ℂ :=
  if x ∈ D.K₁ then prim ω D.a₁ D.disk₁ (S.chart D.a₁ x) - prim ω D.a₁ D.disk₁ (S.chart D.a₁ D.c₁)
  else if x ∈ D.K₂ then
    prim ω D.a₂ D.disk₂ (S.chart D.a₂ x) - prim ω D.a₂ D.disk₂ (S.chart D.a₂ D.c₂)
  else 0

theorem G_of_not (ω : Differential S ℂ) {x : X} (h : x ∉ D.K₁ ∪ D.K₂) : D.G ω x = 0 := by
  rw [mem_union, not_or] at h
  simp [G, h.1, h.2]

theorem G_W₁ (ω : Differential S ℂ) {x : X} (hx : x ∈ D.W₁) :
    D.G ω x = prim ω D.a₁ D.disk₁ (S.chart D.a₁ x) -
      prim ω D.a₁ D.disk₁ (S.chart D.a₁ (D.Φ x)) := by
  unfold G Φ
  by_cases h1 : x ∈ D.K₁
  · simp [h1]
  · simp [h1, D.not_K₂_of_W₁ hx]

theorem G_W₂ (ω : Differential S ℂ) {x : X} (hx : x ∈ D.W₂) :
    D.G ω x = prim ω D.a₂ D.disk₂ (S.chart D.a₂ x) -
      prim ω D.a₂ D.disk₂ (S.chart D.a₂ (D.Φ x)) := by
  unfold G Φ
  have h1 := D.not_K₁_of_W₂ hx
  by_cases h2 : x ∈ D.K₂
  · simp [h1, h2]
  · simp [h1, h2]

theorem repl_per (ω : Differential S ℂ) {P : Piece S} (hP : D.Good P) :
    (D.repl P).per ω = P.per ω - (D.G ω P.tgt - D.G ω P.src) := by
  have hends := D.repl_ends hP
  unfold repl at hends ⊢
  by_cases hO : D.Out P
  · rw [if_pos hO, D.G_of_not ω (x := P.tgt) (hO 1 (by norm_num)),
      D.G_of_not ω (x := P.src) (hO 0 (by norm_num))]
    ring
  rw [if_neg hO] at hends ⊢
  by_cases h₁ : D.In₁ P
  · rw [dif_pos h₁] at hends ⊢
    have hnew := per_eq_of_unitW ω D.a₁ (prim_spec ω D.a₁ D.disk₁)
      (arcPiece S D.a₁ D.disk₁ (D.ann₁ (h₁ 0 (by norm_num))) (D.ann₁ (h₁ 1 (by norm_num))))
      (fun t ht => (arcPiece_mem_unitW S D.a₁ D.disk₁ _ _ ht).1)
    have hold := per_eq_of_unitW ω D.a₁ (prim_spec ω D.a₁ D.disk₁) P h₁
    rw [hnew, hold, hends.1, hends.2, D.G_W₁ ω (x := P.tgt) (h₁ 1 (by norm_num)),
      D.G_W₁ ω (x := P.src) (h₁ 0 (by norm_num))]
    ring
  rw [dif_neg h₁] at hends ⊢
  have h₂ : D.In₂ P := (hP.resolve_left hO).resolve_left h₁
  rw [dif_pos h₂] at hends ⊢
  have hnew := per_eq_of_unitW ω D.a₂ (prim_spec ω D.a₂ D.disk₂)
    (arcPiece S D.a₂ D.disk₂ (D.ann₂ (h₂ 0 (by norm_num))) (D.ann₂ (h₂ 1 (by norm_num))))
    (fun t ht => (arcPiece_mem_unitW S D.a₂ D.disk₂ _ _ ht).1)
  have hold := per_eq_of_unitW ω D.a₂ (prim_spec ω D.a₂ D.disk₂) P h₂
  rw [hnew, hold, hends.1, hends.2, D.G_W₂ ω (x := P.tgt) (h₂ 1 (by norm_num)),
    D.G_W₂ ω (x := P.src) (h₂ 0 (by norm_num))]
  ring

end Marking

/-! ### Pieces in an open subset -/

theorem openAtlas_target' (S : FiniteHolAtlas X) (U : Opens X) (hU : Nonempty U) (i : S.ι) :
    ((openAtlas S U hU).chart i).target = (S.chart i).target ∩ (S.chart i).symm ⁻¹' U := by
  change ((S.chart i).subtypeRestr hU).target = _
  rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
    Opens.openPartialHomeomorphSubtypeCoe_target]

/-- A piece of `S` lying in `U`, as a piece of the restricted atlas. -/
def liftPiece {S : FiniteHolAtlas X} {U : Opens X} (hU : Nonempty U) (P : Piece S)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, P.pt t ∈ U) : Piece (openAtlas S U hU) where
  index := P.index
  curve := P.curve
  smooth := P.smooth
  mem t ht := by
    rw [openAtlas_target']
    exact ⟨P.mem ht, h t ht⟩

theorem liftPiece_pt {S : FiniteHolAtlas X} {U : Opens X} (hU : Nonempty U) (P : Piece S)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, P.pt t ∈ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (((liftPiece hU P h).pt t : U) : X) = P.pt t :=
  (S.chart P.index).subtypeRestr_symm_apply hU ((liftPiece hU P h).mem ht)

/-- The total lift (a constant piece for pieces not in `U`). -/
def lift {S : FiniteHolAtlas X} {U : Opens X} (hU : Nonempty U) (P : Piece S) :
    Piece (openAtlas S U hU) :=
  if h : ∀ t ∈ Icc (0 : ℝ) 1, P.pt t ∈ U then liftPiece hU P h
  else Piece.const _ (Classical.choice hU)

/-- The point map into `U`. -/
def toU {U : Opens X} (hU : Nonempty U) (x : X) : U :=
  if h : x ∈ U then ⟨x, h⟩ else Classical.choice hU

theorem lift_ends {S : FiniteHolAtlas X} {U : Opens X} (hU : Nonempty U) {P : Piece S}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, P.pt t ∈ U) :
    (lift hU P).src = toU hU P.src ∧ (lift hU P).tgt = toU hU P.tgt := by
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  unfold lift toU
  rw [dif_pos h]
  refine ⟨?_, ?_⟩
  · rw [dif_pos (show P.src ∈ U from h0)]
    exact Subtype.ext (liftPiece_pt hU P h (by norm_num))
  · rw [dif_pos (show P.tgt ∈ U from h1)]
    exact Subtype.ext (liftPiece_pt hU P h (by norm_num))

theorem lift_per {S : FiniteHolAtlas X} {U : Opens X} (hU : Nonempty U) {P : Piece S}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, P.pt t ∈ U) (ω : Differential S ℂ) :
    (lift hU P).per (Differentials.restrict ω U hU) = P.per ω := by
  unfold lift
  rw [dif_pos h]
  rfl

/-! ### The general deformation -/

variable [T2Space X]

/-- **Moving a closed chart chain off two marked deleted disks.** -/
theorem exists_exterior_chain {S : FiniteHolAtlas X} (D : Marking S) (U : Opens X)
    (hU : Nonempty U) (hUe : ∀ x, x ∈ U ↔ x ∉ D.K₁ ∪ D.K₂) {n : ℕ} (C : ChartChain S n)
    (hC : C.finish = C.start) :
    ∃ (n' : ℕ) (C' : ChartChain (openAtlas S U hU) n'),
      C'.finish = C'.start ∧
        ∀ ω : Differential S ℂ, C'.integral (Differentials.restrict ω U hU) = C.integral ω := by
  set s := C.start
  -- step 0: the list of pieces
  have hp₀ : IsPath (ofChain C) s s := by
    have := isPath_ofChain C
    rwa [hC] at this
  -- step 1: fine subdivision
  set O : Fin 3 → Set X := ![(D.K₁ ∪ D.K₂)ᶜ, D.W₁, D.W₂] with hOdef
  have hK₁ : IsClosed D.K₁ := (deletedDisk_compact _ D.disk₁).isClosed
  have hK₂ : IsClosed D.K₂ := (deletedDisk_compact _ D.disk₂).isClosed
  have hO : ∀ i, IsOpen (O i) := by
    intro i
    fin_cases i
    · exact (hK₁.union hK₂).isOpen_compl
    · exact isOpen_unitW _
    · exact isOpen_unitW _
  have hcov : ∀ x, ∃ i, x ∈ O i := by
    intro x
    by_cases h : x ∈ D.K₁ ∪ D.K₂
    · rcases h with h | h
      · exact ⟨1, D.K₁_W₁ h⟩
      · exact ⟨2, D.K₂_W₂ h⟩
    · exact ⟨0, h⟩
  let m : Piece S → ℕ := fun P => (Piece.exists_fine_subdivision O hO hcov P).choose
  have hm := fun P : Piece S => (Piece.exists_fine_subdivision O hO hcov P).choose_spec
  set l₁ := (ofChain C).flatMap (fun P => P.subList (m P)) with hl₁
  have hp₁ : IsPath l₁ s s := hp₀.flatMap _ (fun P => P.isPath_subList (m P))
  have hper₁ : ∀ ω, listPer l₁ ω = C.integral ω := fun ω => by
    rw [hl₁, listPer_flatMap _ _ ω (fun P => P.listPer_subList (m P) ω), listPer_ofChain]
  have hgood : ∀ Q ∈ l₁, D.Good Q := by
    intro Q hQ
    rw [hl₁, List.mem_flatMap] at hQ
    obtain ⟨P, -, hQP⟩ := hQ
    obtain ⟨i, hi⟩ := hm P Q hQP
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  -- step 2: replace the pieces near the disks
  set l₂ := l₁.map D.repl with hl₂
  have hp₂ : IsPath l₂ (D.Φ s) (D.Φ s) :=
    hp₁.map D.repl D.Φ (fun P hP => D.repl_ends (hgood P hP))
  have hper₂ : ∀ ω, listPer l₂ ω = C.integral ω := fun ω => by
    rw [hl₂, hp₁.listPer_map ω D.repl ω (D.G ω) (fun P hP => D.repl_per ω (hgood P hP)),
      hper₁]
    ring
  have hout : ∀ Q ∈ l₂, ∀ t ∈ Icc (0 : ℝ) 1, Q.pt t ∈ U := by
    intro Q hQ t ht
    rw [hl₂, List.mem_map] at hQ
    obtain ⟨P, hP, rfl⟩ := hQ
    exact (hUe _).mpr (D.repl_out (hgood P hP) t ht)
  -- step 3: lift to the exterior atlas and close up with a constant piece
  set l₃ := l₂.map (lift hU) with hl₃
  set y : U := toU hU (D.Φ s)
  have hp₃ : IsPath l₃ y y := hp₂.map (lift hU) (toU hU) (fun P hP => lift_ends hU (hout P hP))
  have hper₃ : ∀ ω, listPer l₃ (Differentials.restrict ω U hU) = C.integral ω := fun ω => by
    rw [hl₃, hp₂.listPer_map ω (lift hU) (Differentials.restrict ω U hU) (fun _ => 0)
      (fun P hP => by rw [lift_per hU (hout P hP)]; ring), hper₂]
    ring
  set P₀ := Piece.const (openAtlas S U hU) y
  have hp : IsPath (P₀ :: l₃) y y :=
    IsPath.cons (Piece.const_src y).symm (by rw [Piece.const_tgt]; exact hp₃)
  refine ⟨l₃.length, chainOf P₀ l₃ hp, by rw [chainOf_finish, chainOf_start], fun ω => ?_⟩
  rw [chainOf_integral]
  simp only [listPer, List.map_cons, List.sum_cons] at hper₃ ⊢
  rw [Piece.const_per, zero_add, hper₃]

/-- **The residual `ChainDeformation` holds.** -/
theorem chainDeformation : LiftCompletion.ChainDeformation := by
  intro X _ _ S B e₁ e₂ h₁ h₂ n C hC
  exact exists_exterior_chain
    { a₁ := e₁, a₂ := e₂
      disk₁ := h₁ ▸ B.first_disk
      disk₂ := h₂ ▸ B.second_disk
      disj := by rw [h₁, h₂]; exact B.disjoint } B.exterior B.exterior_nonempty
    (fun x => by
      show x ∈ (deletedDisk B.first ∪ deletedDisk B.second)ᶜ ↔
        x ∉ deletedDisk (S.chart e₁) ∪ deletedDisk (S.chart e₂)
      rw [h₁, h₂]
      rfl) C hC

end ArithCoh.Jorgenson.Degeneration.ChainDeformation
