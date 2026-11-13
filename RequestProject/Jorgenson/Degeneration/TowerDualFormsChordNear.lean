module

public import RequestProject.Jorgenson.Degeneration.TowerDualChord
public import RequestProject.Theta.Surface.ChordRealize

/-!
# Route D (N10): near chord realization

**`chordRealizable_near`**: a chart loop `γ` whose image lies in an open set `U` has the
holomorphic periods of a closed chord loop `Γ` whose chord cutoff supports (`chordSupport Γ`) lie
in `U`. (Theta's `chordRealizable`, with the finite cover of the compact image by chart discs whose
doubles map into `U`: `exists_finite_cover_near`.)

**`chordSupportDual_of_near`**: hence, if the image of the new B-loop misses the (closed) images
of the old loops, Codex's loops have a `ChordSupportDual`.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory Metric
open scoped Topology ContDiff
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerDualForms

open ArithCoh.Theta ArithCoh.Jorgenson.Degeneration.TowerFay2
  ArithCoh.Jorgenson.Degeneration.TowerDual

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-- The image of a chart chain is compact. -/
theorem isCompact_chainImage {n : ℕ} (C : ChartChain S n) : IsCompact (chainImage C) := by
  refine isCompact_iUnion fun k => isCompact_Icc.image_of_continuousOn ?_
  refine (S.chart (C.index k)).continuousOn_symm.comp (C.smooth k).continuous.continuousOn ?_
  intro t ht
  exact C.mem k (by rwa [uIcc_of_le zero_le_one])

/-- A chart disc whose double maps into an open set `U ∋ x`. -/
theorem exists_chartBall_near {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ B : ChartBall S, x ∈ B.V ∧ (S.chart B.i).symm '' closedBall B.c (2 * B.r) ⊆ U := by
  obtain ⟨i, hi⟩ := S.cover x
  have hO : IsOpen ((S.chart i).target ∩ (S.chart i).symm ⁻¹' U) :=
    (S.chart i).continuousOn_symm.isOpen_inter_preimage (S.chart i).open_target hU
  have hmem : S.chart i x ∈ (S.chart i).target ∩ (S.chart i).symm ⁻¹' U :=
    ⟨(S.chart i).map_source hi, by rw [mem_preimage, (S.chart i).left_inv hi]; exact hx⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _ hmem
  have hsub : closedBall (S.chart i x) (2 * (ε / 4)) ⊆ ball (S.chart i x) ε :=
    closedBall_subset_ball (by linarith)
  refine ⟨⟨i, S.chart i x, ε / 4, by positivity, (hsub.trans hball).trans inter_subset_left⟩,
    ⟨hi, mem_ball_self (by positivity)⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ((hsub.trans hball) hw).2

open scoped Classical in
/-- A finite cover of a compact `K ⊆ U` by chart discs whose doubles map into `U`. -/
theorem exists_finite_cover_near {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ t : Finset (ChartBall S), (∀ B ∈ t, (S.chart B.i).symm '' closedBall B.c (2 * B.r) ⊆ U) ∧
      ∀ x ∈ K, ∃ B ∈ t, x ∈ B.V := by
  have hex : ∀ x : K, ∃ B : ChartBall S, (x : M) ∈ B.V ∧
      (S.chart B.i).symm '' closedBall B.c (2 * B.r) ⊆ U := fun x =>
    exists_chartBall_near hU (hKU x.2)
  choose Bx hBx hBU using hex
  obtain ⟨t', ht'⟩ := hK.elim_finite_subcover (fun x : K => (Bx x).V) (fun x => (Bx x).isOpen_V)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hBx ⟨x, hx⟩⟩)
  refine ⟨t'.image Bx, ?_, fun x hx => ?_⟩
  · intro B hB
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hB
    exact hBU y
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht' hx)
    exact ⟨Bx y, Finset.mem_image_of_mem _ hy, hxy⟩

variable [CompactSpace M] [T2Space M]

/-- **N10: near chord realization.** -/
theorem chordRealizable_near (γ : ChartLoop S) {U : Set M} (hU : IsOpen U)
    (himg : chainImage γ.chain ⊆ U) :
    ∃ Γ : ChordLoop S, Γ.chordPeriodL = chainIntegral S γ ∧ chordSupport Γ ⊆ U := by
  obtain ⟨t, htU, hcov⟩ := exists_finite_cover_near (S := S) (isCompact_chainImage γ.chain) hU himg
  set C := γ.chain
  -- Lebesgue numbers, one per segment
  have hleb : ∀ k, ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∃ B ∈ t, ∀ v ∈ ball u δ,
      C.curve k v ∈ (S.chart (C.index k)).target ∧ (S.chart (C.index k)).symm (C.curve k v) ∈ B.V := by
    intro k
    set O : {B // B ∈ t} → Set ℝ := fun B =>
      C.curve k ⁻¹' ((S.chart (C.index k)).target ∩ (S.chart (C.index k)).symm ⁻¹' B.1.V)
    have hO : ∀ B, IsOpen (O B) := fun B => ((S.chart (C.index k)).continuousOn_symm.isOpen_inter_preimage
      (S.chart (C.index k)).open_target B.1.isOpen_V).preimage (C.smooth k).continuous
    have hcovI : Icc (0 : ℝ) 1 ⊆ ⋃ B, O B := by
      intro s hs
      have hγs : C.curve k s ∈ (S.chart (C.index k)).target := C.mem k (by rwa [uIcc_of_le zero_le_one])
      obtain ⟨B, hB, hx⟩ := hcov ((S.chart (C.index k)).symm (C.curve k s))
        (mem_iUnion.2 ⟨k, s, hs, rfl⟩)
      exact mem_iUnion.2 ⟨⟨B, hB⟩, hγs, hx⟩
    obtain ⟨δ, hδ, hl⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hO hcovI
    exact ⟨δ, hδ, fun u hu => by
      obtain ⟨B, hB⟩ := hl u hu
      exact ⟨B.1, B.2, fun v hv => hB hv⟩⟩
  choose δ hδ hlebδ using hleb
  set δ₀ := Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ δ
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff _).2 fun k _ => hδ k
  have hδ₀le : ∀ k, δ₀ ≤ δ k := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ₀
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  -- the grid
  set τ : ℕ → ℝ := fun s => (s : ℝ) / (N + 1)
  have hτmem : ∀ s, s ≤ N + 1 → τ s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by positivity, (div_le_one hN1).2 (by exact_mod_cast hs)⟩
  -- the balls of the pieces
  have hpiece : ∀ (k : Fin (γ.len + 1)) (s : Fin (N + 1)), ∃ B ∈ t, ∀ v ∈ uIcc (τ s) (τ (s + 1)),
      C.curve k v ∈ (S.chart (C.index k)).target ∧ (S.chart (C.index k)).symm (C.curve k v) ∈ B.V := by
    intro k s
    obtain ⟨B, hB, hB'⟩ := hlebδ k (τ s) (hτmem s (by omega))
    refine ⟨B, hB, fun v hv => hB' v ?_⟩
    rw [uIcc_of_le (by simp only [τ]; gcongr; simp)] at hv
    rw [mem_ball, Real.dist_eq, abs_lt]
    have h1 : τ (s + 1) - τ s = 1 / (N + 1) := by simp only [τ]; push_cast; ring
    have h2 : (1 : ℝ) / (N + 1) < δ k :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) (hN.trans_le (hδ₀le k))
    constructor <;> linarith [hv.1, hv.2]
  choose B hBt hB using hpiece
  -- points
  set pt : Fin (γ.len + 1) → ℕ → M := fun k s => (S.chart (C.index k)).symm (C.curve k (τ s))
  set x : Fin (γ.len + 1) × Fin (N + 1) → M := fun p => pt p.1 p.2.val
  have hxV : ∀ p : Fin (γ.len + 1) × Fin (N + 1), x p ∈ (B p.1 p.2).V := fun p =>
    (hB p.1 p.2 _ left_mem_uIcc).2
  have hendV : ∀ p : Fin (γ.len + 1) × Fin (N + 1), pt p.1 (p.2.val + 1) ∈ (B p.1 p.2).V := fun p =>
    (hB p.1 p.2 _ right_mem_uIcc).2
  -- the end point of a piece is the next start point
  have hnext : ∀ p : Fin (γ.len + 1) × Fin (N + 1), pt p.1 (p.2.val + 1) = x (succP p) := by
    rintro ⟨k, s⟩
    simp only [succP]
    by_cases hs : s.val < N
    · rw [if_pos hs]
      simp only [x]
      rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; omega)]
    · rw [if_neg hs]
      have hsN : s.val = N := by have := s.isLt; omega
      have hτ1 : τ (s.val + 1) = 1 := by simp only [τ, hsN]; push_cast; field_simp
      have hτ0 : τ ((0 : Fin (N + 1)).val) = 0 := by simp [τ]
      simp only [x, pt, hτ1, hτ0]
      by_cases hk : k.val < γ.len
      · set k' : Fin γ.len := ⟨k.val, hk⟩
        have hkc : k = k'.castSucc := Fin.ext rfl
        have hks : k + 1 = k'.succ := Fin.ext (by
          rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; omega)]; rfl)
        rw [hks, hkc]
        exact C.join k'
      · have hkl : k = Fin.last γ.len := Fin.ext (by have := k.isLt; simp; omega)
        rw [hkl, Fin.last_add_one]
        have := γ.closed
        unfold ChartChain.finish ChartChain.start at this
        exact this
  have hxnext : ∀ p : Fin (γ.len + 1) × Fin (N + 1), x (succP p) ∈ (B p.1 p.2).V :=
    fun p => hnext p ▸ hendV p
  -- the chord loop
  let Γ : ChordLoop S :=
    { ι := Fin (γ.len + 1) × Fin (N + 1)
      next := succPEquiv γ.len N
      seg := fun p => (B p.1 p.2).chord (a := S.chart (B p.1 p.2).i (x p))
        (b := S.chart (B p.1 p.2).i (x (succP p))) (hxV p).2 (hxnext p).2
      join := fun p => by
        change (S.chart (B p.1 p.2).i).symm (S.chart (B p.1 p.2).i (x (succP p))) =
          (S.chart (B (succP p).1 (succP p).2).i).symm
            (S.chart (B (succP p).1 (succP p).2).i (x (succP p)))
        rw [(S.chart _).left_inv (hxnext p).1, (S.chart _).left_inv (hxV (succP p)).1] }
  refine ⟨Γ, LinearMap.ext fun g => ?_, ?_⟩
  swap
  · intro y hy
    obtain ⟨p, hp⟩ := mem_iUnion.1 hy
    obtain ⟨w, hw, rfl⟩ := hp
    have hw' : w ∈ closedBall (B p.1 p.2).c (2 * (B p.1 p.2).r) := by
      change w ∈ tsupport (fun z => (B p.1 p.2).bump z) at hw
      rwa [(B p.1 p.2).bump.tsupport_eq] at hw
    exact htU _ (hBt p.1 p.2) ⟨w, hw', rfl⟩
  -- periods: chords
  have hchord : Γ.chordPeriodL g = ∑ p : Fin (γ.len + 1) × Fin (N + 1),
      ((B p.1 p.2).ptPsi (x (succP p)) g - (B p.1 p.2).ptPsi (x p) g) := by
    change Γ.chordPeriod g = _
    unfold ChordLoop.chordPeriod
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (B p.1 p.2).chord_period (hxV p).2 (hxnext p).2 g
  -- periods: pieces
  have hseg : ∀ k : Fin (γ.len + 1), period (holFormToDifferential S g) (C.index k) (C.curve k) =
      ∑ s : Fin (N + 1), ((B k s).ptPsi (pt k (s.val + 1)) g - (B k s).ptPsi (pt k s.val) g) := by
    intro k
    have hint : ∀ s < N + 1, IntervalIntegrable (fun v => deriv (C.curve k) v • g.1 (C.index k) (C.curve k v))
        MeasureTheory.volume (τ s) (τ (s + 1)) := fun s hs =>
      segIntegral_integrable (C.index k) (C.curve k) (C.smooth k) (C.mem k) g (hτmem s hs.le)
        (hτmem (s + 1) hs)
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
    have hτ0 : τ 0 = 0 := by simp [τ]
    have hτN : τ (N + 1) = 1 := by simp only [τ]; push_cast; field_simp
    rw [hτ0, hτN] at hsum
    rw [period]
    simp only [coefficient_holFormToDifferential]
    rw [← hsum, ← Fin.sum_univ_eq_sum_range (fun s => ∫ v in τ s..τ (s + 1),
      deriv (C.curve k) v • g.1 (C.index k) (C.curve k v))]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact segIntegral_short (C.index k) (C.curve k) (C.smooth k) (C.mem k) (B k s)
      (hτmem _ s.isLt.le) (hτmem _ (by have := s.isLt; omega)) (fun v hv => (hB k s v hv).2) g
  rw [hchord, chainIntegral_apply, ChartChain.integral, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hseg k]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hnext (k, s)]


/-- **N11 (generic form)**: if the image of the new B-loop misses the images of the old loops,
the loops have a `ChordSupportDual` (a chord loop realizing `bNew` whose cutoffs miss the old
loops). -/
theorem chordSupportDual_of_disjoint {ι : Type} [Fintype ι] [DecidableEq ι]
    (γ : (ι ⊕ Unit) ⊕ (ι ⊕ Unit) → ChartLoop S)
    (h : ∀ x, Disjoint (chainImage (γ bnew).chain) (chainImage (γ (old x)).chain)) :
    Nonempty (ChordSupportDual γ) := by
  set U : Set M := (⋃ x, chainImage (γ (old x)).chain)ᶜ
  have hU : IsOpen U := (isClosed_iUnion_of_finite fun x =>
    (isCompact_chainImage (γ (old x)).chain).isClosed).isOpen_compl
  have himg : chainImage (γ bnew).chain ⊆ U := fun y hy hy' => by
    obtain ⟨x, hx⟩ := mem_iUnion.1 hy'
    exact Set.disjoint_left.1 (h x) hy hx
  obtain ⟨Γ, hΓ, hsupp⟩ := chordRealizable_near (γ bnew) hU himg
  refine ⟨⟨Γ, hΓ, fun x => Set.disjoint_left.2 fun y hy hy' => hsupp hy' ?_⟩⟩
  exact mem_iUnion.2 ⟨x, hy⟩

end ArithCoh.Jorgenson.Degeneration.TowerDualForms
