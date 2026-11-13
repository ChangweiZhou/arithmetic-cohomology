module

public import RequestProject.Jorgenson.Degeneration.TowerChordOpenRecip
public import RequestProject.Jorgenson.Degeneration.TowerDualFormsChordNear

/-!
# Route D §5: near chord realization of an **open** chart chain

**`chordRealizable_open_near`** (the open-path version of `chordRealizable_near`): a chart chain
`C` (not necessarily closed) whose image lies in an open set `U` is realized by finitely many chart
chords with

* the same holomorphic periods (`Σ (b − a) ∫ g(segPt) = ∫_C g`);
* cutoff supports in `U`;
* boundary multiplicities `[v = C.finish] − [v = C.start]`.

Chords from finitely many such realizations add up (`HasBoundary.sum`), which builds open chord
paths (`ChordPath.ofBoundary`).
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory Metric
open scoped Topology ContDiff

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerChordOpen

open ArithCoh.Theta ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.TowerFay2
  ArithCoh.Jorgenson.Degeneration.TowerDualForms

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M}

open scoped Classical in
/-- A finite family of chords has boundary `[v = b] − [v = a]`. -/
def HasBoundary {ι : Type} [Fintype ι] (seg : ι → ChartSeg S) (a b : M) : Prop :=
  ∀ v, ∑ k, (seg k).ord v = (if v = b then 1 else 0) - (if v = a then 1 else 0)

/-- The holomorphic period of a finite family of chords. -/
def chordsPeriod {ι : Type} [Fintype ι] (seg : ι → ChartSeg S) (g : holForms S) : ℂ :=
  ∑ k, ((seg k).b - (seg k).a) * ∫ t in (0 : ℝ)..1, g.1 (seg k).i (segPt (seg k).a (seg k).b t)

/-- The union of the cutoff supports. -/
def chordsSupp {ι : Type} (seg : ι → ChartSeg S) : Set M := ⋃ k, (seg k).Kset

theorem HasBoundary.sum {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {s₁ : ι₁ → ChartSeg S}
    {s₂ : ι₂ → ChartSeg S} {a b c : M} (h₁ : HasBoundary s₁ a b) (h₂ : HasBoundary s₂ b c) :
    HasBoundary (Sum.elim s₁ s₂) a c := by
  intro v
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [h₁ v, h₂ v]
  ring

theorem chordsPeriod_sum {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (s₁ : ι₁ → ChartSeg S)
    (s₂ : ι₂ → ChartSeg S) (g : holForms S) :
    chordsPeriod (Sum.elim s₁ s₂) g = chordsPeriod s₁ g + chordsPeriod s₂ g := by
  rw [chordsPeriod, Fintype.sum_sum_type]
  rfl

theorem chordsSupp_sum {ι₁ ι₂ : Type} (s₁ : ι₁ → ChartSeg S) (s₂ : ι₂ → ChartSeg S) :
    chordsSupp (Sum.elim s₁ s₂) = chordsSupp s₁ ∪ chordsSupp s₂ := by
  ext x
  simp only [chordsSupp, mem_iUnion, mem_union, Sum.exists, Sum.elim_inl, Sum.elim_inr]

variable [T2Space M]

/-- **An open chord path from a family of chords with boundary `[v = q₁] − [v = q₂]`.** -/
def _root_.ArithCoh.Theta.ChordPath.ofBoundary {ι : Type} [Fintype ι] (seg : ι → ChartSeg S)
    {q₂ q₁ : M} (hne : q₂ ≠ q₁) (h : HasBoundary seg q₂ q₁) : ChordPath S where
  ι := ι
  seg := seg
  src := q₂
  tgt := q₁
  src_ne := hne
  ord_sum := h

theorem pathPeriod_ofBoundary {ι : Type} [Fintype ι] (seg : ι → ChartSeg S) {q₂ q₁ : M}
    (hne : q₂ ≠ q₁) (h : HasBoundary seg q₂ q₁) (g : holForms S) :
    pathPeriod (ChordPath.ofBoundary seg hne h) g = chordsPeriod seg g := rfl

theorem supp_ofBoundary {ι : Type} [Fintype ι] (seg : ι → ChartSeg S) {q₂ q₁ : M}
    (hne : q₂ ≠ q₁) (h : HasBoundary seg q₂ q₁) :
    (ChordPath.ofBoundary seg hne h).supp = chordsSupp seg := rfl

variable [CompactSpace M]

/-- **Near chord realization of an open chart chain.** -/
theorem chordRealizable_open_near {n : ℕ} (C : ChartChain S n) {U : Set M} (hU : IsOpen U)
    (himg : chainImage C ⊆ U) :
    ∃ (ι : Type) (_ : Fintype ι) (seg : ι → ChartSeg S),
      (∀ g, chordsPeriod seg g = C.integral (holFormToDifferential S g)) ∧
      chordsSupp seg ⊆ U ∧ HasBoundary seg C.start C.finish := by
  classical
  obtain ⟨t, htU, hcov⟩ := exists_finite_cover_near (S := S) (isCompact_chainImage C) hU himg
  have hleb : ∀ k, ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∃ B ∈ t, ∀ v ∈ ball u δ,
      C.curve k v ∈ (S.chart (C.index k)).target ∧
        (S.chart (C.index k)).symm (C.curve k v) ∈ B.V := by
    intro k
    set O : {B // B ∈ t} → Set ℝ := fun B =>
      C.curve k ⁻¹' ((S.chart (C.index k)).target ∩ (S.chart (C.index k)).symm ⁻¹' B.1.V)
    have hO : ∀ B, IsOpen (O B) := fun B =>
      ((S.chart (C.index k)).continuousOn_symm.isOpen_inter_preimage
        (S.chart (C.index k)).open_target B.1.isOpen_V).preimage (C.smooth k).continuous
    have hcovI : Icc (0 : ℝ) 1 ⊆ ⋃ B, O B := by
      intro s hs
      have hγs : C.curve k s ∈ (S.chart (C.index k)).target :=
        C.mem k (by rwa [uIcc_of_le zero_le_one])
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
  set τ : ℕ → ℝ := fun s => (s : ℝ) / (N + 1)
  have hτmem : ∀ s, s ≤ N + 1 → τ s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by positivity, (div_le_one hN1).2 (by exact_mod_cast hs)⟩
  have hpiece : ∀ (k : Fin (n + 1)) (s : Fin (N + 1)), ∃ B ∈ t, ∀ v ∈ uIcc (τ s) (τ (s + 1)),
      C.curve k v ∈ (S.chart (C.index k)).target ∧
        (S.chart (C.index k)).symm (C.curve k v) ∈ B.V := by
    intro k s
    obtain ⟨B, hB, hB'⟩ := hlebδ k (τ s) (hτmem s (by omega))
    refine ⟨B, hB, fun v hv => hB' v ?_⟩
    rw [uIcc_of_le (by simp only [τ]; gcongr; simp)] at hv
    rw [mem_ball, Real.dist_eq, abs_lt]
    have h1 : τ (s + 1) - τ s = 1 / (N + 1) := by simp only [τ]; push_cast; ring
    have h2 : (1 : ℝ) / (N + 1) < δ k :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith))
        (hN.trans_le (hδ₀le k))
    constructor <;> linarith [hv.1, hv.2]
  choose B hBt hB using hpiece
  set pt : Fin (n + 1) → ℕ → M := fun k s => (S.chart (C.index k)).symm (C.curve k (τ s))
  set x : Fin (n + 1) × Fin (N + 1) → M := fun p => pt p.1 p.2.val
  set y : Fin (n + 1) × Fin (N + 1) → M := fun p => pt p.1 (p.2.val + 1)
  have hxV : ∀ p : Fin (n + 1) × Fin (N + 1), x p ∈ (B p.1 p.2).V := fun p =>
    (hB p.1 p.2 _ left_mem_uIcc).2
  have hyV : ∀ p : Fin (n + 1) × Fin (N + 1), y p ∈ (B p.1 p.2).V := fun p =>
    (hB p.1 p.2 _ right_mem_uIcc).2
  set plast : Fin (n + 1) × Fin (N + 1) := (Fin.last n, Fin.last N)
  have hτ1 : τ (N + 1) = 1 := by simp only [τ]; push_cast; field_simp
  have hτ0 : τ 0 = 0 := by simp [τ]
  -- the end of a non-final piece is the next start point
  have hnext : ∀ p, p ≠ plast → y p = x (succP p) := by
    rintro ⟨k, s⟩ hp
    simp only [succP]
    by_cases hs : s.val < N
    · rw [if_pos hs]
      simp only [x, y]
      rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; omega)]
    · rw [if_neg hs]
      have hsN : s.val = N := by have := s.isLt; omega
      have hk : k.val < n := by
        by_contra hk
        apply hp
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · show k.val = (Fin.last n).val
          have := k.isLt; simp only [Fin.val_last]; omega
        · show s.val = (Fin.last N).val
          simp [hsN]
      simp only [x, y, pt, hsN, hτ1]
      have : ((0 : Fin (N + 1)) : ℕ) = 0 := rfl
      rw [this, hτ0]
      set k' : Fin n := ⟨k.val, hk⟩
      have hkc : k = k'.castSucc := Fin.ext rfl
      have hks : k + 1 = k'.succ := Fin.ext (by
        rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; omega)]; rfl)
      rw [hks, hkc]
      exact C.join k'
  have hylast : y plast = C.finish := by
    simp only [y, pt, plast, Fin.val_last, hτ1]
    rfl
  have hxfirst : x (succP plast) = C.start := by
    have : succP plast = (0, 0) := by
      simp only [succP, plast, Fin.val_last, lt_irrefl, if_false, Fin.last_add_one]
    rw [this]
    simp only [x, pt]
    rw [show ((0 : Fin (N + 1)) : ℕ) = 0 from rfl, hτ0]
    rfl
  let seg : Fin (n + 1) × Fin (N + 1) → ChartSeg S := fun p =>
    (B p.1 p.2).chord (a := S.chart (B p.1 p.2).i (x p)) (b := S.chart (B p.1 p.2).i (y p))
      (hxV p).2 (hyV p).2
  have hstart : ∀ p, (seg p).start = x p := fun p =>
    (S.chart (B p.1 p.2).i).left_inv (hxV p).1
  have hstop : ∀ p, (seg p).stop = y p := fun p =>
    (S.chart (B p.1 p.2).i).left_inv (hyV p).1
  refine ⟨Fin (n + 1) × Fin (N + 1), inferInstance, seg, fun g => ?_, ?_, fun v => ?_⟩
  · -- periods
    have hchord : chordsPeriod seg g = ∑ p : Fin (n + 1) × Fin (N + 1),
        ((B p.1 p.2).ptPsi (y p) g - (B p.1 p.2).ptPsi (x p) g) := by
      unfold chordsPeriod
      refine Finset.sum_congr rfl fun p _ => ?_
      exact (B p.1 p.2).chord_period (hxV p).2 (hyV p).2 g
    have hseg : ∀ k : Fin (n + 1), period (holFormToDifferential S g) (C.index k) (C.curve k) =
        ∑ s : Fin (N + 1), ((B k s).ptPsi (pt k (s.val + 1)) g - (B k s).ptPsi (pt k s.val) g) := by
      intro k
      have hint : ∀ s < N + 1, IntervalIntegrable
          (fun v => deriv (C.curve k) v • g.1 (C.index k) (C.curve k v))
          MeasureTheory.volume (τ s) (τ (s + 1)) := fun s hs =>
        segIntegral_integrable (C.index k) (C.curve k) (C.smooth k) (C.mem k) g
          (hτmem s hs.le) (hτmem (s + 1) hs)
      have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
      rw [hτ0, hτ1] at hsum
      rw [period]
      simp only [coefficient_holFormToDifferential]
      rw [← hsum, ← Fin.sum_univ_eq_sum_range (fun s => ∫ v in τ s..τ (s + 1),
        deriv (C.curve k) v • g.1 (C.index k) (C.curve k v))]
      refine Finset.sum_congr rfl fun s _ => ?_
      exact segIntegral_short (C.index k) (C.curve k) (C.smooth k) (C.mem k) (B k s)
        (hτmem _ s.isLt.le) (hτmem _ (by have := s.isLt; omega))
        (fun v hv => (hB k s v hv).2) g
    rw [hchord, ChartChain.integral, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hseg k]
  · -- supports
    intro z hz
    obtain ⟨p, hp⟩ := mem_iUnion.1 hz
    obtain ⟨w, hw, rfl⟩ := hp
    have hw' : w ∈ closedBall (B p.1 p.2).c (2 * (B p.1 p.2).r) := by
      change w ∈ tsupport (fun z => (B p.1 p.2).bump z) at hw
      rwa [(B p.1 p.2).bump.tsupport_eq] at hw
    exact htU _ (hBt p.1 p.2) ⟨w, hw', rfl⟩
  · -- boundary
    have hsplit : ∀ F : Fin (n + 1) × Fin (N + 1) → ℤ,
        ∑ p, F p = F plast + ∑ p ∈ Finset.univ.erase plast, F p := fun F =>
      (Finset.add_sum_erase _ F (Finset.mem_univ _)).symm
    have hperm : ∑ p, (if v = x p then (1 : ℤ) else 0) =
        ∑ p, (if v = x (succP p) then (1 : ℤ) else 0) :=
      (Equiv.sum_comp (succPEquiv n N) fun p => if v = x p then (1 : ℤ) else 0).symm
    simp only [ChartSeg.ord, hstart, hstop, Finset.sum_sub_distrib]
    rw [hperm, hsplit (fun p => if v = y p then (1 : ℤ) else 0),
      hsplit (fun p => if v = x (succP p) then (1 : ℤ) else 0), hylast, hxfirst,
      Finset.sum_congr rfl fun p hp => by rw [hnext p (Finset.ne_of_mem_erase hp)]]
    ring

end ArithCoh.Jorgenson.Degeneration.TowerChordOpen
