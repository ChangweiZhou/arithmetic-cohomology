module

public import RequestProject.Theta.Surface.ChordIntersection
public import RequestProject.Theta.Surface.MarkingExistenceFG
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# L2′, step 1: every chart loop has the holomorphic periods of a closed chord loop

* `ChartBall.chord`: the chord between two points of the small disc `B(c, r)` of a `ChartBall`, with the bump cutoff
  (`ContDiffBump`, `1` on `B(c, r)`, supported in `closedBall(c, 2r)`); `ChartBall.chord_period`: its holomorphic period
  is the `segPsi`-difference.
* `chordRealizable`: Lebesgue-subdivide every segment of a chart loop into pieces inside discs of a finite cover, and join
  the subdivision points by chords; the chord loop (indexed by `Fin (len+1) × Fin (N+1)`) has the same periods.
* **`loopIntersectionIntegral_of_hodge : HodgeDecompositionExistsSmooth S → LoopIntersectionIntegral S`** (L2′).
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory Metric
open scoped Topology ContDiff
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

namespace ChartBall

variable (B : ChartBall S)

/-- The bump cutoff of the disc. -/
def bump : ContDiffBump B.c := ⟨B.r, 2 * B.r, B.hr, by linarith [B.hr]⟩

/-- The cutoff for a chord inside `B(c, r)`. -/
def segCutoff {a b : ℂ} (ha : a ∈ ball B.c B.r) (hb : b ∈ ball B.c B.r) : SegCutoff a b where
  χ z := B.bump z
  smooth := B.bump.contDiff
  U := ball B.c B.r
  isOpen := isOpen_ball
  seg_sub := (convex_ball _ _).segment_subset ha hb
  eq_one _ hz := B.bump.one_of_mem_closedBall (ball_subset_closedBall hz)

/-- The chord between two points of `B(c, r)`. -/
def chord {a b : ℂ} (ha : a ∈ ball B.c B.r) (hb : b ∈ ball B.c B.r) : ChartSeg S where
  i := B.i
  a := a
  b := b
  c := B.segCutoff ha hb
  hc := B.bump.hasCompactSupport
  hU := (ball_subset_ball (by linarith [B.hr])).trans B.ball_sub
  hsupp := by
    change tsupport (fun z => B.bump z) ⊆ _
    rw [B.bump.tsupport_eq]
    exact B.hball

/-- The holomorphic period of the chord is the `segPsi`-difference. -/
theorem chord_period {a b : ℂ} (ha : a ∈ ball B.c B.r) (hb : b ∈ ball B.c B.r) (g : holForms S) :
    (b - a) * ∫ t in (0 : ℝ)..1, g.1 B.i (segPt a b t) = B.segPsi b g - B.segPsi a g := by
  have hsub : ball B.c B.r ⊆ ball B.c (2 * B.r) := ball_subset_ball (by linarith [B.hr])
  obtain ⟨G, hG⟩ := ((g.2.1 B.i).mono B.ball_sub).isExactOn_ball
  have hc : B.c ∈ ball B.c (2 * B.r) := mem_ball_self (by linarith [B.hr])
  have hcont := (g.2.1 B.i).continuousOn.mono B.ball_sub
  have key : ∀ {p q : ℂ}, p ∈ ball B.c (2 * B.r) → q ∈ ball B.c (2 * B.r) →
      ∫ t in (0 : ℝ)..1, deriv (segCurve p q) t • g.1 B.i (segCurve p q t) = G q - G p :=
    fun hp hq => integral_segCurve_primitive (E := ℂ) (g := fun z => g.1 B.i z) hG hcont hp hq
  have h1 := key (hsub ha) (hsub hb)
  rw [deriv_segCurve] at h1
  simp only [smul_eq_mul] at h1
  rw [intervalIntegral.integral_const_mul] at h1
  have hseg : (fun t : ℝ => g.1 B.i (segCurve a b t)) = fun t => g.1 B.i (segPt a b t) := rfl
  rw [hseg] at h1
  rw [h1, B.segPsi_apply (hsub hb), B.segPsi_apply (hsub ha), period, period]
  simp only [coefficient_holFormToDifferential]
  rw [key hc (hsub hb), key hc (hsub ha)]
  ring

end ChartBall

/-! ### Step 1 -/

variable [CompactSpace M] [T2Space M]

/-- The cyclic successor on `Fin (len+1) × Fin (N+1)`. -/
def succP {len N : ℕ} (p : Fin (len + 1) × Fin (N + 1)) : Fin (len + 1) × Fin (N + 1) :=
  if p.2.val < N then (p.1, p.2 + 1) else (p.1 + 1, 0)

theorem succP_injective (len N : ℕ) : Function.Injective (succP (len := len) (N := N)) := by
  rintro ⟨k, s⟩ ⟨k', s'⟩ h
  simp only [succP] at h
  have hs1 : ∀ {s : Fin (N + 1)}, s.val < N → (s + 1).val = s.val + 1 := fun hs =>
    Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; omega)
  by_cases h1 : s.val < N <;> by_cases h2 : s'.val < N <;> simp only [h1, h2, if_true, if_false] at h
  · obtain ⟨hk, hs⟩ := Prod.mk.inj h
    exact Prod.ext hk (add_right_cancel hs)
  · obtain ⟨-, hs⟩ := Prod.mk.inj h
    have := congrArg Fin.val hs
    rw [hs1 h1] at this
    simp at this
  · obtain ⟨-, hs⟩ := Prod.mk.inj h
    have := congrArg Fin.val hs
    rw [hs1 h2] at this
    simp at this
  · obtain ⟨hk, -⟩ := Prod.mk.inj h
    refine Prod.ext (add_right_cancel hk) (Fin.ext ?_)
    have h1' : N ≤ s.val := by simpa using h1
    have h2' : N ≤ s'.val := by simpa using h2
    have := s.isLt; have := s'.isLt
    show s.val = s'.val
    omega

/-- `succP` as a permutation. -/
def succPEquiv (len N : ℕ) : (Fin (len + 1) × Fin (N + 1)) ≃ (Fin (len + 1) × Fin (N + 1)) :=
  Equiv.ofBijective _ ((succP_injective len N).bijective_of_finite)

/-- **Step 1**: every chart loop has the holomorphic periods of a closed chord loop. -/
theorem chordRealizable : ChordRealizable S := by
  intro γ
  obtain ⟨t, hcov⟩ := exists_finite_cover (S := S)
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
  refine ⟨Γ, LinearMap.ext fun g => ?_⟩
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

/-- **L2′**: under the Hodge input, the intersection matrix of every ℤ-basis of `Λ` is integral. -/
theorem loopIntersectionIntegral_of_hodge [PreconnectedSpace M] [Nonempty M]
    (hH : HodgeDecompositionExistsSmooth S) : LoopIntersectionIntegral S :=
  loopIntersectionIntegral_of_chordRealizable hH chordRealizable

section XSigma

omit [CompactSpace M] [T2Space M]

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1
    (ArithCoh.Archimedean.genericFibreMap C)}
  {P : ArithCoh.Archimedean.ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}

local instance chordXSigmaTopology :
    TopologicalSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPointTopology C σ
local instance chordXSigmaCompact : CompactSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPoint_compactSpace C σ
local instance chordXSigmaT2 : T2Space (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPoint_t2Space C σ

/-- **L2′ on `X_σ`**: the intersection form of the loop lattice is integral. -/
theorem loopIntersectionIntegral_xSigma [Nonempty (ArithCoh.Archimedean.ComplexRationalPoint C σ)]
    (hConnected : PreconnectedSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ)) :
    LoopIntersectionIntegral (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P) :=
  loopIntersectionIntegral_of_hodge (hodgeDecompositionExistsSmooth_xSigma hConnected)

end XSigma

end ArithCoh.Theta
