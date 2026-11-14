module

public import RequestProject.Jorgenson.Degeneration.SurfaceOpenDifferentials
public import RequestProject.Jorgenson.Degeneration.SurfaceChartChains

/-!
# Lists of chart pieces: a flexible presentation of chart chains

A `Piece S` is one chart segment (a `C¹` curve in the target of one chart of `S`). A list of
pieces `IsPath l x y` joins up from `x` to `y`. Lists are easier to subdivide (`flatMap`) and to
modify piece by piece (`map`) than `Fin`-indexed `ChartChain`s; we convert in both directions:

* `ofChain` : `ChartChain S n → List (Piece S)` (same period, `IsPath` from start to finish);
* `chainOf` : a nonempty `IsPath` list `→ ChartChain S _` (same period, start, finish).

We also prove the **uniform subdivision** of a piece (`subList`, with the same period) and the
existence of a subdivision fine enough that every sub-piece lies in one member of a given open
cover (`exists_fine_subdivision`, Lebesgue number lemma).
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.ChainDeformation

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Conformal

universe u
variable {M : Type u} [TopologicalSpace M]

/-- One chart segment: a `C¹` curve whose parameter interval `[0,1]` lies in one chart target. -/
structure Piece (S : FiniteHolAtlas M) where
  index : S.ι
  curve : ℝ → ℂ
  smooth : ContDiff ℝ 1 curve
  mem : MapsTo curve (Icc (0 : ℝ) 1) (S.chart index).target

namespace Piece

variable {S : FiniteHolAtlas M}

/-- The surface point at time `t`. -/
def pt (P : Piece S) (t : ℝ) : M := (S.chart P.index).symm (P.curve t)

def src (P : Piece S) : M := P.pt 0

def tgt (P : Piece S) : M := P.pt 1

/-- The period of a scalar differential along the piece. -/
def per (P : Piece S) (ω : Differential S ℂ) : ℂ := period ω P.index P.curve

/-- The constant piece at a point. -/
def const (S : FiniteHolAtlas M) (x : M) : Piece S where
  index := (S.cover x).choose
  curve := fun _ => S.chart (S.cover x).choose x
  smooth := contDiff_const
  mem := fun _ _ => (S.chart _).map_source (S.cover x).choose_spec

theorem const_src (x : M) : (const S x).src = x :=
  (S.chart _).left_inv (S.cover x).choose_spec

theorem const_tgt (x : M) : (const S x).tgt = x :=
  (S.chart _).left_inv (S.cover x).choose_spec

theorem const_per (x : M) (ω : Differential S ℂ) : (const S x).per ω = 0 := by
  unfold per period const
  simp

end Piece

open Piece

/-- `IsPath l x y`: the pieces of `l` join up, from `x` to `y`. -/
inductive IsPath {S : FiniteHolAtlas M} : List (Piece S) → M → M → Prop
  | nil (x : M) : IsPath [] x x
  | cons {P : Piece S} {l : List (Piece S)} {x y : M} :
      x = P.src → IsPath l P.tgt y → IsPath (P :: l) x y

/-- Total period of a list of pieces. -/
def listPer {S : FiniteHolAtlas M} (l : List (Piece S)) (ω : Differential S ℂ) : ℂ :=
  (l.map (fun P => P.per ω)).sum

namespace IsPath

variable {S : FiniteHolAtlas M}

theorem append {l₁ l₂ : List (Piece S)} {x y z : M} (h₁ : IsPath l₁ x y) (h₂ : IsPath l₂ y z) :
    IsPath (l₁ ++ l₂) x z := by
  induction h₁ with
  | nil x => exact h₂
  | cons hx _ ih => exact IsPath.cons hx (ih h₂)

theorem flatMap {l : List (Piece S)} {x y : M} (f : Piece S → List (Piece S))
    (hf : ∀ P, IsPath (f P) P.src P.tgt) (h : IsPath l x y) : IsPath (l.flatMap f) x y := by
  induction h with
  | nil x => exact IsPath.nil x
  | @cons P l x y hx _ ih =>
    rw [List.flatMap_cons]
    subst hx
    exact (hf P).append ih

theorem map {M' : Type u} [TopologicalSpace M'] {S' : FiniteHolAtlas M'}
    {l : List (Piece S)} {x y : M} (g : Piece S → Piece S') (Ψ : M → M')
    (hg : ∀ P ∈ l, (g P).src = Ψ P.src ∧ (g P).tgt = Ψ P.tgt) (h : IsPath l x y) :
    IsPath (l.map g) (Ψ x) (Ψ y) := by
  induction h with
  | nil x => exact IsPath.nil _
  | @cons P l x y hx _ ih =>
    refine IsPath.cons ?_ ?_
    · rw [hx, (hg P List.mem_cons_self).1]
    · rw [(hg P List.mem_cons_self).2]
      exact ih fun Q hQ => hg Q (List.mem_cons_of_mem _ hQ)

/-- The periods of a modified list differ from the old ones by a telescoping sum. -/
theorem listPer_map {l : List (Piece S)} {x y : M} (h : IsPath l x y) (ω : Differential S ℂ)
    {M' : Type*} [TopologicalSpace M'] {S' : FiniteHolAtlas M'} (g : Piece S → Piece S')
    (ω' : Differential S' ℂ) (G : M → ℂ)
    (hg : ∀ P ∈ l, (g P).per ω' = P.per ω - (G P.tgt - G P.src)) :
    listPer (l.map g) ω' = listPer l ω - (G y - G x) := by
  induction h with
  | nil x => simp [listPer]
  | @cons P l x y hx _ ih =>
    have h1 := ih fun Q hQ => hg Q (List.mem_cons_of_mem _ hQ)
    simp only [listPer, List.map_cons, List.sum_cons] at h1 ⊢
    rw [h1, hg P List.mem_cons_self, hx]
    ring

theorem src_eq {P : Piece S} {l : List (Piece S)} {x y : M} (h : IsPath (P :: l) x y) :
    x = P.src := by
  cases h with
  | cons hx _ => exact hx

theorem tail {P : Piece S} {l : List (Piece S)} {x y : M} (h : IsPath (P :: l) x y) :
    IsPath l P.tgt y := by
  cases h with
  | cons _ h => exact h

end IsPath

theorem listPer_flatMap {S : FiniteHolAtlas M} (l : List (Piece S)) (f : Piece S → List (Piece S))
    (ω : Differential S ℂ) (hf : ∀ P, listPer (f P) ω = P.per ω) :
    listPer (l.flatMap f) ω = listPer l ω := by
  induction l with
  | nil => simp [listPer]
  | cons P l ih =>
    rw [List.flatMap_cons]
    simp only [listPer, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, ← listPer, hf]

/-! ### From `Fin`-indexed families to lists -/

theorem isPath_ofFn {S : FiniteHolAtlas M} {m : ℕ} (f : Fin (m + 1) → Piece S)
    (hj : ∀ k : Fin m, (f k.castSucc).tgt = (f k.succ).src) :
    IsPath (List.ofFn f) (f 0).src (f (Fin.last m)).tgt := by
  induction m with
  | zero =>
    rw [List.ofFn_succ]
    simp only [List.ofFn_zero]
    exact IsPath.cons rfl (IsPath.nil _)
  | succ m ih =>
    rw [List.ofFn_succ]
    refine IsPath.cons rfl ?_
    have := ih (fun i => f i.succ) (fun k => by
      show (f k.castSucc.succ).tgt = (f k.succ.succ).src
      rw [Fin.succ_castSucc]
      exact hj k.succ)
    have e0 : (f 0).tgt = (f (0 : Fin (m + 1)).succ).src := hj 0
    rw [e0]
    exact this

theorem listPer_ofFn {S : FiniteHolAtlas M} {m : ℕ} (f : Fin m → Piece S)
    (ω : Differential S ℂ) : listPer (List.ofFn f) ω = ∑ k, (f k).per ω := by
  simp [listPer, List.sum_ofFn]

/-- The pieces of a chart chain. -/
def chainPiece {S : FiniteHolAtlas M} {n : ℕ} (C : ChartChain S n) (k : Fin (n + 1)) : Piece S where
  index := C.index k
  curve := C.curve k
  smooth := C.smooth k
  mem t ht := C.mem k (by rwa [uIcc_of_le zero_le_one])

def ofChain {S : FiniteHolAtlas M} {n : ℕ} (C : ChartChain S n) : List (Piece S) :=
  List.ofFn (chainPiece C)

theorem isPath_ofChain {S : FiniteHolAtlas M} {n : ℕ} (C : ChartChain S n) :
    IsPath (ofChain C) C.start C.finish :=
  isPath_ofFn (chainPiece C) C.join

theorem listPer_ofChain {S : FiniteHolAtlas M} {n : ℕ} (C : ChartChain S n)
    (ω : Differential S ℂ) : listPer (ofChain C) ω = C.integral ω := by
  rw [ofChain, listPer_ofFn]
  rfl

/-! ### From lists to chart chains -/

/-- The one-segment chain. -/
def singleChain {S : FiniteHolAtlas M} (P : Piece S) : ChartChain S 0 where
  index _ := P.index
  curve _ := P.curve
  smooth _ := P.smooth
  mem _ t ht := P.mem (by rwa [uIcc_of_le zero_le_one] at ht)
  join k := k.elim0

/-- Prepend a piece to a chain. -/
def consChain {S : FiniteHolAtlas M} {n : ℕ} (P : Piece S) (C : ChartChain S n)
    (h : P.tgt = C.start) : ChartChain S (n + 1) where
  index := Fin.cons P.index C.index
  curve := Fin.cons P.curve C.curve
  smooth k := by
    refine Fin.cases ?_ (fun i => ?_) k
    · simpa using P.smooth
    · simpa using C.smooth i
  mem k := by
    refine Fin.cases ?_ (fun i => ?_) k
    · intro t ht
      simpa using P.mem (by rwa [uIcc_of_le zero_le_one] at ht)
    · simpa using C.mem i
  join k := by
    refine Fin.cases ?_ (fun i => ?_) k
    · simpa using h
    · have := C.join i
      simpa [← Fin.succ_castSucc] using this

/-- The chart chain of a nonempty joined list (with its start). -/
def chainOfAux {S : FiniteHolAtlas M} :
    (P : Piece S) → (l : List (Piece S)) → {y : M} → IsPath l P.tgt y →
      {C : ChartChain S l.length // C.start = P.src}
  | P, [], _, _ => ⟨singleChain P, rfl⟩
  | P, Q :: l, _, h =>
    ⟨consChain P (chainOfAux Q l h.tail).1 (by rw [(chainOfAux Q l h.tail).2]; exact h.src_eq),
      rfl⟩

/-- The chart chain of a nonempty joined list. -/
def chainOf {S : FiniteHolAtlas M} (P : Piece S) (l : List (Piece S)) {x y : M}
    (h : IsPath (P :: l) x y) : ChartChain S l.length :=
  (chainOfAux P l h.tail).1

theorem chainOf_start {S : FiniteHolAtlas M} (P : Piece S) (l : List (Piece S)) {x y : M}
    (h : IsPath (P :: l) x y) : (chainOf P l h).start = x := by
  rw [chainOf, (chainOfAux P l h.tail).2]
  exact h.src_eq.symm

theorem chainOfAux_finish {S : FiniteHolAtlas M} (P : Piece S) (l : List (Piece S)) {y : M}
    (h : IsPath l P.tgt y) : (chainOfAux P l h).1.finish = y := by
  induction l generalizing P with
  | nil =>
    cases h
    rfl
  | cons Q l ih =>
    have := ih Q h.tail
    simpa [chainOfAux, consChain, ChartChain.finish] using this

theorem chainOf_finish {S : FiniteHolAtlas M} (P : Piece S) (l : List (Piece S)) {x y : M}
    (h : IsPath (P :: l) x y) : (chainOf P l h).finish = y :=
  chainOfAux_finish P l h.tail

theorem chainOfAux_integral {S : FiniteHolAtlas M} (P : Piece S) (l : List (Piece S)) {y : M}
    (h : IsPath l P.tgt y) (ω : Differential S ℂ) :
    (chainOfAux P l h).1.integral ω = listPer (P :: l) ω := by
  induction l generalizing P with
  | nil => simp [chainOfAux, singleChain, ChartChain.integral, listPer, Piece.per]
  | cons Q l ih =>
    have := ih Q h.tail
    have e : (chainOfAux P (Q :: l) h).1.integral ω =
        P.per ω + (chainOfAux Q l h.tail).1.integral ω := by
      unfold ChartChain.integral
      rw [Fin.sum_univ_succ]
      rfl
    rw [e, this]
    simp [listPer]

theorem chainOf_integral {S : FiniteHolAtlas M} (P : Piece S) (l : List (Piece S)) {x y : M}
    (h : IsPath (P :: l) x y) (ω : Differential S ℂ) :
    (chainOf P l h).integral ω = listPer (P :: l) ω :=
  chainOfAux_integral P l h.tail ω

/-! ### Uniform subdivision of a piece -/

namespace Piece

variable {S : FiniteHolAtlas M}

/-- The `j`-th of `N` equal sub-pieces. -/
def sub (P : Piece S) (N : ℕ) (j : ℕ) (hj : j < N) : Piece S where
  index := P.index
  curve s := P.curve (j / N + s / N)
  smooth := P.smooth.comp (by fun_prop)
  mem s hs := by
    apply P.mem
    have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hj)
    have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    constructor
    · have := hs.1
      positivity
    · rw [← add_div, div_le_one hN]
      linarith [hs.2]

theorem sub_pt (P : Piece S) (N j : ℕ) (hj : j < N) (s : ℝ) :
    (P.sub N j hj).pt s = P.pt (j / N + s / N) := rfl

/-- The sub-pieces of the subdivision into `m + 1` equal parts. -/
def subList (P : Piece S) (m : ℕ) : List (Piece S) :=
  List.ofFn (fun j : Fin (m + 1) => P.sub (m + 1) j j.isLt)

theorem isPath_subList (P : Piece S) (m : ℕ) : IsPath (P.subList m) P.src P.tgt := by
  have h := isPath_ofFn (fun j : Fin (m + 1) => P.sub (m + 1) j j.isLt) (fun k => by
    simp only [Piece.tgt, Piece.src, sub_pt, Fin.val_castSucc, Fin.val_succ]
    congr 1
    push_cast
    ring)
  have h0 : (P.sub (m + 1) ((0 : Fin (m + 1)) : ℕ) (0 : Fin (m + 1)).isLt).src = P.src := by
    simp [Piece.src, sub_pt]
  have h1 : (P.sub (m + 1) ((Fin.last m : Fin (m + 1)) : ℕ) (Fin.last m).isLt).tgt = P.tgt := by
    simp only [Piece.tgt, sub_pt, Fin.val_last]
    congr 1
    have : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [h0, h1] at h
  exact h

theorem period_comp_affine (ω : Differential S ℂ) (i : S.ι) (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (a : ℝ) {N : ℝ} (hN : N ≠ 0) :
    period ω i (fun s => γ (a + s / N)) =
      ∫ t in a..a + 1 / N, deriv γ t • coefficient ω i (γ t) := by
  have hγd : ∀ x, HasDerivAt γ (deriv γ x) x := fun x =>
    ((hγ.differentiable (by norm_num)) x).hasDerivAt
  have hd : ∀ s, deriv (fun s => γ (a + s / N)) s = (1 / N : ℝ) • deriv γ (a + s / N) := by
    intro s
    have ha : HasDerivAt (fun s : ℝ => a + s / N) (1 / N) s := by
      simpa using ((hasDerivAt_id s).div_const N).const_add a
    exact ((hγd (a + s / N)).scomp s ha).deriv
  set g : ℝ → ℂ := fun t => deriv γ t • coefficient ω i (γ t) with hg
  have key := intervalIntegral.integral_comp_add_div (f := g) (a := 0) (b := 1) hN a
  have e1 : (fun s => deriv (fun s => γ (a + s / N)) s • coefficient ω i (γ (a + s / N))) =
      fun s => (1 / N : ℝ) • g (a + s / N) := by
    funext s
    rw [hd s, hg, smul_assoc]
  unfold period
  rw [e1, intervalIntegral.integral_smul, key, smul_smul,
    show (1 / N : ℝ) * N = 1 by field_simp, one_smul]
  simp

theorem listPer_subList (P : Piece S) (m : ℕ) (ω : Differential S ℂ) :
    listPer (P.subList m) ω = P.per ω := by
  rw [subList, listPer_ofFn]
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hNdef
  have hN0 : 0 < N := by positivity
  have hN : N ≠ 0 := hN0.ne'
  set g : ℝ → ℂ := fun t => deriv P.curve t • coefficient ω P.index (P.curve t) with hg
  have hgc : ContinuousOn g (Icc 0 1) :=
    P.smooth.continuous_deriv_one.continuousOn.smul
      ((coefficient_holomorphic ω P.index).continuousOn.comp P.smooth.continuous.continuousOn
        P.mem)
  have hsub : ∀ j : Fin (m + 1), (P.sub (m + 1) j j.isLt).per ω =
      ∫ t in ((j : ℕ) : ℝ) / N..((((j : ℕ) + 1 : ℕ) : ℝ)) / N, g t := by
    intro j
    have := period_comp_affine ω P.index P.curve P.smooth (((j : ℕ) : ℝ) / N) hN
    rw [show ((j : ℕ) : ℝ) / N + 1 / N = ((((j : ℕ) + 1 : ℕ) : ℝ)) / N by push_cast; ring] at this
    exact this
  simp_rw [hsub]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∫ t in (j : ℝ) / N..(((j + 1 : ℕ) : ℝ)) / N, g t)]
  have := intervalIntegral.sum_integral_adjacent_intervals (f := g)
    (μ := MeasureTheory.volume) (a := fun k : ℕ => (k : ℝ) / N) (n := m + 1) (fun k hk => by
      apply ContinuousOn.intervalIntegrable
      refine hgc.mono ?_
      have hk' : ((k + 1 : ℕ) : ℝ) ≤ N := by
        rw [hNdef]; exact_mod_cast hk
      rw [uIcc_of_le (show (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N by gcongr; linarith)]
      intro t ht
      constructor
      · have : 0 ≤ (k : ℝ) / N := by positivity
        linarith [ht.1]
      · have : ((k + 1 : ℕ) : ℝ) / N ≤ 1 := by
          rw [div_le_one hN0]; exact hk'
        linarith [ht.2])
  rw [this]
  unfold Piece.per period
  simp only [Nat.cast_zero, zero_div]
  rw [div_self hN]

/-- A subdivision fine enough that each sub-piece lies in one member of an open cover. -/
theorem exists_fine_subdivision {ι : Type*} (O : ι → Set M) (hO : ∀ i, IsOpen (O i))
    (hcov : ∀ x, ∃ i, x ∈ O i) (P : Piece S) :
    ∃ m : ℕ, ∀ Q ∈ P.subList m, ∃ i, ∀ t ∈ Icc (0 : ℝ) 1, Q.pt t ∈ O i := by
  have hU : IsOpen (P.curve ⁻¹' (S.chart P.index).target) :=
    (S.chart P.index).open_target.preimage P.smooth.continuous
  have hf : ContinuousOn P.pt (P.curve ⁻¹' (S.chart P.index).target) :=
    (S.chart P.index).continuousOn_symm.comp P.smooth.continuous.continuousOn (fun t ht => ht)
  set c : ι → Set ℝ := fun i => P.curve ⁻¹' (S.chart P.index).target ∩ P.pt ⁻¹' O i
  have hc : ∀ i, IsOpen (c i) := fun i => hf.isOpen_inter_preimage hU (hO i)
  have hcov' : Icc (0 : ℝ) 1 ⊆ ⋃ i, c i := by
    intro t ht
    obtain ⟨i, hi⟩ := hcov (P.pt t)
    exact mem_iUnion.mpr ⟨i, P.mem ht, hi⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hc hcov'
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m, fun Q hQ => ?_⟩
  rw [subList, List.mem_ofFn] at hQ
  obtain ⟨j, rfl⟩ := hQ
  have hN0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hj' : ((j : ℕ) : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
  have hx : ((j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_one hN0]; linarith
  obtain ⟨i, hi⟩ := hball _ hx
  refine ⟨i, fun t ht => ?_⟩
  rw [sub_pt]
  have hmem : ((j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) + t / ((m + 1 : ℕ) : ℝ) ∈
      Metric.ball (((j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) δ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by
      have := ht.1; positivity)]
    calc t / ((m + 1 : ℕ) : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
          gcongr; exact ht.2
      _ < δ := by push_cast; exact hm
  exact (hi hmem).2

end Piece

end ArithCoh.Jorgenson.Degeneration.ChainDeformation
