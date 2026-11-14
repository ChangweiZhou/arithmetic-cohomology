module

public import RequestProject.Theta.SpinRefine.AdaptedRefinement
public import RequestProject.Theta.SpinRefine.SubdivideIndex

/-!
# Subdividing a loop of `S` into a loop of a disc refinement

If `R` is `(n + 1)`-adapted to every segment of a chain `C` of `S` (`AdaptedChain`), cutting each
segment `γ_k` into the pieces `t ↦ γ_k((m + t)/(n + 1))` gives a chain of `R.atlas`
(`subChain`): piece `m` of segment `k` runs in a disc `disc k m` with parent `C.index k`, in the
same coordinate. For an embedded loop `γ` this is again an embedded loop (`subLoop`): every piece
is regular (velocity scaled by `1/(n+1)`), the velocity is carried across joins (inside a
segment the transition is the identity of one chart; across a join of `γ` it is `γ`'s join),
and injectivity on `[0, 1)` is that of `γ`.
-/

@[expose] public noncomputable section

open Set Metric Topology
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Theta.SpinRefine.Subdivide

namespace ArithCoh.Theta.SpinRefine.DiscRefinement

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M} (R : DiscRefinement S)

/-- `R` is `(n + 1)`-adapted to every segment of the chain `C`. -/
def AdaptedChain {len : ℕ} (C : ChartChain S len) (n : ℕ) : Prop :=
  ∀ k, R.Adapted (n + 1) (C.index k) (C.curve k)

variable {R} {len n : ℕ} {C : ChartChain S len} (hA : R.AdaptedChain C n)

/-- The disc of piece `m` of segment `k`. -/
def disc (k : Fin (len + 1)) (m : Fin (n + 1)) : R.ι := (hA k m).choose

theorem parent_disc (k : Fin (len + 1)) (m : Fin (n + 1)) : R.parent (disc hA k m) = C.index k :=
  (hA k m).choose_spec.1

theorem maps_disc (k : Fin (len + 1)) (m : Fin (n + 1)) :
    MapsTo (C.curve k) (Icc ((m : ℝ) / ((n + 1 : ℕ) : ℝ)) (((m : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)))
      (ball (R.center (disc hA k m)) (R.radius (disc hA k m))) :=
  (hA k m).choose_spec.2

/-- Piece `m` of segment `k`. -/
def piece (C : ChartChain S len) (n : ℕ) (k : Fin (len + 1)) (m : ℕ) (t : ℝ) : ℂ := C.curve k (aff n m t)

theorem hasDerivAt_piece (k : Fin (len + 1)) (m : ℕ) (t : ℝ) :
    HasDerivAt (piece C n k m) ((1 / ((n + 1 : ℕ) : ℝ)) • deriv (C.curve k) (aff n m t)) t := by
  have ha : HasDerivAt (aff n m) (1 / ((n + 1 : ℕ) : ℝ)) t :=
    ((hasDerivAt_id t).const_add (m : ℝ)).div_const ((n + 1 : ℕ) : ℝ)
  exact ((C.smooth k).differentiable (by norm_num) (aff n m t)).hasDerivAt.scomp t ha

theorem deriv_piece (k : Fin (len + 1)) (m : ℕ) (t : ℝ) :
    deriv (piece C n k m) t = ((1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * deriv (C.curve k) (aff n m t) := by
  rw [(hasDerivAt_piece k m t).deriv, Complex.real_smul]

theorem uIcc_unit {t : ℝ} : t ∈ uIcc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one]

theorem aff_mem_uIcc (m : Fin (n + 1)) {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
    aff n m t ∈ uIcc (0 : ℝ) 1 :=
  uIcc_unit.mpr (aff_mem_unit (Nat.lt_succ_iff.mp m.2) (uIcc_unit.mp ht))

theorem piece_mem (j : Fin (subLen len n + 1)) {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
    piece C n (kOf j) (mOf j) t ∈ (R.atlas.chart (disc hA (kOf j) (mOf j))).target := by
  rw [show (R.atlas.chart (disc hA (kOf j) (mOf j))).target =
    ball (R.center (disc hA (kOf j) (mOf j))) (R.radius (disc hA (kOf j) (mOf j))) from
    R.chart_target _]
  exact maps_disc hA _ _ (aff_mem_Icc (uIcc_unit.mp ht))

theorem symm_piece (k : Fin (len + 1)) (m : Fin (n + 1)) (t : ℝ) :
    (R.atlas.chart (disc hA k m)).symm (piece C n k m t) =
      (S.chart (C.index k)).symm (C.curve k (aff n m t)) := by
  rw [show (R.atlas.chart (disc hA k m)).symm (piece C n k m t) =
    (S.chart (R.parent (disc hA k m))).symm (piece C n k m t) from rfl, parent_disc]
  rfl

theorem deriv_transition_disc (k k' : Fin (len + 1)) (m m' : Fin (n + 1)) (z : ℂ) :
    deriv (transition R.atlas.chart (disc hA k m) (disc hA k' m')) z =
      deriv (transition S.chart (C.index k) (C.index k')) z := by
  rw [show ⇑(transition R.atlas.chart (disc hA k m) (disc hA k' m')) =
    ⇑(transition S.chart (R.parent (disc hA k m)) (R.parent (disc hA k' m'))) from rfl,
    parent_disc, parent_disc]

include hA in
/-- **The subdivided chain.** -/
def subChain : ChartChain R.atlas (subLen len n) where
  index j := disc hA (kOf j) (mOf j)
  curve j := piece C n (kOf j) (mOf j)
  smooth j := (C.smooth _).comp ((contDiff_const.add contDiff_id).div_const _)
  mem j _ ht := piece_mem hA j ht
  join j := by
    rw [symm_piece, symm_piece]
    rcases step j with ⟨hk, hm⟩ | ⟨k, h1, h2, h3, h4⟩
    · rw [hk, hm, aff_one]
    · rw [h1, h2, h3, h4, aff_last, aff_zero_zero]
      exact C.join k

include hA in
theorem subChain_index (j : Fin (subLen len n + 1)) :
    (subChain hA).index j = disc hA (kOf j) (mOf j) := rfl

include hA in
theorem subChain_curve (j : Fin (subLen len n + 1)) :
    (subChain hA).curve j = piece C n (kOf j) (mOf j) := rfl

end ArithCoh.Theta.SpinRefine.DiscRefinement

namespace ArithCoh.Theta.SpinRefine.DiscRefinement

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M} {R : DiscRefinement S} {n : ℕ}
  (γ : EmbeddedLoop S) (hA : R.AdaptedChain γ.chain n)

theorem one_div_ne : ((1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

theorem subChain_closed : (subChain hA).finish = (subChain hA).start := by
  have h := γ.closed
  unfold ChartChain.finish ChartChain.start at h ⊢
  rw [subChain_index, subChain_index, subChain_curve, subChain_curve, symm_piece, symm_piece,
    kOf_last, mOf_last, aff_last, kOf_zero, mOf_zero, aff_zero_zero]
  exact h

theorem subChain_regular (j : Fin (subLen γ.len n + 1)) (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
    deriv ((subChain hA).curve j) t ≠ 0 := by
  rw [subChain_curve, deriv_piece]
  exact mul_ne_zero one_div_ne (γ.regular _ _ (aff_mem_uIcc _ ht))

theorem one_mem_uIcc : (1 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one]; exact ⟨zero_le_one, le_rfl⟩

theorem subChain_velocity_join (j : Fin (subLen γ.len n)) :
    deriv (transition R.atlas.chart ((subChain hA).index j.castSucc) ((subChain hA).index j.succ))
        ((subChain hA).curve j.castSucc 1) * deriv ((subChain hA).curve j.castSucc) 1 =
      deriv ((subChain hA).curve j.succ) 0 := by
  rw [subChain_index, subChain_index, subChain_curve, subChain_curve, deriv_transition_disc,
    deriv_piece, deriv_piece]
  simp only [piece]
  rcases step j with ⟨hk, hm⟩ | ⟨k, h1, h2, h3, h4⟩
  · rw [hk, hm, transition_deriv_self S.chart _ (γ.chain.mem _ (aff_mem_uIcc _ one_mem_uIcc)),
      one_mul, aff_one]
  · rw [h1, h2, h3, h4, aff_last, aff_zero_zero, ← γ.velocity_join k]
    ring

theorem subChain_velocity_seam :
    deriv (transition R.atlas.chart ((subChain hA).index (Fin.last _)) ((subChain hA).index 0))
        ((subChain hA).curve (Fin.last _) 1) * deriv ((subChain hA).curve (Fin.last _)) 1 =
      deriv ((subChain hA).curve 0) 0 := by
  rw [subChain_index, subChain_index, subChain_curve, subChain_curve, deriv_transition_disc,
    deriv_piece, deriv_piece]
  simp only [piece]
  rw [kOf_last, mOf_last, aff_last, kOf_zero, mOf_zero, aff_zero_zero, ← γ.velocity_seam]
  ring

theorem subChain_injective (j j' : Fin (subLen γ.len n + 1)) (s t : ℝ) (hs : s ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1)
    (heq : (R.atlas.chart ((subChain hA).index j)).symm ((subChain hA).curve j s) =
      (R.atlas.chart ((subChain hA).index j')).symm ((subChain hA).curve j' t)) :
    j = j' ∧ s = t := by
  rw [subChain_index, subChain_index, subChain_curve, subChain_curve, symm_piece,
    symm_piece] at heq
  obtain ⟨hk, hst⟩ := γ.injective _ _ _ _ (aff_mem_Ico (mOf j).2 hs) (aff_mem_Ico (mOf j').2 ht) heq
  obtain ⟨hm, rfl⟩ := aff_inj hs ht hst
  refine ⟨?_, rfl⟩
  rw [← pair_kOf_mOf j, ← pair_kOf_mOf j', hk, Fin.ext hm]

/-- **The subdivided embedded loop** of `R.atlas`. -/
def subLoop : EmbeddedLoop R.atlas where
  len := subLen γ.len n
  chain := subChain hA
  closed := subChain_closed γ hA
  regular := subChain_regular γ hA
  velocity_join := subChain_velocity_join γ hA
  velocity_seam := subChain_velocity_seam γ hA
  injective := subChain_injective γ hA

theorem subLoop_chain : (subLoop γ hA).chain = subChain hA := rfl

end ArithCoh.Theta.SpinRefine.DiscRefinement
