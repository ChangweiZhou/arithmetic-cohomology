module

public import RequestProject.Theta.SpinRefine.LoopSubdivide
public import RequestProject.Theta.SpinRefine.SubdivideFloor

/-!
# Spin lifts along a subdivided loop: the restricted data and the forward direction

For a spin structure `(c, h)` on `S` and the subdivided loop `subLoop γ hA` of `R.atlas`
(restricted cocycle `R.restrictCocycle c`, restricted witness `R.restrictFun h`):

* `restrictFun_sub`, `restrict_coeff_sub`: the restricted data read along the subdivided chain
  are the data of `S` along the segment containing the piece;
* `join_mem`, `seam_mem`: join points of a chain lie in the overlap of the two charts;
* `spinLift_sub_of`: a periodic square-root lift along `γ` gives one along the subdivided loop
  (restrict `u_k` to the pieces). The converse is `SubdivideSpin`.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ComplexOrder
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Theta.SpinRefine.Subdivide

namespace ArithCoh.Theta.SpinRefine.DiscRefinement

variable {M : Type} [TopologicalSpace M]

theorem zero_mem_uIcc : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩

theorem join_mem {T : FiniteHolAtlas M} {len : ℕ} (C : ChartChain T len) (k : Fin len) :
    C.curve k.castSucc 1 ∈ (transition T.chart (C.index k.castSucc) (C.index k.succ)).source :=
  ⟨C.mem _ one_mem_uIcc, by
    change (T.chart (C.index k.castSucc)).symm (C.curve k.castSucc 1) ∈ (T.chart (C.index k.succ)).source
    rw [C.join k]; exact (T.chart _).map_target (C.mem _ zero_mem_uIcc)⟩

theorem seam_mem {T : FiniteHolAtlas M} {len : ℕ} (C : ChartChain T len)
    (hcl : C.finish = C.start) :
    C.curve (Fin.last len) 1 ∈ (transition T.chart (C.index (Fin.last len)) (C.index 0)).source :=
  ⟨C.mem _ one_mem_uIcc, by
    change (T.chart (C.index (Fin.last len))).symm (C.curve (Fin.last len) 1) ∈ (T.chart (C.index 0)).source
    unfold ChartChain.finish ChartChain.start at hcl
    rw [hcl]; exact (T.chart _).map_target (C.mem _ zero_mem_uIcc)⟩

theorem pos_ofReal_mul_iff {r : ℝ} (hr : 0 < r) {X : ℂ} : 0 < (r : ℂ) * X ↔ 0 < X := by
  simp only [Complex.lt_def, Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(mul_pos_iff_of_pos_left hr).mp h1, ?_⟩
    rcases mul_eq_zero.mp h2.symm with h | h
    · exact absurd h hr.ne'
    · exact h.symm
  · rintro ⟨h1, h2⟩
    exact ⟨mul_pos hr h1, by rw [← h2, mul_zero]⟩

variable {S : FiniteHolAtlas M} {R : DiscRefinement S} {n : ℕ}
  {len : ℕ} {C : ChartChain S len} (hA : R.AdaptedChain C n) (c : LineCocycle S)
  (h : S.ι → ℂ → ℂ)

theorem restrictFun_sub (j : Fin (subLen len n + 1)) (z : ℂ) :
    R.restrictFun h ((subChain hA).index j) z = h (C.index (kOf j)) z := by
  unfold restrictFun; rw [subChain_index, parent_disc]

theorem restrict_coeff_sub (j j' : Fin (subLen len n + 1)) {z : ℂ}
    (hz : z ∈ (transition R.atlas.chart ((subChain hA).index j) ((subChain hA).index j')).source) :
    (R.restrictCocycle c).coeff ((subChain hA).index j) ((subChain hA).index j') z =
      c.coeff (C.index (kOf j)) (C.index (kOf j')) z := by
  rw [R.restrictCocycle_coeff_of_mem c hz, subChain_index, subChain_index, parent_disc, parent_disc]

theorem continuous_aff (m : ℕ) : Continuous (aff n m) :=
  (continuous_const.add continuous_id).div_const _

end ArithCoh.Theta.SpinRefine.DiscRefinement

namespace ArithCoh.Theta.SpinRefine.DiscRefinement

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M} {R : DiscRefinement S} {n : ℕ}
  (γ : EmbeddedLoop S) (hA : R.AdaptedChain γ.chain n) (c : LineCocycle S) (h : S.ι → ℂ → ℂ)

theorem spinLiftPeriodic_subLoop_iff_chain :
    SpinLiftPeriodic R.atlas (R.restrictCocycle c) (R.restrictFun h) (subLoop γ hA).toImmersedLoop ↔
      ∃ u : Fin (subLen γ.len n + 1) → ℝ → ℂ,
        (∀ k, ContinuousOn (u k) (Icc (0 : ℝ) 1)) ∧
        (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, 0 < R.restrictFun h ((subChain hA).index k)
          ((subChain hA).curve k t) * u k t ^ 2 * deriv ((subChain hA).curve k) t) ∧
        (∀ k : Fin (subLen γ.len n), u k.castSucc 1 = (R.restrictCocycle c).coeff
          ((subChain hA).index k.castSucc) ((subChain hA).index k.succ)
          ((subChain hA).curve k.castSucc 1) * u k.succ 0) ∧
        u (Fin.last _) 1 = (R.restrictCocycle c).coeff ((subChain hA).index (Fin.last _))
          ((subChain hA).index 0) ((subChain hA).curve (Fin.last _) 1) * u 0 0 := Iff.rfl

/-- **Forward direction**: a periodic lift along `γ` restricts to the pieces. -/
theorem spinLift_sub_of (hp : SpinLiftPeriodic S c h γ.toImmersedLoop) :
    SpinLiftPeriodic R.atlas (R.restrictCocycle c) (R.restrictFun h) (subLoop γ hA).toImmersedLoop := by
  obtain ⟨u, hc, hpos, hj, hs⟩ := hp
  refine (spinLiftPeriodic_subLoop_iff_chain γ hA c h).mpr
    ⟨fun j t => u (kOf j) (aff n (mOf j) t), fun j => ?_, fun j t ht => ?_, fun j => ?_, ?_⟩
  · exact (hc (kOf j)).comp (continuous_aff _).continuousOn
      fun t ht => aff_mem_unit (Nat.lt_succ_iff.mp (mOf j).2) ht
  · have hp := hpos (kOf j) _ (aff_mem_unit (Nat.lt_succ_iff.mp (mOf j).2) ht)
    rw [restrictFun_sub, subChain_curve, deriv_piece]
    simp only [piece]
    rw [show h (γ.chain.index (kOf j)) (γ.chain.curve (kOf j) (aff n (mOf j) t)) *
        u (kOf j) (aff n (mOf j) t) ^ 2 * (((1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          deriv (γ.chain.curve (kOf j)) (aff n (mOf j) t)) =
        ((1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (h (γ.chain.index (kOf j))
          (γ.chain.curve (kOf j) (aff n (mOf j) t)) * u (kOf j) (aff n (mOf j) t) ^ 2 *
          deriv (γ.chain.curve (kOf j)) (aff n (mOf j) t)) by ring]
    exact (pos_ofReal_mul_iff (by positivity)).mpr hp
  · rw [restrict_coeff_sub hA c _ _ (join_mem (subChain hA) j), subChain_curve]
    simp only [piece]
    have hz := γ.chain.mem (kOf j.castSucc) (aff_mem_uIcc (mOf j.castSucc) one_mem_uIcc)
    rcases step j with ⟨hk, hm⟩ | ⟨k, h1, h2, h3, h4⟩
    · rw [hk, c.coeff_self _ _ hz, one_mul, hm, aff_one]
    · rw [h1, h2, h3, h4, aff_last, aff_zero_zero]
      exact hj k
  · rw [restrict_coeff_sub hA c _ _ (seam_mem (subChain hA) (subChain_closed γ hA)), subChain_curve]
    simp only [piece]
    rw [kOf_last, mOf_last, aff_last, kOf_zero, mOf_zero, aff_zero_zero]
    exact hs

end ArithCoh.Theta.SpinRefine.DiscRefinement
