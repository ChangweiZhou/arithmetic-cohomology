module

public import RequestProject.Theta.SpinRefine.SubdivideSpinBase

/-!
# Item 3(b), first half: the spin quadratic value is unchanged by subdivision

`spinLift_of_sub`: a periodic lift `u'` along the subdivided loop glues to a periodic lift along
`γ`: `u_k(s) = u'_{(k, m(s))}((n+1) s − m(s))` (`mIdx`, `tIdx`); inside a segment the pieces agree
at the cuts (the cocycle is `1` on one chart), so `u_k` is continuous (finite closed cover by the
pieces). Hence `spinLiftPeriodic_subLoop_iff` and **`spinQuadraticOf_subLoop`**: the spin quadratic
value of `(S, c, h)` on `γ` equals that of the restricted data on the subdivided loop.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ComplexOrder
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Theta.SpinRefine.Subdivide

namespace ArithCoh.Theta.SpinRefine.DiscRefinement

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M} {R : DiscRefinement S} {n : ℕ}
  (γ : EmbeddedLoop S) (hA : R.AdaptedChain γ.chain n) (c : LineCocycle S) (h : S.ι → ℂ → ℂ)

/-- The join of the subdivided chain ending at piece `m` of segment `k`, as an equation. -/
theorem sub_join_eq (u' : Fin (subLen γ.len n + 1) → ℝ → ℂ)
    (hj : ∀ j : Fin (subLen γ.len n), u' j.castSucc 1 = (R.restrictCocycle c).coeff
      ((subChain hA).index j.castSucc) ((subChain hA).index j.succ)
      ((subChain hA).curve j.castSucc 1) * u' j.succ 0)
    (j : Fin (subLen γ.len n)) :
    u' j.castSucc 1 = c.coeff (γ.chain.index (kOf j.castSucc)) (γ.chain.index (kOf j.succ))
      (γ.chain.curve (kOf j.castSucc) (aff n (mOf j.castSucc) 1)) * u' j.succ 0 := by
  rw [hj j, restrict_coeff_sub hA c _ _ (join_mem (subChain hA) j), subChain_curve]; rfl

/-- **Backward direction**: a periodic lift along the subdivided loop glues along `γ`. -/
theorem spinLift_of_sub
    (hp : SpinLiftPeriodic R.atlas (R.restrictCocycle c) (R.restrictFun h) (subLoop γ hA).toImmersedLoop) :
    SpinLiftPeriodic S c h γ.toImmersedLoop := by
  obtain ⟨u', hc, hpos, hj, hs⟩ := (spinLiftPeriodic_subLoop_iff_chain γ hA c h).mp hp
  have hje := sub_join_eq γ hA c u' hj
  set N : ℝ := ((n + 1 : ℕ) : ℝ)
  -- consecutive pieces of one segment agree at the cut
  have hin : ∀ (k : Fin (γ.len + 1)) (m : ℕ) (hm : m < n),
      u' (pair k ⟨m, by omega⟩) 1 = u' (pair k ⟨m + 1, by omega⟩) 0 := by
    intro k m hm
    have hk : (k : ℕ) ≤ γ.len := Nat.lt_succ_iff.mp k.2
    let j : Fin (subLen γ.len n) := ⟨(n + 1) * k + m, by unfold subLen; nlinarith⟩
    have e1 : j.castSucc = pair k ⟨m, by omega⟩ := Fin.ext rfl
    have e2 : j.succ = pair k ⟨m + 1, by omega⟩ := Fin.ext (by simp [j, pair]; ring)
    have := hje j
    rw [e1, e2, kOf_pair, kOf_pair, mOf_pair, c.coeff_self _ _
      (γ.chain.mem k (aff_mem_uIcc ⟨m, by omega⟩ one_mem_uIcc)), one_mul] at this
    exact this
  let u : Fin (γ.len + 1) → ℝ → ℂ := fun k s => u' (pair k (mIdx n s)) (tIdx n s)
  have hpiece : ∀ (k : Fin (γ.len + 1)) (m : Fin (n + 1)) (s : ℝ),
      s ∈ Icc (((m : ℕ) : ℝ) / N) ((((m : ℕ) : ℝ) + 1) / N) → u k s = u' (pair k m) (N * s - m) := by
    intro k m s hs
    rcases mIdx_of_mem hs with h1 | ⟨hmn, h1, h2⟩
    · change u' (pair k (mIdx n s)) (tIdx n s) = _
      rw [h1, tIdx_of_eq h1]
    · have hNs : N * s = (m : ℝ) + 1 := by
        have := h2; unfold tIdx at this; rw [h1] at this; simp only [N]; push_cast at this ⊢; linarith
      change u' (pair k (mIdx n s)) (tIdx n s) = _
      rw [show mIdx n s = ⟨(m : ℕ) + 1, by omega⟩ from Fin.ext h1, h2, hNs,
        show (m : ℝ) + 1 - m = 1 by ring]
      exact (hin k m hmn).symm
  refine ⟨u, fun k => ?_, fun k s hs => ?_, fun k => ?_, ?_⟩
  · -- continuity: glue over the finitely many closed pieces
    have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ m : Fin (n + 1), Icc (((m : ℕ) : ℝ) / N) ((((m : ℕ) : ℝ) + 1) / N) :=
      fun s hs => mem_iUnion.mpr ⟨mIdx n s, mem_piece_mIdx hs⟩
    refine (LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) (fun _ => isClosed_Icc)
      fun m => ?_).mono hcov
    refine ((hc (pair k m)).comp ((continuous_mul_left N).sub
      continuous_const).continuousOn fun s hs => ?_).congr fun s hs => hpiece k m s hs
    have h1 := (div_le_iff₀ N_pos).mp hs.1
    have h2 := (le_div_iff₀ N_pos).mp hs.2
    exact ⟨by linarith, by linarith⟩
  · -- positivity
    have ht := tIdx_mem (n := n) hs
    have hp := hpos (pair k (mIdx n s)) _ ht
    rw [restrictFun_sub, subChain_curve, deriv_piece, kOf_pair, mOf_pair] at hp
    simp only [piece] at hp
    rw [aff_tIdx] at hp
    rw [show h (γ.chain.index k) (γ.chain.curve k s) * u' (pair k (mIdx n s)) (tIdx n s) ^ 2 *
        (((1 / N : ℝ) : ℂ) * deriv (γ.chain.curve k) s) = ((1 / N : ℝ) : ℂ) *
        (h (γ.chain.index k) (γ.chain.curve k s) * u k s ^ 2 * deriv (γ.chain.curve k) s) by
      simp only [u]; ring] at hp
    exact (pos_ofReal_mul_iff (by positivity)).mp hp
  · -- joins of `γ`
    have hk : (k : ℕ) < γ.len := k.2
    let j : Fin (subLen γ.len n) := ⟨(n + 1) * k + n, by unfold subLen; nlinarith⟩
    have e1 : j.castSucc = pair k.castSucc ⟨n, by omega⟩ := Fin.ext rfl
    have e2 : j.succ = pair k.succ 0 := Fin.ext (by simp [j, pair]; ring)
    have := hje j
    rw [e1, e2, kOf_pair, kOf_pair, mOf_pair, show ((⟨n, by omega⟩ : Fin (n + 1)) : ℕ) = n from rfl,
      aff_last] at this
    change u' (pair k.castSucc (mIdx n 1)) (tIdx n 1) = _ * u' (pair k.succ (mIdx n 0)) (tIdx n 0)
    rw [show mIdx n 1 = ⟨n, by omega⟩ from Fin.ext mIdx_one, tIdx_one, mIdx_zero, tIdx_zero]
    exact this
  · -- seam of `γ`
    have hs' := hs
    rw [restrict_coeff_sub hA c _ _ (seam_mem (subChain hA) (subChain_closed γ hA)),
      subChain_curve, kOf_last, kOf_zero] at hs'
    simp only [piece] at hs'
    rw [mOf_last, aff_last] at hs'
    change u' (pair (Fin.last γ.len) (mIdx n 1)) (tIdx n 1) = _ * u' (pair 0 (mIdx n 0)) (tIdx n 0)
    rw [show mIdx n 1 = ⟨n, by omega⟩ from Fin.ext mIdx_one, tIdx_one, mIdx_zero, tIdx_zero,
      show pair (Fin.last γ.len) ⟨n, by omega⟩ = Fin.last (subLen γ.len n) from
        Fin.ext (by simp [pair, subLen]; ring),
      show pair (0 : Fin (γ.len + 1)) (0 : Fin (n + 1)) = 0 from Fin.ext (by simp [pair])]
    exact hs'

theorem spinLiftPeriodic_subLoop_iff :
    SpinLiftPeriodic R.atlas (R.restrictCocycle c) (R.restrictFun h) (subLoop γ hA).toImmersedLoop ↔
      SpinLiftPeriodic S c h γ.toImmersedLoop :=
  ⟨spinLift_of_sub γ hA c h, spinLift_sub_of γ hA c h⟩

/-- **3(b), subdivision step.** -/
theorem spinQuadraticOf_subLoop :
    spinQuadraticOf R.atlas (R.restrictCocycle c) (R.restrictFun h) (subLoop γ hA).toImmersedLoop =
      spinQuadraticOf S c h γ.toImmersedLoop := by
  unfold spinQuadraticOf
  by_cases hp : SpinLiftPeriodic S c h γ.toImmersedLoop
  · rw [if_pos hp, if_pos ((spinLiftPeriodic_subLoop_iff γ hA c h).mpr hp)]
  · rw [if_neg hp, if_neg (mt (spinLiftPeriodic_subLoop_iff γ hA c h).mp hp)]

end ArithCoh.Theta.SpinRefine.DiscRefinement
