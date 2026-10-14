module

public import RequestProject.Archimedean.WentworthHaarFiniteSectionBounds
public import RequestProject.Archimedean.WentworthHaarSmallMassDeterminantSeries
public import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false

/-!
# Literal finite Haar determinant sections converge to the presentation series

UNCOMPILED CANDIDATE. Both limiting operations use Mathlib's existing Tannery
theorem. The finite matrices and the limiting series retain the exact original
Haar vectors, pairings and factorial normalization. No presentation independence
or physical jump-zeta identity is assumed or concluded.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPlumbingSeam
open ArithCoh.Archimedean.WentworthCircle
open Filter Topology

private def boundedTupleEquiv (n N : ℕ) :
    (Fin n → Fin N) ≃ {t : Fin n → ℕ // ∀ i, t i < N} where
  toFun t := ⟨fun i => (t i).val, fun i => (t i).isLt⟩
  invFun t i := ⟨t.val i, t.property i⟩
  left_inv t := by
    funext i
    rfl
  right_inv t := by
    apply Subtype.ext
    rfl

/-- The finite coefficient is the literal infinite tuple sum with a finite-index cutoff. -/
theorem haarFiniteDeterminantCoefficient_eq_cutoff_tsum
    (u v : ℕ → H) (n N : ℕ) :
    haarFiniteDeterminantCoefficient (fun k : Fin N => u k.val)
      (fun k : Fin N => v k.val) n =
      ∑' t : Fin n → ℕ, if (∀ i, t i < N) then
        Matrix.det (fun i j => inner ℂ (v (t i)) (u (t j))) / (n.factorial : ℂ)
      else 0 := by
  classical
  unfold haarFiniteDeterminantCoefficient
  rw [← tsum_fintype (L := SummationFilter.unconditional (Fin n → Fin N))]
  calc
    _ = ∑' t : {t : Fin n → ℕ // ∀ i, t i < N},
        Matrix.det (fun i j => inner ℂ (v (t.val i)) (u (t.val j))) /
          (n.factorial : ℂ) :=
      (boundedTupleEquiv n N).tsum_eq (fun t =>
        Matrix.det (fun i j => inner ℂ (v (t.val i)) (u (t.val j))) /
          (n.factorial : ℂ))
    _ = _ := by
      simpa only [Set.indicator_apply, Set.mem_setOf_eq] using
        (tsum_subtype (s := {t : Fin n → ℕ | ∀ i, t i < N})
          (fun t => Matrix.det (fun i j => inner ℂ (v (t i)) (u (t j))) /
            (n.factorial : ℂ)))

/-- Each actual finite-section coefficient tends to the already accepted infinite coefficient. -/
theorem haarFiniteDeterminantCoefficient_tendsto
    (u v : ℕ → H) (hm : Summable (fun k => ‖v k‖ * ‖u k‖)) (n : ℕ) :
    Tendsto (fun N => haarFiniteDeterminantCoefficient
      (fun k : Fin N => u k.val) (fun k : Fin N => v k.val) n)
      atTop (𝓝 (haarDeterminantCoefficient u v n)) := by
  classical
  simp_rw [haarFiniteDeterminantCoefficient_eq_cutoff_tsum]
  unfold haarDeterminantCoefficient
  apply tendsto_tsum_of_dominated_convergence
    (haarDeterminantCoefficient_summable_norm u v hm n)
  · intro t
    apply tendsto_const_nhds.congr'
    have he : ∀ᶠ N : ℕ in atTop, ∀ i : Fin n, t i < N :=
      eventually_all.mpr (fun i => eventually_gt_atTop (t i))
    exact he.mono (fun N hN => (if_pos hN).symm)
  · apply Filter.Eventually.of_forall
    intro N t
    split_ifs
    · exact le_rfl
    · exact (norm_zero : ‖(0 : ℂ)‖ = 0).le.trans (norm_nonneg _)

/-- The same total original rank-one mass dominates every finite section uniformly in its size. -/
theorem haarFiniteDeterminantCoefficient_norm_le_full_mass
    (u v : ℕ → H) (hm : Summable (fun k => ‖v k‖ * ‖u k‖)) (n N : ℕ) :
    ‖haarFiniteDeterminantCoefficient (fun k : Fin N => u k.val)
      (fun k : Fin N => v k.val) n‖ ≤ haarRankOnePresentationMass u v ^ n := by
  have hsum : (∑ k : Fin N, ‖v k.val‖ * ‖u k.val‖) ≤
      haarRankOnePresentationMass u v := by
    rw [← Finset.sum_range (n := N) (fun k : ℕ => ‖v k‖ * ‖u k‖)]
    exact Summable.sum_le_tsum (Finset.range N)
      (fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hm
  exact (haarFiniteDeterminantCoefficient_norm_le
    (fun k : Fin N => u k.val) (fun k : Fin N => v k.val) n).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun k _ =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _))) hsum n)

/-- The actual finite identity-plus-pairing determinants converge to the literal Haar series. -/
theorem haar_finite_section_determinants_tendsto
    (u v : ℕ → H) (hm : Summable (fun k => ‖v k‖ * ‖u k‖))
    (hsmall : haarRankOnePresentationMass u v < 1) :
    Tendsto (fun N => Matrix.det (fun i j : Fin N =>
      (if i = j then (1 : ℂ) else 0) + inner ℂ (v i.val) (u j.val)))
      atTop (𝓝 (haarPresentationDeterminantSeries u v)) := by
  classical
  simp_rw [haar_finite_det_eq_tsum_tuple_coefficients]
  unfold haarPresentationDeterminantSeries
  have hnonneg : 0 ≤ haarRankOnePresentationMass u v :=
    tsum_nonneg (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact tendsto_tsum_of_dominated_convergence
    (summable_geometric_of_lt_one hnonneg hsmall)
    (haarFiniteDeterminantCoefficient_tendsto u v hm)
    (Filter.Eventually.of_forall (fun N n =>
      haarFiniteDeterminantCoefficient_norm_le_full_mass u v hm n N))

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
