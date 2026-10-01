module

public import RequestProject.Lattice.Profile
public import RequestProject.Lattice.Flag
public import RequestProject.Lattice.Shifted

/-!
# Theta response to a finite-index sublattice (theta part of P.10)

Let `Λ' ≤ Λ` be full lattices (for instance `E_m = H⁰(X, L ⊗ 𝔪_z^m) ⊆ E = H⁰(X, L)` with the same
archimedean metric), of index `N = [Λ : Λ']`. Then for every `t > 0`,
`0 ≤ log Θ_Λ(t) - log Θ_{Λ'}(t) ≤ log N`, the difference tends to `log N` as `t → 0⁺` and to `0`
as `t → ∞`.
-/

@[expose] public section

noncomputable section

open Module Submodule Real Filter Topology

namespace ArithCoh

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Λ Λ' : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  [DiscreteTopology Λ'] [IsZLattice ℝ Λ']

/-- Termwise inclusion: `Θ_{Λ'}(t) ≤ Θ_Λ(t)` for `Λ' ≤ Λ`. -/
lemma theta_le_theta_of_le (h : Λ' ≤ Λ) {t : ℝ} (ht : 0 < t) : theta Λ' t ≤ theta Λ t :=
  Summable.tsum_le_tsum_of_inj (fun w : Λ' => (⟨w, h w.2⟩ : Λ))
    (fun _ _ hab => Subtype.ext (congrArg (fun x : Λ => (x : V)) hab))
    (fun _ _ => (Real.exp_pos _).le) (fun _ => le_rfl)
    (summable_gaussian Λ' ht) (summable_gaussian Λ ht)

variable [MeasurableSpace V] [BorelSpace V]

/-- The index `[Λ : Λ']` equals `covol(Λ')/covol(Λ)`, hence is positive. -/
lemma relIndex_eq_covolume_div (h : Λ' ≤ Λ) :
    (Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup : ℝ) =
      ZLattice.covolume Λ' / ZLattice.covolume Λ :=
  (ZLattice.covolume_div_covolume_eq_relIndex' Λ' Λ h).symm

lemma relIndex_pos (h : Λ' ≤ Λ) : 0 < Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup := by
  have h1 := relIndex_eq_covolume_div Λ Λ' h
  have h2 : 0 < ZLattice.covolume Λ' / ZLattice.covolume Λ :=
    div_pos (covolume_pos' Λ') (covolume_pos' Λ)
  rw [← h1] at h2
  exact_mod_cast h2

/-- Coset decomposition: `Θ_Λ(t) ≤ [Λ : Λ'] Θ_{Λ'}(t)`, since each shifted Gaussian sum over
`Λ'` is at most the unshifted one. -/
lemma theta_le_relIndex_mul (h : Λ' ≤ Λ) {t : ℝ} (ht : 0 < t) :
    theta Λ t ≤ Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup * theta Λ' t := by
  classical
  set H : AddSubgroup Λ := Λ'.toAddSubgroup.comap Λ.subtype.toAddMonoidHom with hH
  have hidx : H.index = Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup := rfl
  haveI : H.FiniteIndex := ⟨by rw [hidx]; exact (relIndex_pos Λ Λ' h).ne'⟩
  letI : Fintype (Λ ⧸ H) := H.fintypeQuotientOfFiniteIndex
  set F : Λ → ℝ := fun g => Real.exp (-π * t * ‖(g : V)‖ ^ 2) with hF
  have hinner : ∀ c : Λ ⧸ H, ∑' k : H, F (c.out + k) ≤ theta Λ' t := by
    intro c
    set x : V := ((c.out : Λ) : V)
    have hsG := summable_gaussian_shift Λ' ht x
    let e : H → Λ' := fun k => ⟨((k : Λ) : V), k.2⟩
    have he : Function.Injective e := fun _ _ hab =>
      Subtype.ext (Subtype.ext (congrArg (fun y : Λ' => (y : V)) hab))
    have hfe : ∀ k : H, F (c.out + k) = Real.exp (-π * t * ‖x + ((e k : Λ') : V)‖ ^ 2) := by
      intro k; simp [hF, x, e]
    have hsf : Summable fun k : H => F (c.out + k) :=
      (hsG.comp_injective he).congr fun k => (hfe k).symm
    calc ∑' k : H, F (c.out + k) ≤ ∑' g : Λ', Real.exp (-π * t * ‖x + g‖ ^ 2) :=
          Summable.tsum_le_tsum_of_inj e he (fun _ _ => (Real.exp_pos _).le)
            (fun k => (hfe k).le) hsf hsG
      _ ≤ theta Λ' t := shifted_theta_le Λ' ht x
  have hdec := tsum_eq_tsum_quot (fun g => (Real.exp_pos _).le) (summable_gaussian Λ ht) H
  calc theta Λ t = ∑' g : Λ, F g := rfl
    _ = ∑' c : Λ ⧸ H, ∑' k : H, F (c.out + k) := hdec
    _ = ∑ c : Λ ⧸ H, ∑' k : H, F (c.out + k) := tsum_fintype _
    _ ≤ ∑ _c : Λ ⧸ H, theta Λ' t := Finset.sum_le_sum fun c _ => hinner c
    _ = Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup * theta Λ' t := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hidx,
          AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]

/-- **P.10 (theta response, bounds).** For full lattices `Λ' ≤ Λ` and every `t > 0`,
`0 ≤ log Θ_Λ(t) - log Θ_{Λ'}(t) ≤ log [Λ : Λ']`. -/
theorem jet_theta_bounds (h : Λ' ≤ Λ) {t : ℝ} (ht : 0 < t) :
    0 ≤ Real.log (theta Λ t) - Real.log (theta Λ' t) ∧
      Real.log (theta Λ t) - Real.log (theta Λ' t) ≤
        Real.log (Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup) := by
  have h1 := theta_le_theta_of_le Λ Λ' h ht
  have h2 := theta_le_relIndex_mul Λ Λ' h ht
  have hp' := theta_pos Λ' ht
  have hN : (0 : ℝ) < Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup := by
    exact_mod_cast relIndex_pos Λ Λ' h
  constructor
  · linarith [Real.log_le_log hp' h1]
  · have := Real.log_le_log (theta_pos Λ ht) h2
    rw [Real.log_mul hN.ne' hp'.ne'] at this
    linarith

/-- **P.10 (theta response, `t → 0⁺`).** `log Θ_Λ(t) - log Θ_{Λ'}(t) → log [Λ : Λ']`. -/
theorem jet_theta_tendsto_zero (h : Λ' ≤ Λ) :
    Tendsto (fun t => Real.log (theta Λ t) - Real.log (theta Λ' t)) (𝓝[>] 0)
      (𝓝 (Real.log (Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup))) := by
  have hN : Real.log (Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup) =
      Real.log (ZLattice.covolume Λ') - Real.log (ZLattice.covolume Λ) := by
    rw [relIndex_eq_covolume_div Λ Λ' h,
      Real.log_div (covolume_pos' Λ').ne' (covolume_pos' Λ).ne']
  rw [hN]
  have hlim := ((tendsto_log_theta_dual_inv Λ).sub (tendsto_log_theta_dual_inv Λ')).const_add
    (Real.log (ZLattice.covolume Λ') - Real.log (ZLattice.covolume Λ))
  rw [sub_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [log_theta_eq Λ ht, log_theta_eq Λ' ht]
  ring

omit [MeasurableSpace V] [BorelSpace V] in
/-- **P.10 (theta response, `t → ∞`).** `log Θ_Λ(t) - log Θ_{Λ'}(t) → 0`. -/
theorem jet_theta_tendsto_atTop :
    Tendsto (fun t => Real.log (theta Λ t) - Real.log (theta Λ' t)) atTop (𝓝 0) := by
  have := (tendsto_log_theta_atTop Λ).sub (tendsto_log_theta_atTop Λ')
  rwa [sub_zero] at this

end ArithCoh
