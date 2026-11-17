import RequestProject.Zhang.FiltrationLemma
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Zhang (1992), Lemma 5.1 in general: filtrations and comparison constants

`FiltrationLemma.lean` proves the one-step inequality
`λ(Γ) ≤ λ(Γ/Γ₁) + rank(Γ₁) λ(Γ₁)` (`lam_le_lam_quotient_add`), with `Γ/Γ₁`
in `V ⧸ span Γ₁` with the quotient norm. Here we iterate it along a
filtration and add Zhang's comparison constants.

* `lam_map_le`: if `φ` is injective and `‖φ x‖ ≤ ρ ‖x‖`, then
  `λ(φ Γ) ≤ ρ λ(Γ)`. In particular `λ` is invariant under linear isometries
  (`lam_map_isometry`), and a norm `‖·‖'` on a graded piece with
  `‖x‖_quot ≤ ρ ‖x‖'` gives `λ_quot ≤ ρ λ'` — Zhang's constant `ρ(Γᵢ)`.
* `quotientQuotient_norm`: the third isomorphism theorem
  `(V/W)/(W'/W) ≅ V/W'` is an isometry for the quotient norms.
* `lamQ U Γ = λ(image of Γ in V ⧸ U)` and the one-step inequality inside a
  quotient, `lamQ_step`: for `U ≤ span Γ₁`,
  `λ_U(Γ) ≤ λ_{span Γ₁}(Γ) + r · λ_U(Γ₁)`.
* **`zhang_lemma_5_1_general`**: for a filtration
  `Γ₀ ≤ Γ₁ ≤ ⋯ ≤ Γ_N = Γ` with `W_k = span_ℝ Γ_k`,

    `λ_{W₀}(Γ) ≤ Σ_{k < N} r_k · λ_{W_k}(Γ_{k+1})`,

  where `λ_{W_k}(Γ_{k+1})` is `λ` of the graded piece `Γ_{k+1}/Γ_k` in
  `W_{k+1}/W_k ⊆ V/W_k` with the quotient norm and `r_k` its rank. With
  `Γ₀ = 0` the left side is `λ(Γ)`.
* **`zhang_lemma_5_1_comparison`**: if each graded piece carries its own
  norm (an injective linear `φ_k` into a normed space `E_k`, e.g. sup norms of
  sections on a divisor) with `‖x‖_quot ≤ ρ_k ‖φ_k x‖`, then
  `λ(Γ) ≤ Σ_k r_k ρ_k λ'(Γ_{k+1}/Γ_k)`: the form consumed by
  `filtration_sum_le` / `eventually_lambda_lt_one` (§5).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Module Submodule

namespace ArithCoh.Zhang

local instance closedOfFinDim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) : IsClosed (U : Set E) :=
  U.closed_of_finiteDimensional

section Map

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- **`λ` along a norm-bounded injective linear map.** -/
theorem lam_map_le [FiniteDimensional ℝ V] (Γ : Submodule ℤ V) (φ : V →ₗ[ℝ] V')
    (hφ : Function.Injective φ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hnorm : ∀ x, ‖φ x‖ ≤ ρ * ‖x‖) :
    lam (Γ.map (φ.restrictScalars ℤ)) ≤ ρ * lam Γ := by
  set Γ' := Γ.map (φ.restrictScalars ℤ) with hΓ'
  have hspan : span ℝ (Γ' : Set V') = (span ℝ (Γ : Set V)).map φ := by
    rw [hΓ', Submodule.map_coe, Submodule.map_span]
    rfl
  have hrank : finrank ℝ (span ℝ (Γ' : Set V')) = finrank ℝ (span ℝ (Γ : Set V)) := by
    rw [hspan]
    exact ((Submodule.equivMapOfInjective φ hφ _).finrank_eq).symm
  have key : ∀ r ∈ lamRadii Γ, lam Γ' ≤ ρ * r := by
    rintro r ⟨hr0, l, hlΓ, hli, hlr⟩
    refine lam_le_of_mem ⟨mul_nonneg hρ hr0, fun i => φ (l (Fin.cast hrank i)),
      fun i => ⟨l (Fin.cast hrank i), hlΓ _, rfl⟩, ?_, fun i => ?_⟩
    · exact (hli.comp (Fin.cast hrank) (Fin.cast_injective hrank)).map' φ
        (LinearMap.ker_eq_bot.mpr hφ)
    · exact (hnorm _).trans (mul_le_mul_of_nonneg_left (hlr _) hρ)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r, hr, hrlt⟩ := exists_lamRadii_lt Γ (show 0 < ε / (ρ + 1) by positivity)
  have h1 := key r hr
  have h2 : ρ * r ≤ ρ * lam Γ + ε := by
    have : ρ * r ≤ ρ * (lam Γ + ε / (ρ + 1)) := mul_le_mul_of_nonneg_left hrlt.le hρ
    have h3 : ρ * (ε / (ρ + 1)) ≤ ε := by
      rw [mul_div_assoc']
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  linarith

/-- `λ` is invariant under linear isometric equivalences. -/
theorem lam_map_isometry [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] (Γ : Submodule ℤ V)
    (e : V ≃ₗ[ℝ] V') (he : ∀ x, ‖e x‖ = ‖x‖) :
    lam (Γ.map ((e : V →ₗ[ℝ] V').restrictScalars ℤ)) = lam Γ := by
  apply le_antisymm
  · simpa using lam_map_le Γ (e : V →ₗ[ℝ] V') e.injective zero_le_one
      (fun x => by simp [he])
  · have h := lam_map_le (Γ.map ((e : V →ₗ[ℝ] V').restrictScalars ℤ))
      (e.symm : V' →ₗ[ℝ] V) e.symm.injective zero_le_one
      (fun x => by
        have := he (e.symm x)
        simp only [LinearEquiv.apply_symm_apply] at this
        simp [this])
    have hcomp : (Γ.map ((e : V →ₗ[ℝ] V').restrictScalars ℤ)).map
        ((e.symm : V' →ₗ[ℝ] V).restrictScalars ℤ) = Γ := by
      rw [← Submodule.map_comp]
      ext x
      simp only [Submodule.mem_map, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    rw [hcomp, one_mul] at h
    exact h

/-- **Comparison constant, pull-back form.** If `φ : V → E` is injective
linear (`E` any normed space) and `‖y‖ ≤ ρ ‖φ y‖`, then `λ(Γ) ≤ ρ λ(φ Γ)`:
Zhang's `λ_quot ≤ ρ(Γᵢ) λ'`. -/
theorem lam_le_mul_lam_map [FiniteDimensional ℝ V] (Γ : Submodule ℤ V) (φ : V →ₗ[ℝ] V')
    (hφ : Function.Injective φ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hnorm : ∀ y, ‖y‖ ≤ ρ * ‖φ y‖) :
    lam Γ ≤ ρ * lam (Γ.map (φ.restrictScalars ℤ)) := by
  set Γ' := Γ.map (φ.restrictScalars ℤ) with hΓ'
  have hspan : span ℝ (Γ' : Set V') = (span ℝ (Γ : Set V)).map φ := by
    rw [hΓ', Submodule.map_coe, Submodule.map_span]
    rfl
  have hrank : finrank ℝ (span ℝ (Γ : Set V)) = finrank ℝ (span ℝ (Γ' : Set V')) := by
    rw [hspan]
    exact (Submodule.equivMapOfInjective φ hφ _).finrank_eq
  -- pull back a family
  have key : ∀ r ∈ lamRadii Γ', lam Γ ≤ ρ * r := by
    rintro r ⟨hr0, l, hlΓ, hli, hlr⟩
    choose m hm hml using fun i => hlΓ i
    refine lam_le_of_mem ⟨mul_nonneg hρ hr0, fun i => m (Fin.cast hrank i),
      fun i => hm _, ?_, fun i => ?_⟩
    · have h1 : (fun i => φ (m (Fin.cast hrank i))) = l ∘ Fin.cast hrank := by
        funext i; exact hml _
      have h2 : LinearIndependent ℝ (φ ∘ fun i => m (Fin.cast hrank i)) := by
        rw [show (φ ∘ fun i => m (Fin.cast hrank i)) = l ∘ Fin.cast hrank from h1]
        exact hli.comp _ (Fin.cast_injective hrank)
      exact h2.of_comp φ
    · refine (hnorm _).trans (mul_le_mul_of_nonneg_left ?_ hρ)
      have := hml (Fin.cast hrank i)
      change φ (m (Fin.cast hrank i)) = l (Fin.cast hrank i) at this
      rw [this]
      exact hlr _
  -- nonemptiness of the radii of `Γ'`: push forward a family of `Γ`
  obtain ⟨C, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C * ‖x‖ := by
    let φc := LinearMap.toContinuousLinearMap φ
    exact ⟨‖φc‖, norm_nonneg _, fun x => φc.le_opNorm x⟩
  have hne : (lamRadii Γ').Nonempty := by
    obtain ⟨r, hr0, l, hlΓ, hli, hlr⟩ := lamRadii_nonempty Γ
    refine ⟨C * r, mul_nonneg hC.1 hr0, fun i => φ (l (Fin.cast hrank.symm i)),
      fun i => ⟨_, hlΓ _, rfl⟩, ?_, fun i => ?_⟩
    · exact (hli.comp _ (Fin.cast_injective _)).map' φ (LinearMap.ker_eq_bot.mpr hφ)
    · exact (hC.2 _).trans (mul_le_mul_of_nonneg_left (hlr _) hC.1)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt hne
    (show lam Γ' < lam Γ' + ε / (ρ + 1) by unfold lam; linarith [show 0 < ε / (ρ + 1) by positivity])
  have h1 := key r hr
  have h3 : ρ * (ε / (ρ + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have : ρ * r ≤ ρ * (lam Γ' + ε / (ρ + 1)) := mul_le_mul_of_nonneg_left hrlt.le hρ
  nlinarith

end Map

section Quotient

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- `‖[x]_T‖ ≤ ‖[x]_S‖` for `S ≤ T`. -/
theorem quotient_norm_mono (S T : Submodule ℝ V) (h : S ≤ T) (x : V) :
    ‖(Submodule.Quotient.mk x : V ⧸ T)‖ ≤ ‖(Submodule.Quotient.mk x : V ⧸ S)‖ := by
  rw [QuotientAddGroup.le_norm_iff]
  intro m hm
  have hm2 : (Submodule.Quotient.mk m : V ⧸ S) = Submodule.Quotient.mk x := hm
  have hm' : (Submodule.Quotient.mk m : V ⧸ T) = Submodule.Quotient.mk x := by
    rw [Submodule.Quotient.eq] at hm2 ⊢
    exact h hm2
  rw [← hm']
  exact Submodule.Quotient.norm_mk_le T m

/-- **The third isomorphism theorem is an isometry**: for `S ≤ T`, the
norm of `[[x]]` in `(V/S)/(T/S)` is the norm of `[x]` in `V/T`. -/
theorem quotientQuotient_norm (S T : Submodule ℝ V) (h : S ≤ T)
    (y : (V ⧸ S) ⧸ T.map S.mkQ) :
    ‖Submodule.quotientQuotientEquivQuotient S T h y‖ = ‖y‖ := by
  induction y using Submodule.Quotient.induction_on with
  | H z =>
  induction z using Submodule.Quotient.induction_on with
  | H x =>
  change ‖(Submodule.Quotient.mk x : V ⧸ T)‖ = _
  apply le_antisymm
  · rw [QuotientAddGroup.le_norm_iff]
    intro z hz
    induction z using Submodule.Quotient.induction_on with
    | H m =>
    have hm : (Submodule.Quotient.mk m : V ⧸ T) = Submodule.Quotient.mk x := by
      have := congrArg (Submodule.quotientQuotientEquivQuotient S T h) hz
      exact this
    rw [← hm]
    exact quotient_norm_mono S T h m
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, hm, hmlt⟩ := Submodule.Quotient.norm_mk_lt
      (Submodule.Quotient.mk x : V ⧸ T) hε
    have hmx : (Submodule.Quotient.mk (Submodule.Quotient.mk m : V ⧸ S) :
        (V ⧸ S) ⧸ T.map S.mkQ) = Submodule.Quotient.mk (Submodule.Quotient.mk x) := by
      apply (Submodule.quotientQuotientEquivQuotient S T h).injective
      exact hm
    rw [← hmx]
    calc _ ≤ ‖(Submodule.Quotient.mk m : V ⧸ S)‖ := Submodule.Quotient.norm_mk_le _ _
      _ ≤ ‖m‖ := Submodule.Quotient.norm_mk_le _ _
      _ ≤ _ := hmlt.le

/-- `λ_U(Γ)`: Zhang's `λ` of the image of `Γ` in `V ⧸ U` with the quotient norm. -/
def lamQ (U : Submodule ℝ V) (Γ : Submodule ℤ V) : ℝ :=
  lam (Γ.map (U.mkQ.restrictScalars ℤ))

theorem lamQ_nonneg (U : Submodule ℝ V) (Γ : Submodule ℤ V) : 0 ≤ lamQ U Γ :=
  lam_nonneg _

/-- `λ` of a lattice inside the real span of itself vanishes in the quotient:
`λ_{span Γ}(Γ) = 0`. -/
theorem lamQ_span_self (Γ : Submodule ℤ V) : lamQ (span ℝ (Γ : Set V)) Γ = 0 := by
  apply le_antisymm _ (lamQ_nonneg _ _)
  unfold lamQ
  set Γ' := Γ.map ((span ℝ (Γ : Set V)).mkQ.restrictScalars ℤ)
  have hzero : span ℝ (Γ' : Set (V ⧸ span ℝ (Γ : Set V))) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span hx)
  have hrank : finrank ℝ (span ℝ (Γ' : Set (V ⧸ span ℝ (Γ : Set V)))) = 0 := by
    rw [hzero]; exact finrank_bot ℝ _
  haveI : IsEmpty (Fin (finrank ℝ (span ℝ (Γ' : Set (V ⧸ span ℝ (Γ : Set V)))))) :=
    ⟨fun i => (Fin.cast hrank i).elim0⟩
  exact lam_le_of_mem ⟨le_rfl, fun i => isEmptyElim i, fun i => isEmptyElim i,
    linearIndependent_empty_type, fun i => isEmptyElim i⟩

/-- **One step of Lemma 5.1 inside a quotient.** For `U ≤ span Γ₁` and
`Γ₁ ≤ Γ`:
`λ_U(Γ) ≤ λ_{span Γ₁}(Γ) + r · λ_U(Γ₁)`, where `r` is the rank of the
image of `Γ₁` in `V ⧸ U`. -/
theorem lamQ_step (U : Submodule ℝ V) (Γ₁ Γ : Submodule ℤ V) (h₁ : Γ₁ ≤ Γ)
    (hU : U ≤ span ℝ (Γ₁ : Set V)) :
    lamQ U Γ ≤ lamQ (span ℝ (Γ₁ : Set V)) Γ +
      finrank ℝ (span ℝ ((Γ₁.map (U.mkQ.restrictScalars ℤ) : Submodule ℤ (V ⧸ U)) :
        Set (V ⧸ U))) * lamQ U Γ₁ := by
  set π := U.mkQ.restrictScalars ℤ
  set Γ₁' := Γ₁.map π
  set Γ' := Γ.map π
  have hstep := lam_le_lam_quotient_add Γ₁' Γ' (Submodule.map_mono h₁)
  set W' := span ℝ (Γ₁ : Set V)
  have hspan : span ℝ (Γ₁' : Set (V ⧸ U)) = W'.map U.mkQ := by
    simp only [Γ₁', π, Submodule.map_coe, W', Submodule.map_span]
    rfl
  -- identify the double quotient with `V ⧸ W'`
  change lam Γ' ≤ _
  refine hstep.trans_eq ?_
  congr 1
  let e := Submodule.quotientQuotientEquivQuotient U W' hU
  let e' : ((V ⧸ U) ⧸ (span ℝ (Γ₁' : Set (V ⧸ U)) : Submodule ℝ (V ⧸ U))) ≃ₗ[ℝ] V ⧸ W' :=
    (Submodule.quotEquivOfEq _ _ hspan).trans e
  have hnorm : ∀ y, ‖e' y‖ = ‖y‖ := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | H z =>
    change ‖e (Submodule.Quotient.mk z)‖ = ‖(Submodule.Quotient.mk z :
      (V ⧸ U) ⧸ (span ℝ (Γ₁' : Set (V ⧸ U)) : Submodule ℝ (V ⧸ U)))‖
    rw [quotientQuotient_norm]
    have hq : ∀ (S T : Submodule ℝ (V ⧸ U)), S = T → ∀ z : V ⧸ U,
        ‖(Submodule.Quotient.mk z : (V ⧸ U) ⧸ S)‖ = ‖(Submodule.Quotient.mk z : (V ⧸ U) ⧸ T)‖ := by
      rintro S T rfl z; rfl
    exact hq _ _ hspan.symm z
  refine (lam_map_isometry _ e' hnorm).symm.trans ?_
  unfold lamQ
  congr 1
  ext y
  simp only [Γ', π, Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
    Submodule.mkQ_apply]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩

/-- **Zhang, Lemma 5.1 (general filtration, quotient norms).** Let
`Γ₀ ≤ Γ₁ ≤ ⋯ ≤ Γ_N` with `W_k = span_ℝ Γ_k`. Then
`λ_{W₀}(Γ_N) ≤ Σ_{k < N} r_k λ_{W_k}(Γ_{k+1})`, with `r_k` the rank of the
graded piece `Γ_{k+1}/Γ_k ⊆ V ⧸ W_k`. -/
theorem zhang_lemma_5_1_general (Γ : ℕ → Submodule ℤ V) (hmono : Monotone Γ) (N : ℕ) :
    lamQ (span ℝ (Γ 0 : Set V)) (Γ N) ≤
      ∑ k ∈ Finset.range N,
        (finrank ℝ (span ℝ (((Γ (k + 1)).map
          ((span ℝ (Γ k : Set V)).mkQ.restrictScalars ℤ) : Submodule ℤ _) :
            Set (V ⧸ span ℝ (Γ k : Set V)))) : ℝ) *
          lamQ (span ℝ (Γ k : Set V)) (Γ (k + 1)) := by
  -- prove the stronger statement with an arbitrary top lattice `Γ M`, `M ≥ N`
  suffices h : ∀ n M, n ≤ M →
      lamQ (span ℝ (Γ 0 : Set V)) (Γ M) ≤ lamQ (span ℝ (Γ n : Set V)) (Γ M) +
        ∑ k ∈ Finset.range n,
          (finrank ℝ (span ℝ (((Γ (k + 1)).map
            ((span ℝ (Γ k : Set V)).mkQ.restrictScalars ℤ) : Submodule ℤ _) :
              Set (V ⧸ span ℝ (Γ k : Set V)))) : ℝ) *
            lamQ (span ℝ (Γ k : Set V)) (Γ (k + 1)) by
    have := h N N le_rfl
    rwa [lamQ_span_self, zero_add] at this
  intro n
  induction n with
  | zero => intro M _; simp
  | succ n ih =>
    intro M hM
    have h1 := ih M (Nat.le_of_succ_le hM)
    have h2 := lamQ_step (span ℝ (Γ n : Set V)) (Γ (n + 1)) (Γ M) (hmono hM)
      (span_mono (hmono (Nat.le_succ n)))
    rw [Finset.sum_range_succ]
    linarith

/-- **Zhang, Lemma 5.1 with comparison constants `ρ`.** If each graded
piece `Γ_{k+1}/Γ_k ⊆ V ⧸ W_k` carries a second norm through an injective
linear `φ_k : V ⧸ W_k → E` (e.g. the sup norm of sections on a divisor),
with `‖x‖_quot ≤ ρ_k ‖φ_k x‖` on the span of the piece, then
`λ(Γ_N) ≤ Σ_k r_k ρ_k λ'_k` where `λ'_k` is `λ` of the piece in `E`.
Stated with `Γ₀ = 0` and the left side `λ(Γ_N)` read in `V ⧸ 0`. -/
theorem zhang_lemma_5_1_comparison {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)]
    [∀ k, NormedSpace ℝ (E k)]
    (Γ : ℕ → Submodule ℤ V) (hmono : Monotone Γ) (N : ℕ)
    (φ : ∀ k : ℕ, (V ⧸ span ℝ (Γ k : Set V)) →ₗ[ℝ] E k) (hφ : ∀ k, Function.Injective (φ k))
    (ρ : ℕ → ℝ) (hρ : ∀ k, 0 ≤ ρ k) (hnorm : ∀ k y, ‖y‖ ≤ ρ k * ‖φ k y‖) :
    lamQ (span ℝ (Γ 0 : Set V)) (Γ N) ≤
      ∑ k ∈ Finset.range N,
        (finrank ℝ (span ℝ (((Γ (k + 1)).map
          ((span ℝ (Γ k : Set V)).mkQ.restrictScalars ℤ) : Submodule ℤ _) :
            Set (V ⧸ span ℝ (Γ k : Set V)))) : ℝ) *
          (ρ k * lam (((Γ (k + 1)).map
            ((span ℝ (Γ k : Set V)).mkQ.restrictScalars ℤ)).map ((φ k).restrictScalars ℤ))) := by
  refine (zhang_lemma_5_1_general Γ hmono N).trans (Finset.sum_le_sum fun k _ => ?_)
  exact mul_le_mul_of_nonneg_left (lam_le_mul_lam_map _ (φ k) (hφ k) (hρ k) (hnorm k))
    (Nat.cast_nonneg _)

/-- `λ_0(Γ) = λ(Γ)`: the quotient by `0` is isometric to `V`. -/
theorem lamQ_bot (Γ : Submodule ℤ V) : lamQ (⊥ : Submodule ℝ V) Γ = lam Γ := by
  let e : V ≃ₗ[ℝ] V ⧸ (⊥ : Submodule ℝ V) := (Submodule.quotEquivOfEqBot ⊥ rfl).symm
  have he : ∀ x, ‖e x‖ = ‖x‖ := by
    intro x
    change ‖(Submodule.Quotient.mk x : V ⧸ (⊥ : Submodule ℝ V))‖ = ‖x‖
    apply le_antisymm (Submodule.Quotient.norm_mk_le _ _)
    rw [QuotientAddGroup.le_norm_iff]
    intro m hm
    have hm2 : (Submodule.Quotient.mk m : V ⧸ (⊥ : Submodule ℝ V)) = Submodule.Quotient.mk x := hm
    rw [Submodule.Quotient.eq, Submodule.mem_bot, sub_eq_zero] at hm2
    rw [hm2]
  rw [← lam_map_isometry Γ e he]
  rfl

/-- **Zhang, Lemma 5.1** for a filtration `0 = Γ₀ ≤ Γ₁ ≤ ⋯ ≤ Γ_N`, with
comparison constants `ρ_k` for norms `‖·‖'` on the graded pieces:
`λ(Γ_N) ≤ Σ_{k<N} rank(Γ_{k+1}/Γ_k) · ρ_k · λ'(Γ_{k+1}/Γ_k)`. -/
theorem zhang_lemma_5_1 {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)]
    [∀ k, NormedSpace ℝ (E k)]
    (Γ : ℕ → Submodule ℤ V) (hmono : Monotone Γ) (h0 : Γ 0 = ⊥) (N : ℕ)
    (φ : ∀ k : ℕ, (V ⧸ span ℝ (Γ k : Set V)) →ₗ[ℝ] E k) (hφ : ∀ k, Function.Injective (φ k))
    (ρ : ℕ → ℝ) (hρ : ∀ k, 0 ≤ ρ k) (hnorm : ∀ k y, ‖y‖ ≤ ρ k * ‖φ k y‖) :
    lam (Γ N) ≤
      ∑ k ∈ Finset.range N,
        (finrank ℝ (span ℝ (((Γ (k + 1)).map
          ((span ℝ (Γ k : Set V)).mkQ.restrictScalars ℤ) : Submodule ℤ _) :
            Set (V ⧸ span ℝ (Γ k : Set V)))) : ℝ) *
          (ρ k * lam (((Γ (k + 1)).map
            ((span ℝ (Γ k : Set V)).mkQ.restrictScalars ℤ)).map ((φ k).restrictScalars ℤ))) := by
  have h := zhang_lemma_5_1_comparison Γ hmono N φ hφ ρ hρ hnorm
  have hspan : span ℝ (Γ 0 : Set V) = ⊥ := by rw [h0]; simp
  rwa [hspan, lamQ_bot] at h

end Quotient

end ArithCoh.Zhang
