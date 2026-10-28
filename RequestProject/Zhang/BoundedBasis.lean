import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-!
# Zhang (1992), Lemma 1.7: bases with bounded coefficients

Zhang, *Positive line bundles on arithmetic surfaces*, Ann. of Math. 136
(1992), §1, Lemma 1.7: *Let `s₁, …, sₙ` be linearly independent elements of
full rank in a free abelian group `G`. Then a basis `e₁, …, eₙ` of `G` can
be found such that, in `G ⊗ ℚ`, `eᵢ = ∑ aᵢⱼ sⱼ` with `|aᵢⱼ| ≤ 1`.*

We prove it without tensoring with `ℚ`: the conclusion is stated as
`m • eᵢ = ∑ⱼ cᵢⱼ • sⱼ` with integers `|cᵢⱼ| ≤ m` for one `m > 0`, i.e.
`aᵢⱼ = cᵢⱼ / m`. The proof is a variant of Zhang's induction: after passing
to integer coordinates with respect to `s` (scaled by the index `m`), a
lattice `Λ ⊆ ℤⁿ` containing `m ℤⁿ` has a basis inside the box `[-m, m]ⁿ`.

As a consequence we obtain Zhang's inequality
`λ(Γ) ≤ μ(Γ) ≤ rank(Γ) λ(Γ)` in the form used in the paper: from `n`
independent lattice vectors of norm `≤ r` one gets a basis of norm
`≤ n r` (`exists_basis_norm_le`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Zhang

open Submodule

/-! ## Lattices in `ℤⁿ` containing `m ℤⁿ` -/

/-- The inclusion `ℤⁿ → ℤⁿ⁺¹`, `v ↦ (0, v)`. -/
def consZero (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin (n + 1) → ℤ) where
  toFun v := Fin.cons 0 v
  map_add' v w := by
    ext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp
  map_smul' c v := by
    ext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp

@[simp] theorem consZero_zero (n : ℕ) (v : Fin n → ℤ) : consZero n v 0 = 0 := rfl

@[simp] theorem consZero_succ (n : ℕ) (v : Fin n → ℤ) (j : Fin n) :
    consZero n v j.succ = v j := rfl

theorem consZero_injective (n : ℕ) : Function.Injective (consZero n) := by
  intro v w h
  funext j
  have := congrFun h j.succ
  simpa using this

/-- Every element of the span of `consZero ∘ f` has zeroth coordinate `0`. -/
theorem span_consZero_zero {n : ℕ} (f : Fin n → Fin n → ℤ)
    (y : Fin (n + 1) → ℤ) (hy : y ∈ span ℤ (Set.range (consZero n ∘ f))) :
    y 0 = 0 := by
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; rfl
  | zero => rfl
  | add x z _ _ hx hz => simp [hx, hz]
  | smul c x _ hx => simp [hx]

/-- **Box lemma.** A sublattice `Λ ⊆ ℤⁿ` containing `m • eⱼ` for all `j`
(`m > 0`) has `n` linearly independent generators with all coordinates in
`[-m, m]`. -/
theorem exists_box_basis (m : ℤ) (hm : 0 < m) :
    ∀ (n : ℕ) (Λ : Submodule ℤ (Fin n → ℤ)),
      (∀ j, m • (Pi.single j 1 : Fin n → ℤ) ∈ Λ) →
      ∃ e : Fin n → Fin n → ℤ, (∀ i, e i ∈ Λ) ∧ LinearIndependent ℤ e ∧
        Λ ≤ span ℤ (Set.range e) ∧ ∀ i j, |e i j| ≤ m := by
  intro n
  induction n with
  | zero =>
    intro Λ _
    refine ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type, ?_,
      fun i => i.elim0⟩
    intro v _
    have : v = 0 := funext fun i => i.elim0
    rw [this]; exact zero_mem _
  | succ n ih =>
    intro Λ hΛ
    -- the lattice of vectors with zeroth coordinate `0`
    set Λ' := Λ.comap (consZero n) with hΛ'
    have hΛ'm : ∀ j, m • (Pi.single j 1 : Fin n → ℤ) ∈ Λ' := by
      intro j
      rw [hΛ', mem_comap]
      convert hΛ j.succ using 1
      ext k
      refine Fin.cases ?_ (fun l => ?_) k
      · simp
      · simp [Pi.single_apply, Fin.succ_inj]
    obtain ⟨f, hfΛ, hfli, hfspan, hfbox⟩ := ih Λ' hΛ'm
    -- the minimal positive zeroth coordinate `g`
    have hex : ∃ k : ℕ, ∃ v ∈ Λ, v 0 = (k + 1 : ℕ) := by
      refine ⟨m.toNat - 1, m • Pi.single 0 1, hΛ 0, ?_⟩
      have : ((m.toNat - 1 + 1 : ℕ) : ℤ) = m := by
        rw [Nat.sub_add_cancel (by omega)]; exact Int.toNat_of_nonneg hm.le
      simp [this]
    classical
    set k := Nat.find hex with hk
    obtain ⟨w₀, hw₀Λ, hw₀⟩ := Nat.find_spec hex
    set g : ℤ := ((k + 1 : ℕ) : ℤ) with hg
    have hgpos : 0 < g := by rw [hg]; positivity
    have hmin : ∀ v ∈ Λ, 0 < v 0 → g ≤ v 0 := by
      intro v hv hpos
      have hle : k ≤ (v 0).toNat - 1 :=
        Nat.find_min' hex ⟨v, hv, by
          rw [Nat.sub_add_cancel (by omega)]; exact (Int.toNat_of_nonneg hpos.le).symm⟩
      rw [hg]; push_cast; omega
    have hgm : g ≤ m := by
      have := hmin _ (hΛ 0) (by simp [hm])
      simpa using this
    -- reduce the other coordinates of `w₀` modulo `m`
    set w : Fin (n + 1) → ℤ := fun j => if j = 0 then g else w₀ j % m with hw
    have hwΛ : w ∈ Λ := by
      have heq : w = w₀ - ∑ j : Fin (n + 1),
          (if j = 0 then 0 else w₀ j / m) • (m • (Pi.single j 1 : Fin (n + 1) → ℤ)) := by
        ext l
        simp only [hw, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        by_cases hl : l = 0
        · subst hl; simp [hw₀, hg]
        · simp [hl, Int.emod_def]; ring
      rw [heq]
      refine sub_mem hw₀Λ (sum_mem fun j _ => smul_mem _ _ (hΛ j))
    have hw0 : w 0 = g := by simp [hw]
    refine ⟨Fin.cons w (consZero n ∘ f), ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hwΛ (fun j => ?_) i
      simpa using hfΛ j
    · refine LinearIndependent.fin_cons' w _ ?_ ?_
      · exact (LinearMap.linearIndependent_iff (consZero n)
          (LinearMap.ker_eq_bot.mpr (consZero_injective n))).mpr hfli
      · intro c y hcy
        have h0 := congrFun hcy 0
        have hy0 := span_consZero_zero f y y.2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw0, hy0, add_zero,
          Pi.zero_apply] at h0
        rcases mul_eq_zero.mp h0 with h | h
        · exact h
        · exact absurd h hgpos.ne'
    · intro v hv
      -- divide the zeroth coordinate by `g`
      set q := v 0 / g with hq
      have hr : v 0 - q * g = v 0 % g := by rw [hq, Int.emod_def]; ring
      have hu : v - q • w ∈ Λ := sub_mem hv (smul_mem _ _ hwΛ)
      have hu0 : (v - q • w) 0 = 0 := by
        have hr0 : v 0 % g = 0 := by
          by_contra hne
          have hpos : 0 < v 0 % g :=
            lt_of_le_of_ne (Int.emod_nonneg _ hgpos.ne') (Ne.symm hne)
          have := hmin (v - q • w) hu (by
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw0]; linarith)
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw0] at this
          have := Int.emod_lt_of_pos (v 0) hgpos
          linarith
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw0]; linarith
      have htail : v - q • w = consZero n (Fin.tail (v - q • w)) := by
        ext l
        refine Fin.cases ?_ (fun j => ?_) l
        · simpa using hu0
        · rfl
      have htailΛ : Fin.tail (v - q • w) ∈ Λ' := by
        rw [hΛ', mem_comap, ← htail]; exact hu
      have hspan' := hfspan htailΛ
      have hv' : v = q • w + consZero n (Fin.tail (v - q • w)) := by
        rw [← htail]; abel
      rw [hv']
      refine add_mem (smul_mem _ _ (subset_span ⟨0, by simp⟩)) ?_
      have hmap : (span ℤ (Set.range f)).map (consZero n) ≤
          span ℤ (Set.range (Fin.cons w (consZero n ∘ f) : Fin (n + 1) → _)) := by
        rw [Submodule.map_span]
        refine span_mono ?_
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j.succ, by simp⟩
      exact hmap (mem_map_of_mem hspan')
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp only [Fin.cons_zero]
        by_cases hj : j = 0
        · rw [hj, hw0, abs_of_pos hgpos]; exact hgm
        · simp only [hw, hj, if_false]
          rw [abs_of_nonneg (Int.emod_nonneg _ hm.ne')]
          exact (Int.emod_lt_of_pos _ hm).le
      · simp only [Fin.cons_succ, Function.comp_apply]
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp; exact hm.le
        · simpa using hfbox i' j'

/-! ## Lemma 1.7 -/

variable {G : Type*} [AddCommGroup G]

/-- **Zhang, Lemma 1.7** (index form). Let `s : Fin n → G` be linearly
independent and suppose `m • G ⊆ span s` for some `m > 0` (finite index,
see `exists_index_of_finrank` for the full-rank form). Then there is a
basis `e` of `G` with `m • eᵢ = ∑ⱼ cᵢⱼ • sⱼ`, `|cᵢⱼ| ≤ m`; that is,
`eᵢ = ∑ aᵢⱼ sⱼ` in `G ⊗ ℚ` with `|aᵢⱼ| ≤ 1`. -/
theorem exists_bounded_basis_of_index [Module.IsTorsionFree ℤ G] {n : ℕ}
    (s : Fin n → G) (hs : LinearIndependent ℤ s) (m : ℤ) (hm : 0 < m)
    (hidx : ∀ x : G, m • x ∈ span ℤ (Set.range s)) :
    ∃ (e : Module.Basis (Fin n) ℤ G) (c : Fin n → Fin n → ℤ),
      (∀ i, m • e i = ∑ j, c i j • s j) ∧ ∀ i j, |c i j| ≤ m := by
  classical
  set bN := Module.Basis.span hs with hbN
  -- integer coordinates of `m • x` with respect to `s`
  let mul_m : G →ₗ[ℤ] span ℤ (Set.range s) :=
    (LinearMap.lsmul ℤ G m).codRestrict _ hidx
  let coord : G →ₗ[ℤ] (Fin n → ℤ) :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toLinearMap ∘ₗ
      bN.repr.toLinearMap ∘ₗ mul_m
  have hcoord_spec : ∀ x, m • x = ∑ j, coord x j • s j := by
    intro x
    have h := bN.sum_repr (mul_m x)
    have h' := congrArg Subtype.val h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    simp only [hbN, Module.Basis.span_apply] at h'
    have hmx : ((mul_m x : span ℤ (Set.range s)) : G) = m • x := rfl
    rw [← hmx, ← h']
    rfl
  have hcoord_inj : Function.Injective coord := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have := hcoord_spec x
    simp only [hx, Pi.zero_apply, zero_smul, Finset.sum_const_zero] at this
    have hreg : IsSMulRegular G m :=
      Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero hm.ne')
    exact hreg (show m • x = m • (0 : G) by rw [this, smul_zero])
  have hcoord_s : ∀ j, coord (s j) = m • Pi.single j 1 := by
    intro j
    apply funext
    intro l
    have hsj : mul_m (s j) = m • bN j := by
      apply Subtype.ext
      simp [mul_m, hbN, Module.Basis.span_apply]
    simp only [coord, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, hsj,
      map_smul, Module.Basis.repr_self, Finsupp.linearEquivFunOnFinite_apply,
      Finsupp.smul_apply, Finsupp.single_apply, Pi.smul_apply, Pi.single_apply, eq_comm]
  set Λ := LinearMap.range coord with hΛ
  obtain ⟨E, hEΛ, hEli, hEspan, hEbox⟩ := exists_box_basis m hm n Λ
    (fun j => ⟨s j, hcoord_s j⟩)
  choose e he using hEΛ
  have hli : LinearIndependent ℤ e := by
    have : coord ∘ e = E := funext he
    exact LinearIndependent.of_comp coord (this ▸ hEli)
  have hsp : ⊤ ≤ span ℤ (Set.range e) := by
    intro x _
    have hx : coord x ∈ span ℤ (Set.range E) := hEspan ⟨x, rfl⟩
    rw [mem_span_range_iff_exists_fun] at hx ⊢
    obtain ⟨a, ha⟩ := hx
    refine ⟨a, hcoord_inj ?_⟩
    rw [map_sum, ← ha]
    simp [he]
  refine ⟨Module.Basis.mk hli hsp, E, fun i => ?_, hEbox⟩
  rw [Module.Basis.mk_apply, hcoord_spec, he]

/-- Full rank implies finite index: if `G` is free of rank `n` and
`s : Fin n → G` is linearly independent, then some `m > 0` has
`m • G ⊆ span s`. -/
theorem exists_index_of_finrank [Module.Free ℤ G] [Module.Finite ℤ G] {n : ℕ}
    (s : Fin n → G) (hs : LinearIndependent ℤ s) (hn : Module.finrank ℤ G = n) :
    ∃ m : ℤ, 0 < m ∧ ∀ x : G, m • x ∈ span ℤ (Set.range s) := by
  classical
  -- each element has a nonzero multiple in `span s`
  have hone : ∀ x : G, ∃ c : ℤ, c ≠ 0 ∧ c • x ∈ span ℤ (Set.range s) := by
    intro x
    by_contra hcon
    push_neg at hcon
    have hli : LinearIndependent ℤ (Fin.cons x s : Fin (n + 1) → G) := by
      refine LinearIndependent.fin_cons' x s hs fun c y hcy => ?_
      by_contra hc
      apply hcon c hc
      have : c • x = -(y : G) := eq_neg_of_add_eq_zero_left hcy
      rw [this]; exact neg_mem y.2
    have := hli.fintype_card_le_finrank
    simp [hn] at this
  -- take the product over a basis
  set b := Module.Free.chooseBasis ℤ G
  choose c hc0 hcmem using fun i => hone (b i)
  refine ⟨|∏ i, c i|, abs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hc0 i), ?_⟩
  have hbi : ∀ i, |∏ i, c i| • b i ∈ span ℤ (Set.range s) := by
    intro i
    have hdvd : c i ∣ |∏ i, c i| :=
      (Finset.dvd_prod_of_mem c (Finset.mem_univ i)).trans (self_dvd_abs _)
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, mul_comm, mul_smul]
    exact smul_mem _ _ (hcmem i)
  intro x
  rw [← b.sum_repr x, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  rw [smul_comm]
  exact smul_mem _ _ (hbi i)

/-- **Zhang, Lemma 1.7.** Let `s₁, …, sₙ` be linearly independent elements
of full rank in a free abelian group `G`. Then there are a basis `e` of
`G`, an integer `m > 0` and integers `|cᵢⱼ| ≤ m` with
`m • eᵢ = ∑ⱼ cᵢⱼ • sⱼ`. -/
theorem zhang_lemma_1_7 [Module.Free ℤ G] [Module.Finite ℤ G] {n : ℕ}
    (s : Fin n → G) (hs : LinearIndependent ℤ s) (hn : Module.finrank ℤ G = n) :
    ∃ (m : ℤ) (e : Module.Basis (Fin n) ℤ G) (c : Fin n → Fin n → ℤ), 0 < m ∧
      (∀ i, m • e i = ∑ j, c i j • s j) ∧ ∀ i j, |c i j| ≤ m := by
  obtain ⟨m, hm, hidx⟩ := exists_index_of_finrank s hs hn
  obtain ⟨e, c, hc, hbox⟩ := exists_bounded_basis_of_index s hs m hm hidx
  exact ⟨m, e, c, hm, hc, hbox⟩

/-! ## `μ(Γ) ≤ rank(Γ) λ(Γ)` -/

/-- **Zhang, §1, `λ(Γ) ≤ μ(Γ) ≤ rank Γ · λ(Γ)`**, the nontrivial half.
For a lattice `Γ` (a free abelian group of rank `n` in a real normed
space), if `n` linearly independent lattice vectors have norm `≤ r`, then
`Γ` has a basis of vectors of norm `≤ n r`. -/
theorem exists_basis_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Submodule ℤ E) [Module.Free ℤ Γ] [Module.Finite ℤ Γ] {n : ℕ}
    (s : Fin n → Γ) (hs : LinearIndependent ℤ s) (hn : Module.finrank ℤ Γ = n)
    (r : ℝ) (hr : ∀ j, ‖(s j : E)‖ ≤ r) :
    ∃ e : Module.Basis (Fin n) ℤ Γ, ∀ i, ‖(e i : E)‖ ≤ n * r := by
  obtain ⟨m, e, c, hm, hc, hbox⟩ := zhang_lemma_1_7 s hs hn
  refine ⟨e, fun i => ?_⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (m : ℝ) • (e i : E) = ∑ j, (c i j : ℝ) • (s j : E) := by
    have := congrArg Subtype.val (hc i)
    simp only [Submodule.coe_smul, Submodule.coe_sum] at this
    simpa [← Int.cast_smul_eq_zsmul ℝ] using this
  have h2 : ‖(m : ℝ) • (e i : E)‖ ≤ ∑ j : Fin n, (m : ℝ) * r := by
    rw [h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hcij : |(c i j : ℝ)| ≤ m := by exact_mod_cast hbox i j
    exact mul_le_mul hcij (hr j) (norm_nonneg _) hmR.le
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hmR, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h2
  nlinarith

end ArithCoh.Zhang
