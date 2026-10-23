module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
public import Lean.Elab.Tactic.Omega
public import Lean.Elab.Tactic.Ext

/-!
# Iteration 3: alternating Čech systems indexed by finite sets

A *Čech system* over a finite linearly ordered index type `ι` is a family of `R`-modules `M I`
indexed by `I : Finset ι`, with `R`-linear "restriction" maps `ρ : M I → M J` for `I ⊆ J`
(functorial).  The basic example is `M I = F(⋂_{i ∈ I} Uᵢ)` for a sheaf `F` and a finite family of
opens; then `M ∅` is the augmentation term.

* `sgn i I = (-1)^{#{k ∈ I | k < i}}` is the sign of inserting `i` into `I`;
* `System.d` is the alternating differential
  `(d c)_J = ∑_{i ∈ J} sgn i (J \ {i}) • ρ (c (J \ {i}))`, on *all* cochains `∀ I, M I` (it
  raises the cardinality by one);
* `System.d_d : d ∘ d = 0` **(C1)**;
* `System.cone_identity`: the "insert `k`" contraction identity, the combinatorial heart of every
  contracting homotopy in this iteration (local contractions of Čech complexes, the
  partition-of-unity argument for localizing systems, and the Laurent monomial complexes).

A cochain is *of cardinality `n`* (`Conc n c`) if it vanishes off the sets of cardinality `n`; a
Čech `q`-cochain has cardinality `q + 1`.
-/

@[expose] public section

noncomputable section

namespace ArithCoh.CechSys

open Finset

universe u v w

variable {ι : Type u} [LinearOrder ι]

/-! ### Signs -/

/-- The sign `(-1)^{#{k ∈ I | k < i}}` of inserting `i` into `I`. -/
def sgn (i : ι) (I : Finset ι) : ℤ := (-1) ^ (I.filter (· < i)).card

lemma sgn_mul_self (i : ι) (I : Finset ι) : sgn i I * sgn i I = 1 := by
  unfold sgn
  rw [← pow_add, ← two_mul, pow_mul]
  simp

@[simp] lemma sgn_empty (i : ι) : sgn i (∅ : Finset ι) = 1 := by simp [sgn]

lemma sgn_insert_of_lt {i a : ι} (I : Finset ι) (h : i < a) (hi : i ∉ I) :
    sgn a (insert i I) = -sgn a I := by
  unfold sgn
  rw [filter_insert, if_pos h, card_insert_of_notMem (by simp [hi])]
  ring

lemma sgn_insert_of_gt {i a : ι} (I : Finset ι) (h : a < i) :
    sgn a (insert i I) = sgn a I := by
  unfold sgn
  rw [filter_insert, if_neg (not_lt.2 h.le)]

/-- **The sign rule**: inserting `i` then `a` versus `a` then `i`. -/
theorem sgn_swap {i a : ι} {I : Finset ι} (hia : i ≠ a) (hi : i ∉ I) (ha : a ∉ I) :
    sgn i I * sgn a (insert i I) = -(sgn a I * sgn i (insert a I)) := by
  rcases lt_or_gt_of_ne hia with h | h
  · rw [sgn_insert_of_lt I h hi, sgn_insert_of_gt I h]; ring
  · rw [sgn_insert_of_gt I h, sgn_insert_of_lt I h ha]; ring

/-- The sign rule in the form used for contractions. -/
theorem sgn_swap' {i a : ι} {I : Finset ι} (hia : i ≠ a) (hi : i ∉ I) (ha : a ∉ I) :
    sgn i I * sgn a I = -(sgn a (insert i I) * sgn i (insert a I)) := by
  rcases lt_or_gt_of_ne hia with h | h
  · rw [sgn_insert_of_lt I h hi, sgn_insert_of_gt I h]; ring
  · rw [sgn_insert_of_gt I h, sgn_insert_of_lt I h ha]; ring

/-! ### Systems -/

/-- A **Čech system**: modules indexed by finite subsets of `ι`, with functorial restriction maps
for inclusions. -/
structure System (ι : Type u) (R : Type w) [CommRing R] where
  /-- The module attached to `I`. -/
  M : Finset ι → Type v
  [grp : ∀ I, AddCommGroup (M I)]
  [mod : ∀ I, Module R (M I)]
  /-- Restriction along `I ⊆ J`. -/
  ρ : ∀ {I J : Finset ι}, I ⊆ J → M I →ₗ[R] M J
  ρ_id : ∀ (I : Finset ι) (x : M I), ρ (subset_refl I) x = x
  ρ_comp : ∀ {I J K : Finset ι} (h₁ : I ⊆ J) (h₂ : J ⊆ K) (x : M I),
    ρ h₂ (ρ h₁ x) = ρ (h₁.trans h₂) x

attribute [instance] System.grp System.mod

namespace System

variable {R : Type w} [CommRing R] (S : System.{u, v, w} ι R)

/-- Cochains: arbitrary families `c I ∈ M I`. -/
abbrev Cochain : Type (max u v) := ∀ I, S.M I

variable {S}

omit [LinearOrder ι] in
lemma ρ_congr {I I' J : Finset ι} (h : I = I') (h₁ : I ⊆ J) (h₂ : I' ⊆ J) (c : S.Cochain) :
    S.ρ h₁ (c I) = S.ρ h₂ (c I') := by
  subst h; rfl

omit [LinearOrder ι] in
lemma ρ_eq_of_eq {I J : Finset ι} (h : I = J) (h₁ : I ⊆ J) (c : S.Cochain) :
    S.ρ h₁ (c I) = c J := by
  subst h; exact S.ρ_id _ _

variable (S)

/-- **The alternating Čech differential.** -/
def d : S.Cochain →ₗ[R] S.Cochain where
  toFun c J := ∑ i ∈ J, sgn i (J.erase i) • S.ρ (erase_subset i J) (c (J.erase i))
  map_add' c c' := by
    funext J
    simp only [Pi.add_apply, map_add, smul_add, sum_add_distrib]
  map_smul' r c := by
    funext J
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_comm]

lemma d_apply (c : S.Cochain) (J : Finset ι) :
    S.d c J = ∑ i ∈ J, sgn i (J.erase i) • S.ρ (erase_subset i J) (c (J.erase i)) := rfl

/-- **(C1) `d ∘ d = 0`.** -/
theorem d_d (c : S.Cochain) : S.d (S.d c) = 0 := by
  classical
  funext K
  simp only [d_apply, map_sum, map_zsmul, S.ρ_comp, smul_sum, smul_smul, Pi.zero_apply]
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [mem_sigma, mem_erase] at hp
    obtain ⟨hi, hji, hj⟩ := hp
    dsimp only
    have hI : (K.erase i).erase j = (K.erase j).erase i := erase_right_comm
    rw [ρ_congr (S := S) hI _ ((erase_subset i _).trans ((erase_subset j K)))]
    rw [← add_smul]
    convert zero_smul ℤ _ using 2
    obtain ⟨I, hIdef⟩ : ∃ I, I = (K.erase j).erase i := ⟨_, rfl⟩
    have hjI : j ∉ I := by simp [hIdef]
    have hiI : i ∉ I := by simp [hIdef]
    have e1 : K.erase i = insert j I := by
      rw [hIdef, ← hI, insert_erase (mem_erase.2 ⟨hji, hj⟩)]
    have e2 : K.erase j = insert i I := by
      rw [hIdef, insert_erase (mem_erase.2 ⟨Ne.symm hji, hi⟩)]
    rw [hI, ← hIdef, e1, e2]
    have := sgn_swap (I := I) hji hjI hiI
    linarith [this]
  · rintro ⟨i, j⟩ hp _ h
    simp only [mem_sigma, mem_erase] at hp
    simp only [Sigma.mk.injEq] at h
    exact hp.2.1 h.1
  · rintro ⟨i, j⟩ hp
    simp only [mem_sigma, mem_erase] at hp ⊢
    exact ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩
  · rintro ⟨i, j⟩ _
    rfl

/-! ### Cardinality bookkeeping -/

/-- `c` is concentrated on the sets of cardinality `n`. -/
def Conc (n : ℕ) (c : S.Cochain) : Prop := ∀ I : Finset ι, I.card ≠ n → c I = 0

variable {S}

lemma Conc.d {n : ℕ} {c : S.Cochain} (hc : S.Conc n c) : S.Conc (n + 1) (S.d c) := by
  intro J hJ
  rw [d_apply]
  refine sum_eq_zero fun i hi => ?_
  rw [hc, map_zero, smul_zero]
  rw [card_erase_of_mem hi]
  intro h
  apply hJ
  have := card_pos.2 ⟨i, hi⟩
  omega

omit [LinearOrder ι] in
lemma Conc.add {n : ℕ} {c c' : S.Cochain} (hc : S.Conc n c) (hc' : S.Conc n c') :
    S.Conc n (c + c') := fun I hI => by simp [hc I hI, hc' I hI]

omit [LinearOrder ι] in
lemma Conc.sub {n : ℕ} {c c' : S.Cochain} (hc : S.Conc n c) (hc' : S.Conc n c') :
    S.Conc n (c - c') := fun I hI => by simp [hc I hI, hc' I hI]

omit [LinearOrder ι] in
lemma Conc.smul {n : ℕ} {c : S.Cochain} (hc : S.Conc n c) (r : R) : S.Conc n (r • c) :=
  fun I hI => by simp [hc I hI]

omit [LinearOrder ι] in
lemma Conc.sum {n : ℕ} {α : Type*} (s : Finset α) {c : α → S.Cochain}
    (hc : ∀ a ∈ s, S.Conc n (c a)) : S.Conc n (∑ a ∈ s, c a) := fun I hI => by
  rw [Finset.sum_apply]
  exact sum_eq_zero fun a ha => hc a ha I hI

variable (S)

/-- **Exactness of the Čech complex in Čech degree `q`** (cardinality `q + 1`). -/
def ExactAt (q : ℕ) : Prop :=
  ∀ c : S.Cochain, S.Conc (q + 1) c → S.d c = 0 → ∃ b : S.Cochain, S.Conc q b ∧ S.d b = c


/-! ### Support in a subset of the index type -/

/-- `c` is supported on the subsets of `T`. -/
def Supp (T : Finset ι) (c : S.Cochain) : Prop := ∀ I : Finset ι, ¬ I ⊆ T → c I = 0

/-- **The differential at `J ∪ {a}` for `a` larger than every element of `J`.** -/
theorem d_insert_max (c : S.Cochain) {a : ι} {J : Finset ι} (haJ : ∀ x ∈ J, x < a) :
    S.d c (insert a J) = (-1 : ℤ) ^ J.card • S.ρ (subset_insert a J) (c J) +
      ∑ i ∈ J, sgn i (J.erase i) •
        S.ρ (insert_subset_insert a (erase_subset i J)) (c (insert a (J.erase i))) := by
  have ha : a ∉ J := fun h => lt_irrefl a (haJ a h)
  rw [d_apply, sum_insert ha]
  congr 1
  · rw [ρ_congr (S := S) (erase_insert ha) _ (subset_insert a J) c, erase_insert ha]
    congr 1
    unfold sgn
    rw [filter_true_of_mem haJ]
  · refine sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    have he : (insert a J).erase i = insert a (J.erase i) := erase_insert_of_ne (Ne.symm hia)
    rw [ρ_congr (S := S) he _ (insert_subset_insert a (erase_subset i J)) c, he,
      sgn_insert_of_gt _ (haJ i hi)]

/-- **The differential on a pair** `{i, j}` with `i < j`. -/
theorem d_pair (c : S.Cochain) {i j : ι} (h : i < j) :
    S.d c {i, j} = S.ρ (by simp) (c {j}) - S.ρ (by simp) (c {i}) := by
  have hij : i ∉ ({j} : Finset ι) := by simp [h.ne]
  rw [d_apply, sum_insert hij, sum_singleton]
  have e1 : ({i, j} : Finset ι).erase i = {j} := by
    rw [erase_insert hij]
  have e2 : ({i, j} : Finset ι).erase j = {i} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · rfl
      · exact absurd rfl hx
    · rintro rfl; exact ⟨h.ne, Or.inl rfl⟩
  rw [ρ_congr (S := S) e1 _ (by simp) c, ρ_congr (S := S) e2 _ (by simp) c, e1, e2]
  have s1 : sgn i ({j} : Finset ι) = 1 := by
    unfold sgn; rw [filter_singleton, if_neg (not_lt.2 h.le)]; simp
  have s2 : sgn j ({i} : Finset ι) = -1 := by
    unfold sgn; rw [filter_singleton, if_pos h]; simp
  rw [s1, s2, one_smul, neg_smul, one_smul, sub_eq_add_neg]

/-! ### The cone (insert `k`) identity -/

/-- The "insert `k`" contraction: `(cone k c) I = sgn k I • c (I ∪ {k})` if `k ∉ I`, else `0`.
It takes values in the shifted system `I ↦ M (insert k I)`. -/
def cone (k : ι) (c : S.Cochain) (I : Finset ι) : S.M (insert k I) :=
  if k ∈ I then 0 else sgn k I • c (insert k I)

lemma cone_add (k : ι) (c c' : S.Cochain) (I : Finset ι) :
    S.cone k (c + c') I = S.cone k c I + S.cone k c' I := by
  unfold cone; split_ifs <;> simp [smul_add]

lemma cone_smul (k : ι) (r : R) (c : S.Cochain) (I : Finset ι) :
    S.cone k (r • c) I = r • S.cone k c I := by
  unfold cone; split_ifs
  · simp
  · rw [Pi.smul_apply, smul_comm]

lemma cone_zero (k : ι) (I : Finset ι) : S.cone k 0 I = 0 := by
  unfold cone; split_ifs <;> simp

/-- **The cone identity.**  For every cochain `c`, every `k` and every `J`,
`∑_{i ∈ J} sgn i (J∖i) • ρ ((cone k c)(J∖i)) + (cone k (d c)) J = ρ (c J)` in `M (J ∪ {k})`.
In particular `cone k` is a contracting homotopy wherever `M (I ∪ {k}) = M I`. -/
theorem cone_identity (k : ι) (c : S.Cochain) (J : Finset ι) :
    ∑ i ∈ J, sgn i (J.erase i) •
        S.ρ (insert_subset_insert k (erase_subset i J)) (S.cone k c (J.erase i)) +
      S.cone k (S.d c) J = S.ρ (subset_insert k J) (c J) := by
  classical
  by_cases hk : k ∈ J
  · have h0 : S.cone k (S.d c) J = 0 := by simp [cone, hk]
    rw [h0, add_zero, sum_eq_single k]
    · simp only [cone, notMem_erase, if_false, map_zsmul, smul_smul, sgn_mul_self, one_smul]
      exact ρ_congr (S := S) (insert_erase hk) _ _ c
    · intro i _ hik
      have : k ∈ J.erase i := mem_erase.2 ⟨Ne.symm hik, hk⟩
      simp [cone, this]
    · intro h; exact absurd hk h
  · have hc : S.cone k (S.d c) J = sgn k J • S.d c (insert k J) := by simp [cone, hk]
    rw [hc, d_apply, sum_insert hk, smul_add, smul_smul]
    rw [ρ_congr (S := S) (erase_insert hk) (erase_subset k (insert k J)) (subset_insert k J) c]
    rw [erase_insert hk, sgn_mul_self, one_smul]
    rw [← add_assoc, add_right_comm, add_eq_right, smul_sum, ← sum_add_distrib]
    refine sum_eq_zero fun i hi => ?_
    have hki : k ∉ J.erase i := fun h => hk (mem_of_mem_erase h)
    have hik : i ≠ k := fun h => hk (h ▸ hi)
    have he : (insert k J).erase i = insert k (J.erase i) := by
      rw [erase_insert_of_ne (Ne.symm hik)]
    simp only [cone, hki, if_false, map_zsmul, smul_smul]
    rw [ρ_congr (S := S) he (erase_subset i (insert k J))
      (insert_subset_insert k (erase_subset i J)) c, ← add_smul]
    convert zero_smul ℤ _ using 2
    have hiI : i ∉ J.erase i := notMem_erase i J
    have hJ : J = insert i (J.erase i) := (insert_erase hi).symm
    have hs := sgn_swap' (I := J.erase i) hik hiI hki
    have hsk : sgn k J = sgn k (insert i (J.erase i)) := by rw [← hJ]
    rw [hsk, he, hs]
    ring

end System

end ArithCoh.CechSys
