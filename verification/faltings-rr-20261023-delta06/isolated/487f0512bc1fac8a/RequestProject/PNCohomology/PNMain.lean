module

public import RequestProject.PNCohomology.PNH0
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset

/-!
# Iteration 3 (XI): the cohomology of `O(n)` on `ℙᴺ_R` — principal endpoints

For every commutative ring `R`, every `N > 0`, every `n : ℤ` and every `q : ℕ`, the actual
derived-functor cohomology `H^q(ℙᴺ_R, O(n)) = HR (pnBase R N) (PNTwist R N n) q` (Mathlib's
`Sheaf.H'` of the actual sheaf `PNTwist R N n` on `Proj R[X₀,…,X_N]`, with the canonical `R`-module
structure of the actual structure morphism `ℙᴺ_R ⟶ Spec R`) is:

* (P1) `pn_sheafH0_equiv_homogeneous`: `H⁰ ≃ₗ[R] S_n` (homogeneous polynomials of degree `n`) for
  `n ≥ 0`, and `pn_sheafH0_equiv_finsupp`: `H⁰ ≃ₗ[R] (H0Idx N n.toNat →₀ R)` (monomial basis);
* (P2) `pn_sheafH0_subsingleton_neg`: `H⁰ = 0` for `n < 0`;
* (P3) `pn_sheafHq_subsingleton_middle`: `H^q = 0` for `0 < q < N`;
* (P4) `pn_sheafHN_equiv`: `H^N ≃ₗ[R] (TopIdx N n →₀ R)`, `TopIdx N n = {b | ∑ bᵢ = -n-N-1}`, the
  basis vector `b` being the class of a top Čech cocycle whose Laurent expansion is
  `X^a`, `aᵢ = -(bᵢ+1)` (`pn_sheafHN_equiv_cech`, `exists_top_cocycle`, `pnTopBasis_apply`);
* (P5) `pn_sheafHN_subsingleton`: `H^N = 0` for `n > -(N+1)`;
* (P6) `pn_sheafHq_subsingleton_gt_dim`: `H^q = 0` for `q > N`;
* (P7) `pn_sheafHq_finite`, `pn_sheafHq_free`: every `H^q(ℙᴺ_R, O(n))` is a finite free
  `R`-module; ranks `pn_finrank_H0 = C(n+N, N)` and `pn_finrank_HN = C(-n-1, N)`.
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.PNCoh

open AlgebraicGeometry CategoryTheory Opposite Finset MvPolynomial ArithCoh.Projective ArithCoh.PN
  ArithCoh.Laurent ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.SheafCoh ArithCoh.Curves
  ArithCoh.CechRes

variable {R : Type} [CommRing R]

/-! ### Index sets -/

/-- `H0Idx N k = {b : Fin (N+1) → ℕ | ∑ bᵢ = k}`: exponents of the degree-`k` monomials. -/
def H0Idx (N k : ℕ) : Type := {b : Fin (N + 1) → ℕ // ∑ i, b i = k}

instance (N k : ℕ) : Fintype (H0Idx N k) :=
  Fintype.ofEquiv _ (Sym.equivNatSumOfFintype (Fin (N + 1)) k)

theorem card_H0Idx (N k : ℕ) : Fintype.card (H0Idx N k) = (k + N).choose N := by
  have e := Fintype.card_congr (α := Sym (Fin (N + 1)) k) (β := H0Idx N k)
    (Sym.equivNatSumOfFintype (Fin (N + 1)) k)
  rw [← e, Sym.card_sym_eq_choose,
    Fintype.card_fin, show N + 1 + k - 1 = k + N by omega, Nat.choose_symm_add]

/-- `posExp N k ≃ H0Idx N k`. -/
def posExpIdx (N k : ℕ) : posExp N (k : ℤ) ≃ H0Idx N k where
  toFun a := ⟨fun i => (a.1 i).toNat, by
    have h1 : ∀ i, (((a.1 i).toNat : ℕ) : ℤ) = a.1 i := fun i => Int.toNat_of_nonneg (a.2.2 i)
    have : ((∑ i, (a.1 i).toNat : ℕ) : ℤ) = k := by
      rw [Nat.cast_sum]; simp only [h1]; exact a.2.1
    exact_mod_cast this⟩
  invFun b := ⟨fun i => (b.1 i : ℤ), by
    refine ⟨?_, fun i => by positivity⟩
    show ∑ i, ((b.1 i : ℕ) : ℤ) = (k : ℤ)
    exact_mod_cast b.2⟩
  left_inv a := Subtype.ext (funext fun i => Int.toNat_of_nonneg (a.2.2 i))
  right_inv b := Subtype.ext (funext fun i => by simp)

instance (N : ℕ) (n : ℤ) : Fintype (TopIdx N n) := Fintype.ofFinite _

/-- For `n ≤ -(N+1)`, `TopIdx N n ≃ H0Idx N (-n-N-1)`. -/
def topIdxH0Idx (N : ℕ) (n : ℤ) (hn : n ≤ -((N : ℤ) + 1)) :
    TopIdx N n ≃ H0Idx N (-n - (N + 1)).toNat where
  toFun b := ⟨b.1, by
    have h := b.2
    have : ((∑ i, b.1 i : ℕ) : ℤ) = ((-n - (N + 1)).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega), Nat.cast_sum]; exact h
    exact_mod_cast this⟩
  invFun b := ⟨b.1, by
    have h := b.2
    have : ((∑ i, b.1 i : ℕ) : ℤ) = ((-n - (N + 1)).toNat : ℤ) := by rw [h]
    rw [Int.toNat_of_nonneg (by omega), Nat.cast_sum] at this
    exact this⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_TopIdx (N : ℕ) (n : ℤ) (hn : n ≤ -((N : ℤ) + 1)) :
    Fintype.card (TopIdx N n) = (-n - 1).toNat.choose N := by
  rw [Fintype.card_congr (topIdxH0Idx N n hn), card_H0Idx]
  congr 1
  omega

/-! ### Small helpers -/

lemma module_finite_of_subsingleton (M : Type*) [AddCommGroup M] [Module R M] [Subsingleton M] :
    Module.Finite R M :=
  Module.Finite.of_surjective (0 : (Fin 0 → R) →ₗ[R] M) fun _ =>
    ⟨0, Subsingleton.elim _ _⟩

/-! ### (P1), (P2): `H⁰` -/

/-- `posL R N k ≃ₗ[R] (H0Idx N k →₀ R)`. -/
def posLEquivFinsupp (N k : ℕ) : posL R N (k : ℤ) ≃ₗ[R] (H0Idx N k →₀ R) :=
  (Finsupp.supportedEquivFinsupp (posExp N k)).trans (Finsupp.domLCongr (posExpIdx N k))

lemma posL_toNat {N : ℕ} {n : ℤ} (hn : 0 ≤ n) : posL R N n = posL R N (n.toNat : ℤ) := by
  rw [Int.toNat_of_nonneg hn]

/-- **(P1) `H⁰(ℙᴺ_R, O(n)) ≃ₗ[R] S_n`** (homogeneous polynomials of degree `n`), for `N > 0`,
`n ≥ 0`. -/
def pn_sheafH0_equiv_homogeneous : ∀ {N : ℕ} (_hN : 0 < N) (n : ℤ) (_hn : 0 ≤ n),
    HR (pnBase R N) (PNTwist R N n) 0 ≃ₗ[R] homogeneousSubmodule (Fin (N + 1)) R n.toNat
  | m + 1, _, n, hn => (h0LinearEquiv m n).trans
      ((LinearEquiv.ofEq _ _ (posL_toNat hn)).trans (posLEquivHom R (m + 1) n.toNat))

/-- **(P1, monomial basis) `H⁰(ℙᴺ_R, O(n)) ≃ₗ[R] (H0Idx N n →₀ R)`**, for `N > 0`, `n ≥ 0`. -/
def pn_sheafH0_equiv_finsupp : ∀ {N : ℕ} (_hN : 0 < N) (n : ℤ) (_hn : 0 ≤ n),
    HR (pnBase R N) (PNTwist R N n) 0 ≃ₗ[R] (H0Idx N n.toNat →₀ R)
  | m + 1, _, n, hn => (h0LinearEquiv m n).trans
      ((LinearEquiv.ofEq _ _ (posL_toNat hn)).trans (posLEquivFinsupp (m + 1) n.toNat))

/-- **(P2) `H⁰(ℙᴺ_R, O(n)) = 0` for `n < 0`** (`N > 0`). -/
theorem pn_sheafH0_subsingleton_neg : ∀ {N : ℕ} (_hN : 0 < N) (n : ℤ) (_hn : n < 0),
    Subsingleton (HR (pnBase R N) (PNTwist R N n) 0)
  | m + 1, _, n, hn => by
    haveI := posL_subsingleton (R := R) (N := m + 1) hn
    exact (h0LinearEquiv (R := R) m n).toEquiv.subsingleton

/-! ### (P3), (P6): vanishing -/

/-- **(P3) `H^q(ℙᴺ_R, O(n)) = 0` for `0 < q < N`.** -/
theorem pn_sheafHq_subsingleton_middle {N : ℕ} (n : ℤ) {q : ℕ} (hq0 : 0 < q) (hqN : q < N) :
    Subsingleton (HR (pnBase R N) (PNTwist R N n) q) :=
  pn_Hq_subsingleton_middle n hq0 hqN

/-- **(P6) `H^q(ℙᴺ_R, O(n)) = 0` for `q > N`.** -/
theorem pn_sheafHq_subsingleton_gt_dim {N : ℕ} (n : ℤ) {q : ℕ} (hq : N < q) :
    Subsingleton (HR (pnBase R N) (PNTwist R N n) q) :=
  pn_Hq_subsingleton_gt_dim n hq

/-! ### (P4), (P5): the top degree -/

/-- **(P4) `H^N(ℙᴺ_R, O(n)) ≃ₗ[R] (TopIdx N n →₀ R)`** for `N > 0`. -/
def pn_sheafHN_equiv : ∀ {N : ℕ} (_hN : 0 < N) (n : ℤ),
    HR (pnBase R N) (PNTwist R N n) N ≃ₗ[R] (TopIdx N n →₀ R)
  | m + 1, _, n => (topLinearEquiv m n).trans (topLEquiv R (m + 1) n)

lemma pn_sheafHN_equiv_succ (m : ℕ) (n : ℤ) (x : HR (pnBase R (m + 1)) (PNTwist R (m + 1) n) (m + 1)) :
    pn_sheafHN_equiv (Nat.succ_pos m) n x = topLEquiv R (m + 1) n (topLinearEquiv m n x) := rfl

/-- **(P5) `H^N(ℙᴺ_R, O(n)) = 0` for `n > -(N+1)`.** -/
theorem pn_sheafHN_subsingleton {N : ℕ} (hN : 0 < N) (n : ℤ) (hn : -((N : ℤ) + 1) < n) :
    Subsingleton (HR (pnBase R N) (PNTwist R N n) N) := by
  haveI := topIdx_isEmpty hn
  exact (pn_sheafHN_equiv (R := R) hN n).toEquiv.subsingleton

/-- **The top identification on Čech cocycles**: the class of a top Čech cocycle `c` of the
standard cover goes to the coefficients of the all-negative part of the Laurent expansion of
`c_{0…N}`. -/
theorem pn_sheafHN_equiv_cech (m : ℕ) (n : ℤ) (c : (pnS R (m + 1) n).Cochain)
    (hc : (pnS R (m + 1) n).Conc (m + 2) c) (hdc : (pnS R (m + 1) n).d c = 0) :
    pn_sheafHN_equiv (Nat.succ_pos m) n
        (pnCechClass n m c hc hdc : HR (pnBase R (m + 1)) (PNTwist R (m + 1) n) (m + 1)) =
      topLEquiv R (m + 1) n ⟨Laurent.negPart (ΛC n c univ), negPart_mem_topL (ΛC_adm n c univ)⟩ := by
  rw [pn_sheafHN_equiv_succ]
  congr 1
  exact Subtype.ext (topLinearEquiv_cech m n c hc hdc)

lemma single_mem_topL {N : ℕ} {n : ℤ} (a : Fin (N + 1) → ℤ) (ha : a ∈ topExp N n) :
    Finsupp.single a (1 : R) ∈ topL R N n := by
  rw [Finsupp.mem_supported]
  intro x hx
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hx
  by_cases h : a = x
  · exact h ▸ ha
  · simp [h] at hx

lemma topLEquiv_single {N : ℕ} {n : ℤ} (a : Fin (N + 1) → ℤ) (ha : a ∈ topExp N n) :
    topLEquiv R N n ⟨Finsupp.single a 1, single_mem_topL a ha⟩ =
      Finsupp.single ((topIdxEquiv N n).symm ⟨a, ha⟩) 1 := by
  have e : (⟨Finsupp.single a 1, single_mem_topL a ha⟩ : topL R N n) =
      (Finsupp.supportedEquivFinsupp (topExp N n)).symm (Finsupp.single ⟨a, ha⟩ 1) :=
    Subtype.ext (by rw [Finsupp.supportedEquivFinsupp_symm_single])
  rw [e, topLEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    Finsupp.domLCongr_single]

/-- **Explicit top generators.** For every top exponent `a` (`aᵢ ≤ -1`, `∑ aᵢ = n`) there is a top
Čech cocycle of the standard cover whose top component has Laurent expansion exactly the monomial
`X^a`, and its cohomology class is the basis vector `b = (-aᵢ-1)ᵢ` of `pn_sheafHN_equiv`. -/
theorem exists_top_cocycle (m : ℕ) (n : ℤ) (a : Fin (m + 2) → ℤ) (ha : a ∈ topExp (m + 1) n) :
    ∃ (c : (pnS R (m + 1) n).Cochain) (hc : (pnS R (m + 1) n).Conc (m + 2) c)
      (hdc : (pnS R (m + 1) n).d c = 0),
      ΛC n c univ = Finsupp.single a 1 ∧
      pn_sheafHN_equiv (Nat.succ_pos m) n
        (pnCechClass n m c hc hdc : HR (pnBase R (m + 1)) (PNTwist R (m + 1) n) (m + 1)) =
        Finsupp.single ((topIdxEquiv (m + 1) n).symm ⟨a, ha⟩) 1 := by
  let p' : (constSys (Fin (m + 2)) R).Cochain := fun I =>
    if I = univ then Finsupp.single a (1 : R) else 0
  have hadm : AdmC n p' := by
    intro I x hx
    simp only [p'] at hx
    split_ifs at hx with hI
    · have hxa : x = a := by
        by_contra h; simp [Ne.symm h] at hx
      subst hxa
      exact ⟨ha.1, hI ▸ subset_univ _⟩
    · simp at hx
  have hne : (∅ : Finset (Fin (m + 2))) ≠ univ := univ_nonempty.ne_empty.symm
  obtain ⟨c, hc0, hc⟩ := ΛC_surjective n p' hadm (by simp [p', hne])
  have hconc : (pnS R (m + 1) n).Conc (m + 2) c := conc_of_ΛC n hc0 (by
    rw [hc]; intro I hI
    simp only [p']
    rw [if_neg]
    rintro rfl; simp at hI)
  have hcu : ΛC n c univ = Finsupp.single a 1 := by rw [hc]; simp [p']
  refine ⟨c, hconc, d_top m n c hconc, hcu, ?_⟩
  rw [pn_sheafHN_equiv_cech, ← topLEquiv_single a ha]
  congr 1
  apply Subtype.ext
  change Laurent.negPart (ΛC n c univ) = _
  rw [hcu]
  exact negPart_of_mem (single_mem_topL a ha)

/-- The explicit basis of `H^N(ℙᴺ_R, O(n))` indexed by `TopIdx N n`. -/
def pnTopBasis {N : ℕ} (hN : 0 < N) (n : ℤ) :
    Module.Basis (TopIdx N n) R (HR (pnBase R N) (PNTwist R N n) N) :=
  (Finsupp.basisSingleOne).map (pn_sheafHN_equiv hN n).symm

/-- **The basis vector `b` is the class of a top Čech cocycle with Laurent expansion `X^a`,
`aᵢ = -(bᵢ+1)`.** -/
theorem pnTopBasis_apply (m : ℕ) (n : ℤ) (b : TopIdx (m + 1) n) :
    ∃ (c : (pnS R (m + 1) n).Cochain) (hc : (pnS R (m + 1) n).Conc (m + 2) c)
      (hdc : (pnS R (m + 1) n).d c = 0),
      ΛC n c univ = Finsupp.single (fun i => -((b.1 i : ℤ) + 1)) 1 ∧
      pnTopBasis (Nat.succ_pos m) n b =
        (pnCechClass n m c hc hdc : HR (pnBase R (m + 1)) (PNTwist R (m + 1) n) (m + 1)) := by
  obtain ⟨c, hc, hdc, h1, h2⟩ := exists_top_cocycle (R := R) m n _ (topIdxEquiv (m + 1) n b).2
  refine ⟨c, hc, hdc, h1, ?_⟩
  rw [pnTopBasis, Module.Basis.map_apply, Finsupp.coe_basisSingleOne, LinearEquiv.symm_apply_eq,
    h2]
  simp

/-! ### (P7): finiteness, freeness, ranks -/

/-- **(P7) Every `H^q(ℙᴺ_R, O(n))` is a finite `R`-module** (`N > 0`, no Noetherian hypothesis). -/
theorem pn_sheafHq_finite {N : ℕ} (hN : 0 < N) (n : ℤ) (q : ℕ) :
    Module.Finite R (HR (pnBase R N) (PNTwist R N n) q) := by
  rcases Nat.lt_trichotomy q N with hq | rfl | hq
  · rcases Nat.eq_zero_or_pos q with rfl | hq0
    · by_cases hn : 0 ≤ n
      · exact Module.Finite.equiv (pn_sheafH0_equiv_finsupp (R := R) hN n hn).symm
      · haveI := pn_sheafH0_subsingleton_neg (R := R) hN n (by omega)
        exact module_finite_of_subsingleton _
    · haveI := pn_sheafHq_subsingleton_middle (R := R) n hq0 hq
      exact module_finite_of_subsingleton _
  · exact Module.Finite.equiv (pn_sheafHN_equiv (R := R) hN n).symm
  · haveI := pn_sheafHq_subsingleton_gt_dim (R := R) n hq
    exact module_finite_of_subsingleton _

/-- **(P7) Every `H^q(ℙᴺ_R, O(n))` is a free `R`-module** (`N > 0`). -/
theorem pn_sheafHq_free {N : ℕ} (hN : 0 < N) (n : ℤ) (q : ℕ) :
    Module.Free R (HR (pnBase R N) (PNTwist R N n) q) := by
  rcases Nat.lt_trichotomy q N with hq | rfl | hq
  · rcases Nat.eq_zero_or_pos q with rfl | hq0
    · by_cases hn : 0 ≤ n
      · exact Module.Free.of_equiv (pn_sheafH0_equiv_finsupp (R := R) hN n hn).symm
      · haveI := pn_sheafH0_subsingleton_neg (R := R) hN n (by omega)
        exact Module.Free.of_subsingleton _ _
    · haveI := pn_sheafHq_subsingleton_middle (R := R) n hq0 hq
      exact Module.Free.of_subsingleton _ _
  · exact Module.Free.of_equiv (pn_sheafHN_equiv (R := R) hN n).symm
  · haveI := pn_sheafHq_subsingleton_gt_dim (R := R) n hq
    exact Module.Free.of_subsingleton _ _

/-- **Rank of `H⁰`**: `rank H⁰(ℙᴺ_R, O(n)) = C(n+N, N)` for `n ≥ 0` (`R ≠ 0`). -/
theorem pn_finrank_H0 [Nontrivial R] {N : ℕ} (hN : 0 < N) (n : ℤ) (hn : 0 ≤ n) :
    Module.finrank R (HR (pnBase R N) (PNTwist R N n) 0) = (n.toNat + N).choose N := by
  rw [(pn_sheafH0_equiv_finsupp (R := R) hN n hn).finrank_eq, Module.finrank_finsupp_self, card_H0Idx]

/-- **Rank of `H^N`**: `rank H^N(ℙᴺ_R, O(n)) = C(-n-1, N)` for `n ≤ -N-1` (`R ≠ 0`). -/
theorem pn_finrank_HN [Nontrivial R] {N : ℕ} (hN : 0 < N) (n : ℤ) (hn : n ≤ -((N : ℤ) + 1)) :
    Module.finrank R (HR (pnBase R N) (PNTwist R N n) N) = (-n - 1).toNat.choose N := by
  rw [(pn_sheafHN_equiv (R := R) hN n).finrank_eq, Module.finrank_finsupp_self, card_TopIdx N n hn]

end ArithCoh.PNCoh
