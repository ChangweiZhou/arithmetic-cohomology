module

public import RequestProject.PNCohomology.CechSystemConeCore
public import RequestProject.PNCohomology.CechSystemPairCore
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.SplitIfs
public import Lean.Elab.Tactic.Omega
public import RequestProject.PNCohomology.CechSystem

/-!
# Iteration 3 (IX–X): the Laurent Čech complex and its explicit contracting homotopy

Let `ι` be a finite linearly ordered index set (later `Fin (N+1)`) and `R` a commutative ring.
Finite Laurent sums are `L = (ι → ℤ) →₀ R` (a Laurent polynomial `∑ r_a X^a`, `a` an exponent
vector; only finitely many coefficients are nonzero — no formal series).  The **Laurent Čech
complex of degree `n`** is the subcomplex of the constant Čech system `I ↦ L` consisting of the
*admissible* cochains (`AdmC n`): the component indexed by `I` only involves monomials `X^a` with

  `∑ a_i = n`   and   `Neg(a) = {i | a_i < 0} ⊆ I`                          **(M1)**

(the homogeneous localization `(S_{X_I})_n`).  Since the differential is coefficientwise, the
complex splits as a direct sum over `a` of the finite complexes with basis
`{I | Neg(a) ⊆ I}` **(M2)**.

**The explicit contracting homotopy (M3).**  `homotopy c` inserts, coefficientwise, the least
index `j ∉ Neg(a)` (this exists unless `Neg(a)` is everything) with the alternating sign
`sgn j I` (`System.cone`).  `d_homotopy_add`: `d h + h d = id` on every coefficient `a` with
`Neg(a) ≠ univ`.  Consequences:

* `exact_of_lt`: the admissible complex is exact in Čech degrees `q` with `q + 1 < |ι|`
  (cardinality `q + 1`); this includes all degrees `0 < q < N`;
* `top_eq_coboundary_iff`: in the top degree a cochain is a coboundary iff its coefficients on
  the monomials with `Neg(a) = univ` (all `a_i ≤ -1`) vanish **(M4)**;
* `cocycle_zero`: a degree-`0` cocycle (for `|ι| ≥ 2`) is a single Laurent sum supported on
  monomials with `Neg(a) = ∅` (ordinary homogeneous monomials).

Nothing here is inferred from ranks or Euler characteristics: every statement is an explicit
cochain identity.
-/

@[expose] public section

noncomputable section

namespace ArithCoh.Laurent

open Finset ArithCoh.CechSys

universe u v

variable {ι : Type u} [LinearOrder ι] [Fintype ι] {R : Type v} [CommRing R]

variable (ι R) in
/-- Finite Laurent sums `∑ r_a X^a` (`a : ι → ℤ`). -/
abbrev L := (ι → ℤ) →₀ R

variable (ι R) in
/-- The constant Čech system `I ↦ L` (all restriction maps the identity). -/
abbrev constSys : System.{u, max u v, v} ι R where
  M _ := L ι R
  ρ _ := LinearMap.id
  ρ_id _ _ := rfl
  ρ_comp _ _ _ := rfl

omit [LinearOrder ι] [Fintype ι] in
@[simp] lemma constSys_ρ {I J : Finset ι} (h : I ⊆ J) (x : L ι R) : (constSys ι R).ρ h x = x := rfl

/-- `Neg(a) = {i | a_i < 0}`. -/
def neg (a : ι → ℤ) : Finset ι := univ.filter fun i => a i < 0

/-- `Pos(a) = {i | 0 ≤ a_i}`, the complement of `Neg(a)`. -/
def pos (a : ι → ℤ) : Finset ι := univ.filter fun i => 0 ≤ a i

omit [LinearOrder ι] in
lemma neg_eq_univ_iff (a : ι → ℤ) : neg a = univ ↔ ¬ (pos a).Nonempty := by
  simp only [neg, pos, filter_eq_self, mem_univ, true_implies, filter_nonempty_iff, true_and,
    not_exists, not_le]

omit [LinearOrder ι] in
lemma mem_neg {a : ι → ℤ} {i : ι} : i ∈ neg a ↔ a i < 0 := by simp [neg]

/-- **(M1) Admissibility** of a Laurent sum in the component indexed by `I`. -/
def Adm (n : ℤ) (I : Finset ι) (p : L ι R) : Prop :=
  ∀ a ∈ p.support, ∑ i, a i = n ∧ neg a ⊆ I

/-- Admissible cochains: the Laurent Čech complex of degree `n`. -/
def AdmC (n : ℤ) (c : (constSys ι R).Cochain) : Prop := ∀ I, Adm n I (c I)

omit [Fintype ι] in
/-- Coefficients of the differential. -/
lemma d_coeff (c : (constSys ι R).Cochain) (J : Finset ι) (a : ι → ℤ) :
    (constSys ι R).d c J a = ∑ i ∈ J, sgn i (J.erase i) • c (J.erase i) a := by
  rw [System.d_apply, Finsupp.finset_sum_apply]
  rfl

/-! ### The explicit contracting homotopy -/

/-- The support of all components of a cochain. -/
def allSupp (c : (constSys ι R).Cochain) : Finset (ι → ℤ) := univ.biUnion fun J => (c J).support

/-- The coefficient function of the homotopy: insert the least `j ∉ Neg(a)`. -/
def hCoeff (c : (constSys ι R).Cochain) (I : Finset ι) (a : ι → ℤ) : R :=
  if h : (pos a).Nonempty then (constSys ι R).cone ((pos a).min' h) c I a else 0

lemma hCoeff_eq_zero_of_not_mem (c : (constSys ι R).Cochain) (I : Finset ι) (a : ι → ℤ)
    (ha : a ∉ allSupp c) : hCoeff c I a = 0 := by
  unfold hCoeff System.cone
  split_ifs with h1 h2
  · rfl
  · have : c (insert ((pos a).min' h1) I) a = 0 := by
      by_contra hne
      exact ha (mem_biUnion.2 ⟨_, mem_univ _, Finsupp.mem_support_iff.2 hne⟩)
    change sgn _ I • c (insert ((pos a).min' h1) I) a = 0
    rw [this, smul_zero]
  · rfl

/-- **The contracting homotopy** (coefficientwise insertion of the least `j ∉ Neg(a)`). -/
def homotopy (c : (constSys ι R).Cochain) : (constSys ι R).Cochain := fun I =>
  Finsupp.onFinset (allSupp c) (hCoeff c I) fun a ha => by
    by_contra h; exact ha (hCoeff_eq_zero_of_not_mem c I a h)

lemma homotopy_apply (c : (constSys ι R).Cochain) (I : Finset ι) (a : ι → ℤ) :
    homotopy c I a = hCoeff c I a := rfl

/-- **(M3) `d h + h d = id`** on every coefficient `a` with `Neg(a) ≠ univ`. -/
theorem d_homotopy_add (c : (constSys ι R).Cochain) (J : Finset ι) (a : ι → ℤ)
    (ha : (pos a).Nonempty) :
    (constSys ι R).d (homotopy c) J a + homotopy ((constSys ι R).d c) J a = c J a := by
  have key := congrArg (fun p : L ι R => p a)
    ((constSys ι R).cone_identity ((pos a).min' ha) c J)
  simp only [Finsupp.add_apply, Finsupp.finset_sum_apply] at key
  rw [d_coeff, homotopy_apply, hCoeff, dif_pos ha]
  convert key using 2
  refine sum_congr rfl fun i _ => ?_
  rw [homotopy_apply, hCoeff, dif_pos ha]
  rfl

lemma homotopy_coeff_of_neg (c : (constSys ι R).Cochain) (I : Finset ι) (a : ι → ℤ)
    (ha : ¬ (pos a).Nonempty) : homotopy c I a = 0 := by
  rw [homotopy_apply, hCoeff, dif_neg ha]

/-- `d (h c) = c` for a cocycle whose coefficients on the monomials with `Neg(a) = univ` vanish. -/
theorem d_homotopy (c : (constSys ι R).Cochain) (hdc : (constSys ι R).d c = 0)
    (hneg : ∀ I a, ¬ (pos a).Nonempty → c I a = 0) : (constSys ι R).d (homotopy c) = c := by
  funext J
  ext a
  by_cases ha : (pos a).Nonempty
  · have := d_homotopy_add c J a ha
    rw [hdc] at this
    have h0 : homotopy (0 : (constSys ι R).Cochain) J a = 0 := by
      rw [homotopy_apply, hCoeff]
      split_ifs
      simp [System.cone_zero]
    rw [h0, add_zero] at this
    exact this
  · rw [hneg J a ha, d_coeff]
    exact sum_eq_zero fun i _ => by rw [homotopy_coeff_of_neg c _ a ha, smul_zero]

/-- The homotopy lowers the cardinality by one. -/
theorem homotopy_conc {q : ℕ} {c : (constSys ι R).Cochain} (hc : (constSys ι R).Conc (q + 1) c) :
    (constSys ι R).Conc q (homotopy c) := by
  intro I hI
  ext a
  rw [homotopy_apply, hCoeff]
  split_ifs with ha
  · unfold System.cone
    split_ifs with hk
    · rfl
    · change sgn _ I • c (insert ((pos a).min' ha) I) a = 0
      rw [hc _ (by rw [card_insert_of_notMem hk]; omega)]
      simp
  · rfl

/-- The homotopy preserves admissibility. -/
theorem homotopy_adm {n : ℤ} {c : (constSys ι R).Cochain} (hc : AdmC n c) :
    AdmC n (homotopy c) := by
  intro I a ha
  rw [Finsupp.mem_support_iff, homotopy_apply, hCoeff] at ha
  split_ifs at ha with hp
  · unfold System.cone at ha
    split_ifs at ha with hk
    · exact absurd rfl ha
    · change sgn _ I • c (insert ((pos a).min' hp) I) a ≠ 0 at ha
      have ha' : a ∈ (c (insert ((pos a).min' hp) I)).support := by
        rw [Finsupp.mem_support_iff]; intro h0; rw [h0, smul_zero] at ha; exact ha rfl
      obtain ⟨hs, hsub⟩ := hc _ a ha'
      refine ⟨hs, fun i hi => ?_⟩
      rcases mem_insert.1 (hsub hi) with rfl | h
      · exfalso
        have h1 := (mem_filter.1 (min'_mem (pos a) hp)).2
        exact absurd (mem_neg.1 hi) (not_lt.2 h1)
      · exact h
  · exact absurd rfl ha

/-! ### Exactness below the top degree -/

/-- **Exactness of the Laurent Čech complex in every degree `q` with `q + 1 < |ι|`.** -/
theorem exact_of_lt {n : ℤ} {q : ℕ} (hq : q + 1 < Fintype.card ι) (c : (constSys ι R).Cochain)
    (hadm : AdmC n c) (hc : (constSys ι R).Conc (q + 1) c) (hdc : (constSys ι R).d c = 0) :
    ∃ b, AdmC n b ∧ (constSys ι R).Conc q b ∧ (constSys ι R).d b = c := by
  refine ⟨homotopy c, homotopy_adm hadm, homotopy_conc hc, d_homotopy c hdc fun I a ha => ?_⟩
  by_contra hne
  have hmem : a ∈ (c I).support := Finsupp.mem_support_iff.2 hne
  have hI : neg a ⊆ I := (hadm I a hmem).2
  have hall : neg a = univ := (neg_eq_univ_iff a).2 ha
  have hcard : I.card = q + 1 := by
    by_contra h; exact hne (by rw [hc I h]; rfl)
  rw [hall, univ_subset_iff] at hI
  rw [hI, card_univ] at hcard
  omega

/-! ### The top degree -/

/-- The part of a Laurent sum supported on the monomials with all exponents negative. -/
def negPart (p : L ι R) : L ι R := p.filter fun a => neg a = univ

lemma negPart_apply (p : L ι R) (a : ι → ℤ) :
    negPart p a = if neg a = univ then p a else 0 := Finsupp.filter_apply _ _ _

/-- **(M4) Top degree.**  A top-degree admissible cochain is a coboundary of an admissible cochain
iff the coefficients of its top component on the monomials with `Neg(a) = univ` vanish. -/
theorem top_eq_coboundary_iff {n : ℤ} (c : (constSys ι R).Cochain) (hadm : AdmC n c)
    (hc : (constSys ι R).Conc (Fintype.card ι) c) :
    negPart (c univ) = 0 ↔
      ∃ b, AdmC n b ∧ (constSys ι R).Conc (Fintype.card ι - 1) b ∧ (constSys ι R).d b = c := by
  have hsupp : ∀ I, I ≠ univ → c I = 0 := fun I hI =>
    hc I (fun h => hI (eq_univ_of_card I h))
  constructor
  · intro h0
    have hdc : (constSys ι R).d c = 0 := by
      funext J
      by_cases hJ : J = univ
      · subst hJ
        ext a
        rw [d_coeff]
        refine sum_eq_zero fun i hi => ?_
        rw [hsupp _ (fun h => by
          have := congrArg (fun s => i ∈ s) h; simp at this), Finsupp.zero_apply, smul_zero]
      · exact System.Conc.d hc J (by
          intro h; apply hJ; apply eq_univ_of_card; have := card_le_univ J; omega)
    refine ⟨homotopy c, homotopy_adm hadm, ?_, d_homotopy c hdc fun I a ha => ?_⟩
    · by_cases hcard : Fintype.card ι = 0
      · intro I _
        have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
        refine Finsupp.ext fun a => ?_
        exact homotopy_coeff_of_neg c I a (fun ⟨x, _⟩ => isEmptyElim x)
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard
        rw [hm, Nat.succ_sub_one]
        rw [hm] at hc
        exact homotopy_conc hc
    · by_cases hI : I = univ
      · subst hI
        have := congrArg (fun p : L ι R => p a) h0
        simp only [negPart_apply, Finsupp.zero_apply, (neg_eq_univ_iff a).2 ha, if_true] at this
        exact this
      · rw [hsupp I hI]; rfl
  · rintro ⟨b, hb, -, rfl⟩
    ext a
    rw [negPart_apply, Finsupp.zero_apply]
    split_ifs with ha
    · rw [d_coeff]
      refine sum_eq_zero fun i _ => ?_
      by_contra hne
      have hmem : a ∈ (b (univ.erase i)).support := by
        rw [Finsupp.mem_support_iff]; intro h0; rw [h0, smul_zero] at hne; exact hne rfl
      have := (hb _ a hmem).2
      rw [ha] at this
      exact notMem_erase i univ (this (mem_univ i))
    · rfl

/-! ### Degree zero -/

/-- **Degree-`0` cocycles.**  If `|ι| ≥ 2`, an admissible `0`-cochain (cardinality `1`) with
`d c = 0` has the same Laurent sum `p` in every component, and `p` only involves monomials with
`Neg(a) = ∅`. -/
theorem cocycle_zero {n : ℤ} (i₀ i₁ : ι) (hi : i₀ ≠ i₁) (c : (constSys ι R).Cochain)
    (hadm : AdmC n c) (hdc : (constSys ι R).d c = 0) :
    (∀ i, c {i} = c {i₀}) ∧ ∀ a ∈ (c {i₀}).support, ∑ k, a k = n ∧ neg a = ∅ := by
  have hpair : ∀ i j : ι, c {i} = c {j} := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · have := (constSys ι R).d_pair c h
      rw [hdc] at this
      exact (sub_eq_zero.1 this.symm).symm
    · rfl
    · have := (constSys ι R).d_pair c h
      rw [hdc] at this
      exact sub_eq_zero.1 this.symm
  refine ⟨fun i => hpair i i₀, fun a ha => ⟨(hadm _ a ha).1, ?_⟩⟩
  have h0 := (hadm {i₀} a ha).2
  have h1 := (hadm {i₁} a (by rw [hpair i₁ i₀]; exact ha)).2
  rw [eq_empty_iff_forall_notMem]
  intro k hk
  have e0 := mem_singleton.1 (h0 hk)
  have e1 := mem_singleton.1 (h1 hk)
  exact hi (e0.symm.trans e1)

end ArithCoh.Laurent
