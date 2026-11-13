module

public import RequestProject.PNCohomology.PNStructure
public import RequestProject.PNCohomology.CechDerivedNaturalityCore
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Lean.Elab.Tactic.Omega
public import Lean.Elab.Tactic.NormCast

/-!
# Iteration 3 (XI): the top cohomology `H^N(ℙᴺ_R, O(n))`, middle and high vanishing

All statements concern Mathlib's derived-functor cohomology of the actual sheaf `PNTwist R N n`,
with the `R`-module structure of the actual structure morphism (`HR (pnBase R N) …`).

* `topL R N n`: Laurent sums supported on the monomials `X^a` with `aᵢ ≤ -1` for all `i` and
  `∑ aᵢ = n` (the "top Laurent monomials");
* `topLinearEquiv m n`: `H^{m+1}(ℙ^{m+1}_R, O(n)) ≃ₗ[R] topL` — the class of a top Čech cocycle
  `c` goes to the all-negative part of the Laurent expansion of `c_{0…N}` (`topLinearEquiv_cech`);
* `TopIdx N n = {b : Fin (N+1) → ℕ | ∑ bᵢ = -n-N-1}` (finite) and `topLEquiv : topL ≃ₗ (TopIdx →₀ R)`
  via `aᵢ = -(bᵢ+1)`;
* `pn_sheafHq_subsingleton_middle_core`, `pn_sheafHq_subsingleton_gt_dim_core`: vanishing for
  `0 < q < N` and `q > N`.
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.PNCoh

open AlgebraicGeometry CategoryTheory Opposite Finset MvPolynomial ArithCoh.Projective ArithCoh.PN
  ArithCoh.Laurent ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.SheafCoh ArithCoh.Curves
  ArithCoh.CechRes

variable {R : Type} [CommRing R]

/-! ### An abstract identification lemma -/

/-- If two surjective additive maps out of `Z` have the same kernel, their targets are identified. -/
def equivOfKer {Z A B : Type*} [AddCommGroup Z] [AddCommGroup A] [AddCommGroup B] (Ψ : Z →+ A)
    (Θ : Z →+ B) (hΨ : Function.Surjective Ψ) (hΘ : Function.Surjective Θ)
    (h : ∀ z, Ψ z = 0 ↔ Θ z = 0) : A ≃+ B :=
  ((QuotientAddGroup.quotientKerEquivOfSurjective Ψ hΨ).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq (by ext z; simp [AddMonoidHom.mem_ker, h]))).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective Θ hΘ)

lemma equivOfKer_apply {Z A B : Type*} [AddCommGroup Z] [AddCommGroup A] [AddCommGroup B]
    (Ψ : Z →+ A) (Θ : Z →+ B) (hΨ : Function.Surjective Ψ) (hΘ : Function.Surjective Θ)
    (h : ∀ z, Ψ z = 0 ↔ Θ z = 0) (z : Z) : equivOfKer Ψ Θ hΨ hΘ h (Ψ z) = Θ z := by
  have : (QuotientAddGroup.quotientKerEquivOfSurjective Ψ hΨ).symm (Ψ z) =
      (QuotientAddGroup.mk z : Z ⧸ Ψ.ker) :=
    (AddEquiv.symm_apply_eq _).2 rfl
  simp only [equivOfKer, AddEquiv.trans_apply, this]
  rfl

/-! ### Top Laurent monomials -/

/-- Exponents of the top Laurent monomials: `aᵢ ≤ -1` and `∑ aᵢ = n`. -/
def topExp (N : ℕ) (n : ℤ) : Set (Fin (N + 1) → ℤ) := {a | ∑ i, a i = n ∧ ∀ i, a i < 0}

variable (R) in
/-- Laurent sums of top monomials. -/
abbrev topL (N : ℕ) (n : ℤ) : Submodule R (L (Fin (N + 1)) R) :=
  Finsupp.supported R R (topExp N n)

lemma negPart_mem_topL {N : ℕ} {n : ℤ} {p : L (Fin (N + 1)) R} (hp : Adm n univ p) :
    Laurent.negPart p ∈ topL R N n := by
  rw [Finsupp.mem_supported]
  intro a ha
  rw [Finset.mem_coe, Laurent.negPart, Finsupp.support_filter, Finset.mem_filter] at ha
  refine ⟨(hp a ha.1).1, fun i => mem_neg.1 ?_⟩
  rw [ha.2]; exact mem_univ i

lemma negPart_add (p q : L (Fin (N + 1)) R) : Laurent.negPart (p + q) = Laurent.negPart p + Laurent.negPart q :=
  Finsupp.filter_add

lemma negPart_smul (r : R) (p : L (Fin (N + 1)) R) : Laurent.negPart (r • p) = r • Laurent.negPart p :=
  Finsupp.filter_smul

lemma negPart_of_mem {N : ℕ} {n : ℤ} {p : L (Fin (N + 1)) R} (hp : p ∈ topL R N n) :
    Laurent.negPart p = p := by
  rw [Laurent.negPart, Finsupp.filter_eq_self_iff]
  intro a ha
  have := (Finsupp.mem_supported _ _).1 hp (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 ha))
  rw [eq_univ_iff_forall]
  exact fun i => mem_neg.2 (this.2 i)

/-! ### The top degree, for `N = m + 1` -/

section Core

variable (m : ℕ) (n : ℤ)

/-- Top Čech cochains (cardinality `N + 1 = m + 2`). -/
def Ztop : AddSubgroup (pnS R (m + 1) n).Cochain where
  carrier := {c | (pnS R (m + 1) n).Conc (m + 2) c}
  add_mem' ha hb := System.Conc.add ha hb
  zero_mem' _ _ := rfl
  neg_mem' {c} hc I hI := by
    change -c I = 0
    rw [hc I hI, neg_zero]

lemma d_top (c : (pnS R (m + 1) n).Cochain) (hc : (pnS R (m + 1) n).Conc (m + 2) c) :
    (pnS R (m + 1) n).d c = 0 := by
  funext J
  refine System.Conc.d hc J ?_
  have := card_le_univ J
  simp only [Fintype.card_fin] at this
  omega

/-- The comparison map on top cocycles. -/
def Ψtop : Ztop (R := R) m n →+ (twistAbN R (m + 1) n).H' (m + 1) ⊤ where
  toFun c := pnCechClass n m c.1 c.2 (d_top m n c.1 c.2)
  map_zero' := by
    have h := (pn_cechClass_eq_zero_iff (R := R) (N := m + 1) n m 0 (fun _ _ => rfl)
      (d_top m n 0 fun _ _ => rfl)).2 ⟨0, fun _ _ => rfl, map_zero _⟩
    exact h
  map_add' c c' := cechClass_add m c.1 c'.1 c.2 c'.2 _ _

/-- The all-negative Laurent part of the top component. -/
def Θtop : Ztop (R := R) m n →+ topL R (m + 1) n where
  toFun c := ⟨Laurent.negPart (ΛC n c.1 univ), negPart_mem_topL (ΛC_adm n c.1 univ)⟩
  map_zero' := Subtype.ext (by
    change Laurent.negPart (ΛC n 0 univ) = 0
    rw [ΛC_zero]; exact Finsupp.filter_zero _)
  map_add' c c' := Subtype.ext (by
    change Laurent.negPart (ΛC n (c.1 + c'.1) univ) = Laurent.negPart (ΛC n c.1 univ) + Laurent.negPart (ΛC n c'.1 univ)
    rw [ΛC_add, Pi.add_apply, negPart_add])

lemma Ψtop_apply (z : Ztop (R := R) m n) :
    Ψtop m n z = pnCechClass n m z.1 z.2 (d_top m n z.1 z.2) := rfl

lemma Θtop_apply (z : Ztop (R := R) m n) :
    (Θtop m n z : L (Fin (m + 2)) R) = Laurent.negPart (ΛC n z.1 univ) := rfl

lemma Ψtop_surjective : Function.Surjective (Ψtop (R := R) m n) := by
  intro x
  obtain ⟨c, hc, _, rfl⟩ := pn_cechClass_surjective n m x
  exact ⟨⟨c, hc⟩, rfl⟩

lemma Θtop_surjective : Function.Surjective (Θtop (R := R) m n) := by
  rintro ⟨p, hp⟩
  let p' : (constSys (Fin (m + 2)) R).Cochain := fun I => if I = univ then p else 0
  have hadm : AdmC n p' := by
    intro I a ha
    simp only [p'] at ha
    split_ifs at ha with hI
    · have := (Finsupp.mem_supported _ _).1 hp (Finset.mem_coe.2 ha)
      exact ⟨this.1, hI ▸ subset_univ _⟩
    · simp at ha
  have hne : (∅ : Finset (Fin (m + 2))) ≠ univ := univ_nonempty.ne_empty.symm
  have hp0 : p' ∅ = 0 := by simp [p', hne]
  obtain ⟨c, hc0, hc⟩ := ΛC_surjective n p' hadm hp0
  have hconc : (pnS R (m + 1) n).Conc (m + 2) c := conc_of_ΛC n hc0 (by
    rw [hc]; intro I hI
    simp only [p']
    rw [if_neg]
    rintro rfl; simp at hI)
  refine ⟨⟨c, hconc⟩, Subtype.ext ?_⟩
  change Laurent.negPart (ΛC n c univ) = p
  rw [hc]
  simp only [p', if_true]
  exact negPart_of_mem hp

lemma Ψtop_eq_zero_iff (z : Ztop (R := R) m n) : Ψtop m n z = 0 ↔ Θtop m n z = 0 := by
  have h1 := pn_cechClass_eq_zero_iff (R := R) (N := m + 1) n m z.1 z.2 (d_top m n z.1 z.2)
  have h2 := pn_top_coboundary_iff (R := R) (N := m + 1) n (Nat.succ_pos m) z.1 z.2
  have h3 : Θtop m n z = 0 ↔ Laurent.negPart (ΛC n z.1 univ) = 0 := by
    rw [← Θtop_apply]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  exact h1.trans (h2.symm.trans h3.symm)

/-- `H^{m+1}(ℙ^{m+1}_R, O(n)) ≃+ topL`. -/
def topAddEquiv : (twistAbN R (m + 1) n).H' (m + 1) ⊤ ≃+ topL R (m + 1) n :=
  equivOfKer (Ψtop m n) (Θtop m n) (Ψtop_surjective m n) (Θtop_surjective m n)
    (Ψtop_eq_zero_iff m n)

/-- **The top identification on Čech cocycles**: the class of a top Čech cocycle `c` goes to the
all-negative part of the Laurent expansion of its top component. -/
theorem topAddEquiv_cech (c : (pnS R (m + 1) n).Cochain) (hc : (pnS R (m + 1) n).Conc (m + 2) c)
    (hdc) : (topAddEquiv m n (pnCechClass n m c hc hdc) : L (Fin (m + 2)) R) =
      Laurent.negPart (ΛC n c univ) := by
  have := equivOfKer_apply (Ψtop m n) (Θtop m n) (Ψtop_surjective m n) (Θtop_surjective m n)
    (Ψtop_eq_zero_iff m n) ⟨c, hc⟩
  exact congrArg Subtype.val this

lemma ΛC_mapCochain_baseAct (r : R) (c : (pnS R (m + 1) n).Cochain) :
    ΛC n (mapCochain (baseAct (pnBase R (m + 1)) (PNTwist R (m + 1) n) r) (pnSys R (m + 1)) c) =
      r • ΛC n c := by
  funext I
  by_cases hI : I.Nonempty
  · rw [ΛC_pos n _ hI, Pi.smul_apply, ΛC_pos n _ hI]
    exact Λ_baseAct n hI r (c I)
  · simp [ΛC, hI]

/-- **`R`-linearity** of the top identification. -/
theorem topAddEquiv_smul (r : R) (x : (twistAbN R (m + 1) n).H' (m + 1) ⊤) :
    topAddEquiv m n (H'map (baseAct (pnBase R (m + 1)) (PNTwist R (m + 1) n) r) (m + 1) ⊤ x) =
      r • topAddEquiv m n x := by
  obtain ⟨c, hc, hdc, rfl⟩ := pn_cechClass_surjective (R := R) n m x
  have e := cechClass_map (O := pnSys R (m + 1)) (hcov := pnSys_cov)
    (baseAct (pnBase R (m + 1)) (PNTwist R (m + 1) n) r) m c hc hdc
  have e' : H'map (baseAct (pnBase R (m + 1)) (PNTwist R (m + 1) n) r) (m + 1) ⊤
      (pnCechClass n m c hc hdc) =
      pnCechClass n m (mapCochain (baseAct (pnBase R (m + 1)) (PNTwist R (m + 1) n) r)
        (pnSys R (m + 1)) c) (Conc.mapCochain hc) (by rw [d_mapCochain, hdc, mapCochain_zero]) :=
    e.symm
  rw [e']
  apply Subtype.ext
  rw [Submodule.coe_smul, topAddEquiv_cech, topAddEquiv_cech, ΛC_mapCochain_baseAct, Pi.smul_apply,
    negPart_smul]

/-- **`H^{m+1}(ℙ^{m+1}_R, O(n)) ≃ₗ[R] topL`** for the canonical `R`-module structure. -/
def topLinearEquiv : HR (pnBase R (m + 1)) (PNTwist R (m + 1) n) (m + 1) ≃ₗ[R] topL R (m + 1) n :=
  { topAddEquiv m n with
    map_smul' := fun r x => topAddEquiv_smul m n r x }

lemma topLinearEquiv_cech (c : (pnS R (m + 1) n).Cochain) (hc : (pnS R (m + 1) n).Conc (m + 2) c)
    (hdc) : (topLinearEquiv m n (pnCechClass n m c hc hdc) : L (Fin (m + 2)) R) =
      Laurent.negPart (ΛC n c univ) :=
  topAddEquiv_cech m n c hc hdc

end Core

/-! ### Index set for the basis -/

/-- `{b : Fin (N+1) → ℕ | ∑ bᵢ = -n-N-1}`: exponents `aᵢ = -(bᵢ+1)` of the top monomials. -/
def TopIdx (N : ℕ) (n : ℤ) : Type := {b : Fin (N + 1) → ℕ // (∑ i, (b i : ℤ)) = -n - (N + 1)}

/-- `TopIdx ≃ topExp`, `b ↦ (-(bᵢ+1))ᵢ`. -/
def topIdxEquiv (N : ℕ) (n : ℤ) : TopIdx N n ≃ topExp N n where
  toFun b := ⟨fun i => -((b.1 i : ℤ) + 1), by
    refine ⟨?_, fun i => show -((b.1 i : ℤ) + 1) < 0 by omega⟩
    have := b.2
    simp only [neg_add, sum_add_distrib, sum_neg_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    linarith⟩
  invFun a := ⟨fun i => (-(a.1 i) - 1).toNat, by
    have h1 : ∀ i, (((-(a.1 i) - 1).toNat : ℕ) : ℤ) = -(a.1 i) - 1 :=
      fun i => Int.toNat_of_nonneg (by have := a.2.2 i; omega)
    simp only [h1, sum_sub_distrib, sum_neg_distrib, a.2.1, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast; ring⟩
  left_inv b := Subtype.ext (funext fun i => by simp)
  right_inv a := Subtype.ext (funext fun i => by
    have := a.2.2 i
    simp only
    rw [Int.toNat_of_nonneg (by omega)]
    ring)

instance (N : ℕ) (n : ℤ) : Finite (TopIdx N n) := by
  let K := (-n - (N + 1)).toNat
  refine Finite.of_injective (fun b : TopIdx N n => fun i => (⟨b.1 i, ?_⟩ : Fin (K + 1))) ?_
  · have h := b.2
    have hle : (b.1 i : ℤ) ≤ ∑ j, (b.1 j : ℤ) :=
      single_le_sum (f := fun j => (b.1 j : ℤ)) (fun _ _ => by positivity) (mem_univ i)
    have : (b.1 i : ℤ) ≤ K := by
      have h0 : (0 : ℤ) ≤ ∑ j, (b.1 j : ℤ) := by positivity
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    omega
  · intro b b' h
    apply Subtype.ext
    funext i
    have := congrFun h i
    simpa using this

variable (R) in
/-- **`topL ≃ₗ (TopIdx →₀ R)`**. -/
def topLEquiv (N : ℕ) (n : ℤ) : topL R N n ≃ₗ[R] (TopIdx N n →₀ R) :=
  (Finsupp.supportedEquivFinsupp (topExp N n)).trans (Finsupp.domLCongr (topIdxEquiv N n).symm)

lemma topIdx_isEmpty {N : ℕ} {n : ℤ} (hn : -((N : ℤ) + 1) < n) : IsEmpty (TopIdx N n) := by
  constructor
  intro b
  have h := b.2
  have : (0 : ℤ) ≤ ∑ i, (b.1 i : ℤ) := by positivity
  omega

/-! ### Vanishing in the middle and above the dimension -/

/-- **Vanishing in the middle degrees** `0 < q < N`. -/
theorem pn_Hq_subsingleton_middle {N : ℕ} (n : ℤ) {q : ℕ} (hq0 : 0 < q) (hqN : q < N) :
    Subsingleton ((twistAbN R N n).H' q ⊤) := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  exact pn_Hsucc_subsingleton_of_exactAt n q (pn_exactAt_middle n hq0 hqN)

/-- **Vanishing above the dimension** `q > N`. -/
theorem pn_Hq_subsingleton_gt_dim {N : ℕ} (n : ℤ) {q : ℕ} (hq : N < q) :
    Subsingleton ((twistAbN R N n).H' q ⊤) := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  refine pn_Hsucc_subsingleton_of_exactAt n q fun c hc _ => ⟨0, fun _ _ => rfl, ?_⟩
  funext I
  rw [map_zero]
  refine (hc I ?_).symm
  have := card_le_univ I
  simp only [Fintype.card_fin] at this
  omega

end ArithCoh.PNCoh
