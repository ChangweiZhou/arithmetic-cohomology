module

public import RequestProject.PNCohomology.PNTop
public import RequestProject.PNCohomology.SheafCechAugmentationCore
public import RequestProject.SheafCohomology.H0SectionsCore
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Positivity
public import Lean.Elab.Tactic.Omega
public import Lean.Elab.Tactic.NormCast

/-!
# Iteration 3 (XI): `H⁰(ℙᴺ_R, O(n))`

* Generic (any abelian sheaf, any finite `OpenSys` covering `O ∅`): `at0 s` is the Čech
  `0`-cochain of a section `s ∈ F(O ∅)` (augmented complex), `at0_eq_zero` (**locality**) and
  `exists_at0` (**gluing**): `F(O ∅)` is the kernel of the first Čech differential.
* `θ0 m n : Γ(ℙ^{m+1}, O(n)) → R[X^{±1}]`, the Laurent expansion of a global section on `D₊(X₀)`;
  it is a bijection onto `posL` (Laurent sums of monomials `X^a`, `aᵢ ≥ 0`, `∑ aᵢ = n`), by the
  Laurent cocycle computation `cocycle_zero` (here `N ≥ 1` is used).
* `h0LinearEquiv m n : H⁰(ℙ^{m+1}_R, O(n)) ≃ₗ[R] posL` for the canonical `R`-module structure;
* `posLEquivHom : posL ≃ₗ[R] homogeneousSubmodule (Fin (N+1)) R n.toNat` for `n ≥ 0`, and
  `posL = 0` for `n < 0`.
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.PNCoh

open AlgebraicGeometry CategoryTheory Opposite Finset MvPolynomial ArithCoh.Projective ArithCoh.PN
  ArithCoh.Laurent ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.SheafCoh ArithCoh.Curves
  ArithCoh.CechRes

variable {R : Type} [CommRing R]

/-! ### Nonnegative Laurent monomials -/

/-- Exponents of the homogeneous monomials of degree `n`: `aᵢ ≥ 0`, `∑ aᵢ = n`. -/
def posExp (N : ℕ) (n : ℤ) : Set (Fin (N + 1) → ℤ) := {a | ∑ i, a i = n ∧ ∀ i, 0 ≤ a i}

variable (R) in
/-- Laurent sums of nonnegative monomials of degree `n`. -/
abbrev posL (N : ℕ) (n : ℤ) : Submodule R (L (Fin (N + 1)) R) :=
  Finsupp.supported R R (posExp N n)

/-! ### Global sections, for `N = m + 1` -/

section Core

variable (m : ℕ) (n : ℤ)

/-- Global sections of `O(n)` on `ℙ^{m+1}_R`. -/
abbrev Γtop : Type := (twistAbN R (m + 1) n).val.obj (op ⊤)

/-- The Čech cocycle of a global section. -/
abbrev δ0 (s : Γtop (R := R) m n) : (pnS R (m + 1) n).Cochain :=
  (pnS R (m + 1) n).d (at0 (twistAbN R (m + 1) n) (pnSys R (m + 1)) s)

lemma δ0_add (s t : Γtop (R := R) m n) : δ0 m n (s + t) = δ0 m n s + δ0 m n t := by
  exact (congrArg (pnS R (m + 1) n).d
    (at0_add (twistAbN R (m + 1) n) (pnSys R (m + 1)) s t)).trans (map_add _ _ _)

lemma ΛC_δ0_cocycle (s : Γtop (R := R) m n) :
    (constSys (Fin (m + 2)) R).d (ΛC n (δ0 m n s)) = 0 := by
  rw [← ΛC_d n _ (d_empty n _), System.d_d, ΛC_zero]

lemma ΛC_δ0_conc (s : Γtop (R := R) m n) : (constSys (Fin (m + 2)) R).Conc 1 (ΛC n (δ0 m n s)) :=
  ΛC_conc n (System.Conc.d (at0_conc (twistAbN R (m + 1) n) (pnSys R (m + 1)) s))

lemma fin_zero_ne_one : (0 : Fin (m + 2)) ≠ 1 := by simp

/-- **The Laurent expansion of a global section** (on `D₊(X₀)`). -/
def θ0fun (s : Γtop (R := R) m n) : L (Fin (m + 2)) R := ΛC n (δ0 m n s) {0}

lemma θ0fun_mem (s : Γtop (R := R) m n) : θ0fun m n s ∈ posL R (m + 1) n := by
  obtain ⟨-, h⟩ := cocycle_zero 0 1 (fin_zero_ne_one m) (ΛC n (δ0 m n s)) (ΛC_adm n _)
    (ΛC_δ0_cocycle m n s)
  rw [Finsupp.mem_supported]
  intro a ha
  obtain ⟨h1, h2⟩ := h a ha
  refine ⟨h1, fun i => ?_⟩
  by_contra hi
  have : i ∈ neg a := mem_neg.2 (lt_of_not_ge hi)
  rw [h2] at this
  simp at this

/-- `θ0` as an additive map into `posL`. -/
def θ0 : Γtop (R := R) m n →+ posL R (m + 1) n where
  toFun s := ⟨θ0fun m n s, θ0fun_mem m n s⟩
  map_zero' := Subtype.ext (by
    change ΛC n (δ0 m n 0) {0} = 0
    have : δ0 (R := R) m n 0 = 0 := by
      have h := δ0_add (R := R) m n 0 0
      rw [add_zero] at h
      exact left_eq_add.1 h
    rw [this, ΛC_zero]; rfl)
  map_add' s t := Subtype.ext (by
    change ΛC n (δ0 m n (s + t)) {0} = ΛC n (δ0 m n s) {0} + ΛC n (δ0 m n t) {0}
    rw [δ0_add, ΛC_add]; rfl)

lemma θ0_apply (s : Γtop (R := R) m n) : (θ0 m n s : L (Fin (m + 2)) R) = ΛC n (δ0 m n s) {0} :=
  rfl

theorem θ0_injective : Function.Injective (θ0 (R := R) m n) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  have hs' : ΛC n (δ0 m n s) {0} = 0 := congrArg Subtype.val hs
  obtain ⟨h, -⟩ := cocycle_zero 0 1 (fin_zero_ne_one m) (ΛC n (δ0 m n s)) (ΛC_adm n _)
    (ΛC_δ0_cocycle m n s)
  have hz : ΛC n (δ0 m n s) = ΛC n 0 := by
    rw [ΛC_zero]
    funext I
    by_cases hI : I.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.1 hI
      rw [h i, hs']; rfl
    · exact ΛC_δ0_conc m n s I hI
  have := ΛC_injective n (d_empty n _) rfl hz
  exact at0_eq_zero pnSys_cov s this

/-- The Laurent cochain concentrated on singletons with constant value `p`. -/
def singC (p : L (Fin (m + 2)) R) : (constSys (Fin (m + 2)) R).Cochain := fun I =>
  if I.card = 1 then p else 0

lemma d_singC (p : L (Fin (m + 2)) R) : (constSys (Fin (m + 2)) R).d (singC m p) = 0 := by
  funext J
  by_cases hJ : J.card = 2
  · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hJ
    rcases lt_or_gt_of_ne hij with h | h
    · rw [System.d_pair _ _ h]; simp [singC]
    · rw [pair_comm, System.d_pair _ _ h]; simp [singC]
  · rw [System.d_apply]
    refine sum_eq_zero fun i hi => ?_
    have : (J.erase i).card ≠ 1 := by
      rw [card_erase_of_mem hi]; have := card_pos.2 ⟨i, hi⟩; omega
    simp [singC, this]

theorem θ0_surjective : Function.Surjective (θ0 (R := R) m n) := by
  rintro ⟨p, hp⟩
  have hadm : AdmC n (singC m p) := by
    intro I a ha
    simp only [singC] at ha
    split_ifs at ha
    · have := (Finsupp.mem_supported _ _).1 hp (Finset.mem_coe.2 ha)
      refine ⟨this.1, ?_⟩
      intro i hi
      exact absurd (this.2 i) (not_le.2 (mem_neg.1 hi))
    · simp at ha
  obtain ⟨c, hc0, hc⟩ := ΛC_surjective n (singC m p) hadm (by simp [singC])
  have hdc : (pnS R (m + 1) n).d c = 0 := by
    apply ΛC_injective n (d_empty n _) rfl
    rw [ΛC_d n c hc0, hc, d_singC, ΛC_zero]
  have hconc : (pnS R (m + 1) n).Conc 1 c := conc_of_ΛC n hc0 (by
    rw [hc]; intro I hI; simp [singC, hI])
  obtain ⟨s, hs⟩ := exists_at0 pnSys_cov c hconc hdc
  refine ⟨s, Subtype.ext ?_⟩
  change ΛC n (δ0 m n s) {0} = p
  rw [δ0, hs, hc]
  simp [singC]

/-- `R`-linearity of `θ0` for the base action. -/
theorem θ0_smul (r : R) (s : Γtop (R := R) m n) :
    θ0 m n ((baseAct (pnBase R (m + 1)) (PNTwist R (m + 1) n) r).val.app (op ⊤) s) =
      r • θ0 m n s := by
  apply Subtype.ext
  rw [Submodule.coe_smul, θ0_apply, θ0_apply]
  have e : at0 (twistAbN R (m + 1) n) (pnSys R (m + 1))
      ((baseAct (pnBase R (m + 1)) (PNTwist R (m + 1) n) r).val.app (op ⊤) s) =
      mapCochain (baseAct (pnBase R (m + 1)) (PNTwist R (m + 1) n) r) (pnSys R (m + 1))
        (at0 (twistAbN R (m + 1) n) (pnSys R (m + 1)) s) :=
    at0_map (twistAbN R (m + 1) n) (pnSys R (m + 1))
      (baseAct (pnBase R (m + 1)) (PNTwist R (m + 1) n) r) s
  change ΛC n ((pnS R (m + 1) n).d (at0 _ _ _)) {0} = _
  rw [e, d_mapCochain, ΛC_mapCochain_baseAct]
  rfl

/-- `H⁰(ℙ^{m+1}_R, O(n)) ≃+ posL`. -/
def h0AddEquiv : (twistAbN R (m + 1) n).H' 0 ⊤ ≃+ posL R (m + 1) n :=
  (H0AddEquiv (twistAbN R (m + 1) n) ⊤).trans
    (AddEquiv.ofBijective (θ0 m n) ⟨θ0_injective m n, θ0_surjective m n⟩)

/-- **`H⁰(ℙ^{m+1}_R, O(n)) ≃ₗ[R] posL`** for the canonical `R`-module structure. -/
def h0LinearEquiv : HR (pnBase R (m + 1)) (PNTwist R (m + 1) n) 0 ≃ₗ[R] posL R (m + 1) n :=
  { h0AddEquiv m n with
    map_smul' := fun r x => by
      change h0AddEquiv m n (H'map (baseAct (pnBase R (m + 1)) (PNTwist R (m + 1) n) r) 0 ⊤ x) =
        r • h0AddEquiv m n x
      change θ0 m n (H0AddEquiv _ ⊤ (x.comp (Abelian.Ext.mk₀ _) (add_zero 0))) =
        r • θ0 m n (H0AddEquiv _ ⊤ x)
      rw [H0AddEquiv_comp_mk₀, θ0_smul] }

/-- On a global section, `h0LinearEquiv` is the Laurent expansion on `D₊(X₀)`. -/
lemma h0LinearEquiv_apply (x : HR (pnBase R (m + 1)) (PNTwist R (m + 1) n) 0) :
    (h0LinearEquiv m n x : L (Fin (m + 2)) R) =
      ΛC n (δ0 m n (H0AddEquiv (twistAbN R (m + 1) n) ⊤ x)) {0} := rfl

end Core

/-! ### `posL` and homogeneous polynomials -/

/-- Monomial exponents of degree `k` correspond to `posExp N k`. -/
def posExpEquiv (N : ℕ) (k : ℕ) :
    {d : Fin (N + 1) →₀ ℕ | d.degree = k} ≃ posExp N (k : ℤ) where
  toFun d := ⟨fun i => (d.1 i : ℤ), by
    refine ⟨?_, fun i => by positivity⟩
    have h : ∑ i, d.1 i = k := by rw [← Finsupp.degree_eq_sum]; exact d.2
    show ∑ i, ((d.1 i : ℕ) : ℤ) = (k : ℤ)
    exact_mod_cast h⟩
  invFun a := ⟨Finsupp.equivFunOnFinite.symm fun i => (a.1 i).toNat, by
    show Finsupp.degree _ = k
    rw [Finsupp.degree_eq_sum]
    have h1 : ∀ i, (((a.1 i).toNat : ℕ) : ℤ) = a.1 i := fun i => Int.toNat_of_nonneg (a.2.2 i)
    have : ((∑ i, (a.1 i).toNat : ℕ) : ℤ) = k := by
      rw [Nat.cast_sum]; simp only [h1]; exact a.2.1
    exact_mod_cast this⟩
  left_inv d := Subtype.ext (Finsupp.ext fun i => by simp)
  right_inv a := Subtype.ext (funext fun i => by
    show (((a.1 i).toNat : ℕ) : ℤ) = a.1 i
    exact Int.toNat_of_nonneg (a.2.2 i))

variable (R) in
/-- **`posL R N k ≃ₗ[R] homogeneousSubmodule (Fin (N+1)) R k`**: a Laurent sum of nonnegative
monomials `X^a` is the homogeneous polynomial with the same coefficients. -/
def posLEquivHom (N k : ℕ) :
    posL R N (k : ℤ) ≃ₗ[R] homogeneousSubmodule (Fin (N + 1)) R k :=
  ((Finsupp.supportedEquivFinsupp (posExp N k)).trans
    (Finsupp.domLCongr (posExpEquiv N k).symm)).trans
    ((Finsupp.supportedEquivFinsupp (M := R) (R := R)
      {d : Fin (N + 1) →₀ ℕ | d.degree = k}).symm.trans
      (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported (Fin (N + 1)) R k).symm))

lemma posExp_eq_empty {N : ℕ} {n : ℤ} (hn : n < 0) : posExp N n = ∅ := by
  ext a
  simp only [posExp, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h ha
  have : 0 ≤ ∑ i, a i := sum_nonneg fun i _ => ha i
  omega

lemma posL_subsingleton {N : ℕ} {n : ℤ} (hn : n < 0) : Subsingleton (posL R N n) := by
  constructor
  rintro ⟨p, hp⟩ ⟨q, hq⟩
  rw [posL, posExp_eq_empty hn, Finsupp.supported_empty, Submodule.mem_bot] at hp hq
  exact Subtype.ext (hp.trans hq.symm)

end ArithCoh.PNCoh
