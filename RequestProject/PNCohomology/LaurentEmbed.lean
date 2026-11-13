module

public import RequestProject.PNCohomology.Laurent
public import RequestProject.PNCohomology.CanonicalTwistFractionAdapterCore
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Lean.Elab.Tactic.NormCast
public import RequestProject.PNCohomology.PNCover

/-!
# Iteration 3 (VIII–IX): homogeneous localizations as Laurent pieces

Let `LR R N = R[X₀^{±1}, …, X_N^{±1}]` (Mathlib's `AddMonoidAlgebra R (Fin (N+1) → ℤ)`, i.e.
finitely supported Laurent sums).  For every finite `I` the monomial `X_I` is a unit in `LR`, so
the localization `S_{X_I}` maps to `LR` (`ell I`, Mathlib's `IsLocalization.Away.lift`).

* `ell_locMap`: these maps are compatible with the localization maps `S_{X_I} → S_{X_J}`
  (`I ⊆ J`) used for the restriction maps of `O(n)` in Iteration 2;
* `ell_injective`: `S_{X_I} → LR` is injective;
* **(M1)** `adm_ell`, `exists_ell_of_adm`: the image of the degree-`n` part `(S_{X_I})_n` is
  exactly the set of Laurent sums all of whose monomials `X^a` satisfy `∑ aᵢ = n` and
  `aⱼ ≥ 0` for `j ∉ I` (`Laurent.Adm n I`).
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.PNCoh

open AlgebraicGeometry Finset MvPolynomial AddMonoidAlgebra ArithCoh.Projective ArithCoh.PN
  ArithCoh.Laurent

variable {R : Type} [CommRing R] {N : ℕ}

variable (R N) in
/-- Laurent polynomials `R[X₀^{±1}, …, X_N^{±1}]`. -/
abbrev LR := AddMonoidAlgebra R (Fin (N + 1) → ℤ)

variable (N) in
/-- Exponent vectors `ℕ^{N+1} → ℤ^{N+1}`. -/
def expHom : (Fin (N + 1) →₀ ℕ) →+ (Fin (N + 1) → ℤ) where
  toFun e i := e i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] lemma expHom_apply (e : Fin (N + 1) →₀ ℕ) (i : Fin (N + 1)) : expHom N e i = e i := rfl

lemma expHom_injective : Function.Injective (expHom N) := by
  intro e e' h
  ext i
  have := congrFun h i
  simpa using this

variable (R N) in
/-- `R[X₀, …, X_N] → R[X₀^{±1}, …, X_N^{±1}]`. -/
def polyToL : MvPolynomial (Fin (N + 1)) R →+* LR R N :=
  AddMonoidAlgebra.mapDomainRingHom R (expHom N)

lemma polyToL_apply (p : MvPolynomial (Fin (N + 1)) R) :
    polyToL R N p = Finsupp.mapDomain (expHom N) p := rfl

lemma polyToL_injective : Function.Injective (polyToL R N) :=
  Finsupp.mapDomain_injective expHom_injective

lemma polyToL_monomial (e : Fin (N + 1) →₀ ℕ) (r : R) :
    polyToL R N (monomial e r) = single (expHom N e) r := Finsupp.mapDomain_single

lemma polyToL_C (r : R) : polyToL R N (C r) = single 0 r := by
  rw [← monomial_zero', polyToL_monomial, map_zero]

/-- The indicator vector `1_I` (exponent of `X_I`). -/
def ind (I : Finset (Fin (N + 1))) : Fin (N + 1) → ℤ := fun j => if j ∈ I then 1 else 0

lemma polyToL_Xprod (I : Finset (Fin (N + 1))) : polyToL R N (Xprod R N I) = single (ind I) 1 := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Xprod, prod_empty, map_one]
    have : ind (∅ : Finset (Fin (N + 1))) = 0 := by ext; simp [ind]
    rw [this]; rfl
  | insert a I ha ih =>
    rw [Xprod, prod_insert ha, map_mul, ← Xprod, ih]
    change polyToL R N (monomial (Finsupp.single a 1) 1) * _ = _
    rw [polyToL_monomial, single_mul_single, one_mul]
    · congr 1
      ext j
      simp only [expHom_apply, Pi.add_apply, ind, mem_insert]
      by_cases hj : j = a
      · subst hj; simp [ha]
      · simp [hj]

lemma single_ind_mul_neg (g : Fin (N + 1) → ℤ) :
    (single g (1 : R) * single (-g) 1 : LR R N) = 1 := by
  rw [single_mul_single, add_neg_cancel, one_mul]; rfl

lemma isUnit_polyToL_Xprod (I : Finset (Fin (N + 1))) : IsUnit (polyToL R N (Xprod R N I)) := by
  rw [polyToL_Xprod]
  exact IsUnit.of_mul_eq_one _ (single_ind_mul_neg _)

/-- **The Laurent embedding** `S_{X_I} → R[X^{±1}]`. -/
def ell (I : Finset (Fin (N + 1))) : Localization.Away (Xprod R N I) →+* LR R N :=
  IsLocalization.Away.lift (Xprod R N I) (isUnit_polyToL_Xprod I)

lemma ell_algebraMap (I : Finset (Fin (N + 1))) (a : MvPolynomial (Fin (N + 1)) R) :
    ell I (algebraMap _ _ a) = polyToL R N a :=
  IsLocalization.lift_eq _ _

lemma single_ind_pow (I : Finset (Fin (N + 1))) (k : ℕ) :
    (single (ind I) (1 : R) : LR R N) ^ k = single ((k : ℤ) • ind I) 1 := by
  induction k with
  | zero => simp; rfl
  | succ k ih => rw [pow_succ, ih, single_mul_single, one_mul]; congr 1; push_cast; ring_nf

lemma ell_mk_mul (I : Finset (Fin (N + 1))) (a : MvPolynomial (Fin (N + 1)) R) (k : ℕ) :
    ell I (Localization.mk a (powSub (Xprod R N I) k)) * single ((k : ℤ) • ind I) 1 =
      polyToL R N a := by
  have h : Localization.mk a (powSub (Xprod R N I) k) *
      algebraMap _ (Localization.Away (Xprod R N I)) (Xprod R N I ^ k) = algebraMap _ _ a := by
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm]⟩
  have := congrArg (ell I) h
  rw [map_mul, ell_algebraMap, ell_algebraMap, map_pow, polyToL_Xprod, single_ind_pow] at this
  exact this

lemma ell_mk (I : Finset (Fin (N + 1))) (a : MvPolynomial (Fin (N + 1)) R) (k : ℕ) :
    ell I (Localization.mk a (powSub (Xprod R N I) k)) =
      polyToL R N a * single (-((k : ℤ) • ind I)) 1 := by
  rw [← ell_mk_mul I a k, mul_assoc, single_ind_mul_neg, mul_one]

/-- **Compatibility with the localization maps** `S_{X_I} → S_{X_J}`. -/
theorem ell_locMap {I J : Finset (Fin (N + 1))} (hdvd : Xprod R N I ∣ Xprod R N J)
    (y : Localization.Away (Xprod R N I)) : ell J (locMap hdvd y) = ell I y := by
  have : (ell J).comp (locMap hdvd) = ell I :=
    IsLocalization.ringHom_ext (Submonoid.powers (Xprod R N I)) (by
      ext a <;> simp [ell_algebraMap, locMap_algebraMap])
  exact congrFun (congrArg DFunLike.coe this) y

/-- **The Laurent embedding is injective.** -/
theorem ell_injective (I : Finset (Fin (N + 1))) : Function.Injective (ell (R := R) I) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  induction y using Localization.induction_on with
  | H x =>
  obtain ⟨a, ⟨_, k, rfl⟩⟩ := x
  have h := ell_mk_mul I a k
  change ell I (Localization.mk a (powSub (Xprod R N I) k)) * _ = _ at h
  rw [hy, zero_mul] at h
  have ha : a = 0 := polyToL_injective (by rw [← h, map_zero])
  rw [ha, Localization.mk_zero]

/-! ### The image of the degree-`n` part -/

lemma sum_ind (I : Finset (Fin (N + 1))) : ∑ j, ind I j = I.card := by
  simp [ind, sum_ite_mem]

lemma sum_expHom (e : Fin (N + 1) →₀ ℕ) : ∑ j, expHom N e j = (e.degree : ℤ) := by
  rw [Finsupp.degree_eq_sum]
  push_cast
  rfl

/-- **(M1), one direction**: `ell` maps `(S_{X_I})_n` into the admissible Laurent sums. -/
theorem adm_ell {I : Finset (Fin (N + 1))} (hI : I.Nonempty) {n : ℤ}
    (y : Localization.Away (Xprod R N I)) (hy : y ∈ AwayDeg (Xprod_mem I) (card_pos.2 hI) n) :
    Adm n I (ell I y : L (Fin (N + 1)) R) := by
  obtain ⟨k, m, a, ha, hm, rfl⟩ := hy
  rw [ell_mk]
  intro x hx
  rw [Finsupp.mem_support_iff] at hx
  have hcoef : (polyToL R N a * single (-((k : ℤ) • ind I)) 1 : LR R N) x =
      polyToL R N a (x + (k : ℤ) • ind I) := by
    rw [mul_single_apply_aux (m₂ := x + (k : ℤ) • ind I), mul_one]
    intro m' _
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [h]; abel
  change (polyToL R N a * single (-((k : ℤ) • ind I)) 1 : LR R N) x ≠ 0 at hx
  rw [hcoef, polyToL_apply] at hx
  by_cases hr : x + (k : ℤ) • ind I ∈ Set.range (expHom N)
  · obtain ⟨e, he⟩ := hr
    rw [← he, Finsupp.mapDomain_apply expHom_injective] at hx
    have hdeg : e.degree = m := by
      have := (mem_homogeneousSubmodule m a).1 ha
      rw [Finsupp.degree_eq_weight_one]
      exact this (by simpa [coeff] using hx)
    have hx' : x = expHom N e - (k : ℤ) • ind I := by rw [he]; abel
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hx']
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum]
      rw [sum_expHom, sum_ind, hdeg, hm]
      ring
    · by_contra hjI
      have h1 := mem_neg.1 hj
      rw [hx'] at h1
      simp [ind, hjI] at h1
      omega
  · exact absurd (Finsupp.mapDomain_notin_range _ _ hr) hx

/-- A single admissible monomial lies in the image of `(S_{X_I})_n`. -/
lemma single_mem_image {I : Finset (Fin (N + 1))} (hI : I.Nonempty) {n : ℤ}
    (x : Fin (N + 1) → ℤ) (hx : ∑ j, x j = n ∧ neg x ⊆ I) (r : R) :
    ∃ y ∈ AwayDeg (Xprod_mem (R := R) I) (card_pos.2 hI) n,
      ell I y = (single x r : LR R N) := by
  set k : ℕ := ∑ j, (x j).natAbs
  have hk : ∀ j, -x j ≤ k := by
    intro j
    have h1 : ((x j).natAbs : ℤ) ≤ k := by
      have := single_le_sum (f := fun j => (x j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
      exact_mod_cast this
    have h2 : -x j ≤ (x j).natAbs := by rw [Int.natCast_natAbs]; exact neg_le_abs _
    linarith
  have hnn : ∀ j, 0 ≤ x j + (k : ℤ) * ind I j := by
    intro j
    by_cases hj : j ∈ I
    · simp only [ind, hj, if_true, mul_one]; linarith [hk j]
    · have : j ∉ neg x := fun h => hj (hx.2 h)
      rw [Laurent.mem_neg, not_lt] at this
      simp [ind, hj, this]
  let e : Fin (N + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (x j + (k : ℤ) * ind I j).toNat
  have he : expHom N e = x + (k : ℤ) • ind I := by
    ext j
    simp only [expHom_apply, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (Finsupp.equivFunOnFinite.symm fun j => (x j + (k : ℤ) * ind I j).toNat) j =
      (x j + (k : ℤ) * ind I j).toNat from rfl]
    exact Int.toNat_of_nonneg (hnn j)
  have hdeg : ((e.degree : ℕ) : ℤ) = n + k * I.card := by
    rw [← sum_expHom, he]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_ind, hx.1]
  refine ⟨Localization.mk (monomial e r) (powSub (Xprod R N I) k),
    AwayDeg.mk_mem _ _ (isHomogeneous_monomial (d := e) r (n := e.degree) rfl) hdeg, ?_⟩
  rw [ell_mk, polyToL_monomial, single_mul_single, mul_one, he, add_neg_cancel_right]

/-- **(M1), other direction**: every admissible Laurent sum comes from `(S_{X_I})_n`. -/
theorem exists_ell_of_adm {I : Finset (Fin (N + 1))} (hI : I.Nonempty) {n : ℤ}
    (p : L (Fin (N + 1)) R) (hp : Adm n I p) :
    ∃ y ∈ AwayDeg (Xprod_mem (R := R) I) (card_pos.2 hI) n, (ell I y : L (Fin (N + 1)) R) = p := by
  have key : ∀ s ⊆ p.support, ∃ y ∈ AwayDeg (Xprod_mem (R := R) I) (card_pos.2 hI) n,
      (ell I y : L (Fin (N + 1)) R) = ∑ a ∈ s, Finsupp.single a (p a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨0, zero_mem _, by rw [map_zero, sum_empty]⟩
    | insert a s ha ih =>
      intro hs
      obtain ⟨y, hy, hy'⟩ := ih ((subset_insert a s).trans hs)
      obtain ⟨z, hz, hz'⟩ := single_mem_image hI a (hp a (hs (mem_insert_self a s))) (p a)
      refine ⟨z + y, add_mem hz hy, ?_⟩
      rw [map_add, sum_insert ha]
      rw [hy', hz']
  obtain ⟨y, hy, hy'⟩ := key p.support subset_rfl
  exact ⟨y, hy, hy'.trans (Finsupp.sum_single p)⟩

end ArithCoh.PNCoh
