import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! # Finite residue duality, part 2: the socle lemma for transition determinants

Pure commutative algebra (any commutative base ring).

* `koszulSubmodule y`: the span of the Koszul vectors `y_l e_j - y_j e_l`.
* `det_updateRow_mem_of_mem_koszul`: Cramer's rule shows that a determinant one of whose rows
  is a Koszul vector lies in any ideal `𝔞` containing `row_k · y` for the other rows.
* `det_sub_det_mem`: hence `det S ≡ det D (mod 𝔞)` when `S - D` has Koszul rows and
  `D y ∈ 𝔞ⁿ` (independence of the transition determinant).
* `coeff_eq_zero_of_mem_span_X_pow`: the coefficient of `X^(N,…,N)` vanishes on the monomial
  ideal `(X_i^(N+1))`.
* `eq_zero_of_smul_det_mem` (**socle lemma**): if `f = T y`, syzygies of `y` are Koszul,
  `u y_i^(N+1) ∈ (f)`, and `Φ : R → Λ[X]` sends `y_i ↦ X_i` with `Φ u`, `Φ s` of unit constant
  term, then `λ s det T ∈ (f)` forces `λ = 0`.  This is the elementary core of Tate's /
  Wiebe's theorem used for the hard half of finite residue duality.
-/

noncomputable section
set_option autoImplicit false
open Matrix

namespace ArithCoh.Faltings.ResidueDuality

section Koszul

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The Koszul vector `y_l e_j - y_j e_l`. -/
def koszulVec (y : n → R) (j l : n) : n → R := Pi.single j (y l) - Pi.single l (y j)

/-- The submodule of `Rⁿ` spanned by the Koszul vectors of `y`. -/
def koszulSubmodule (y : n → R) : Submodule R (n → R) :=
  Submodule.span R (Set.range fun p : n × n => koszulVec y p.1 p.2)

theorem koszulVec_dotProduct (y : n → R) (j l : n) : koszulVec y j l ⬝ᵥ y = 0 := by
  simp only [koszulVec, sub_dotProduct, single_dotProduct]
  ring

theorem dotProduct_eq_zero_of_mem_koszul (y : n → R) {v : n → R}
    (hv : v ∈ koszulSubmodule y) : v ⬝ᵥ y = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j, l⟩, rfl⟩ := hx
    exact koszulVec_dotProduct y j l
  | zero => exact zero_dotProduct y
  | add x z _ _ hx hz => rw [add_dotProduct, hx, hz, add_zero]
  | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

/-- Expansion of a determinant along an updated row through the adjugate. -/
theorem det_updateRow_eq_sum (P : Matrix n n R) (i : n) (w : n → R) :
    (P.updateRow i w).det = ∑ m, w m * P.adjugate m i := by
  rw [det_eq_sum_mul_adjugate_row _ i]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [updateRow_self, adjugate_apply, adjugate_apply, updateRow_idem]

/-- Cramer: the `i`-th adjugate column `c` satisfies `c_l y_m ≡ c_m y_l` modulo `𝔞` when the rows
other than `i` pair into `𝔞`. -/
theorem adjugate_cross_mem (P : Matrix n n R) (y : n → R) (𝔞 : Ideal R) (i : n)
    (hrows : ∀ k, k ≠ i → P k ⬝ᵥ y ∈ 𝔞) (l m : n) :
    P.adjugate l i * y m - P.adjugate m i * y l ∈ 𝔞 := by
  set A := P.updateRow i (Pi.single l 1) with hA
  have hdet : A.det = P.adjugate l i := (adjugate_apply P l i).symm
  have hcol : ∀ m', A.adjugate m' i = P.adjugate m' i := by
    intro m'
    rw [adjugate_apply, adjugate_apply, hA, updateRow_idem]
  have hcr : A.adjugate *ᵥ (A *ᵥ y) = A.det • y := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have hm := congrFun hcr m
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hm
  have hAi : (∑ x, A i x * y x) = y l := by
    simp only [hA, updateRow_self, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hrest : (∑ x ∈ Finset.univ.erase i, A.adjugate m x * ∑ x_1, A x x_1 * y x_1) ∈ 𝔞 := by
    refine Ideal.sum_mem _ fun k hk => Ideal.mul_mem_left _ _ ?_
    have hk' : k ≠ i := Finset.ne_of_mem_erase hk
    have : (∑ x_1, A k x_1 * y x_1) = P k ⬝ᵥ y := by
      simp only [hA, updateRow_ne hk', dotProduct]
    rw [this]
    exact hrows k hk'
  rw [hAi, hcol m, hdet] at hm
  have : P.adjugate l i * y m - P.adjugate m i * y l =
      ∑ x ∈ Finset.univ.erase i, A.adjugate m x * ∑ x_1, A x x_1 * y x_1 := by
    rw [← hm]; ring
  rw [this]
  exact hrest

/-- **Determinants with a Koszul row.** -/
theorem det_updateRow_mem_of_mem_koszul (P : Matrix n n R) (y : n → R) (𝔞 : Ideal R) (i : n)
    (hrows : ∀ k, k ≠ i → P k ⬝ᵥ y ∈ 𝔞) {v : n → R} (hv : v ∈ koszulSubmodule y) :
    (P.updateRow i v).det ∈ 𝔞 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j, l⟩, rfl⟩ := hx
    rw [det_updateRow_eq_sum]
    have : (∑ m, koszulVec y j l m * P.adjugate m i) =
        P.adjugate j i * y l - P.adjugate l i * y j := by
      simp only [koszulVec, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    rw [this]
    exact adjugate_cross_mem P y 𝔞 i hrows j l
  | zero =>
    rw [det_updateRow_eq_sum]
    simp
  | add x z _ _ hx hz => rw [det_updateRow_add]; exact add_mem hx hz
  | smul a x _ hx => rw [det_updateRow_smul]; exact Ideal.mul_mem_left _ _ hx

/-- **Independence of the transition determinant.** -/
theorem det_sub_det_mem (S D : Matrix n n R) (y : n → R) (𝔞 : Ideal R)
    (hD : ∀ k, D k ⬝ᵥ y ∈ 𝔞) (hSD : ∀ k, S k - D k ∈ koszulSubmodule y) :
    S.det - D.det ∈ 𝔞 := by
  classical
  let P : Finset n → Matrix n n R := fun s => Matrix.of fun k => if k ∈ s then S k else D k
  have hrow : ∀ s k, P s k ⬝ᵥ y ∈ 𝔞 := by
    intro s k
    by_cases hk : k ∈ s
    · have : P s k = D k + (S k - D k) := by
        ext; simp [P, hk]
      rw [this, add_dotProduct, dotProduct_eq_zero_of_mem_koszul y (hSD k), add_zero]
      exact hD k
    · have : P s k = D k := by ext; simp [P, hk]
      rw [this]; exact hD k
  have key : ∀ s : Finset n, (P s).det - D.det ∈ 𝔞 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : P ∅ = D := by ext; simp [P]
      rw [this, sub_self]; exact zero_mem _
    | insert a s ha ih =>
      have h1 : P (insert a s) = (P s).updateRow a (D a + (S a - D a)) := by
        ext k j
        by_cases hk : k = a
        · subst hk; simp [P]
        · simp [P, updateRow_ne hk, hk]
      have h2 : (P s).updateRow a (D a) = P s := by
        conv_rhs => rw [← updateRow_eq_self (P s) a]
        congr 1
        ext; simp [P, ha]
      rw [h1, det_updateRow_add, h2]
      have h3 : ((P s).updateRow a (S a - D a)).det ∈ 𝔞 :=
        det_updateRow_mem_of_mem_koszul (P s) y 𝔞 a (fun k _ => hrow s k) (hSD a)
      have : (P s).det + ((P s).updateRow a (S a - D a)).det - D.det =
          ((P s).det - D.det) + ((P s).updateRow a (S a - D a)).det := by ring
      rw [this]
      exact add_mem ih h3
  have : P Finset.univ = S := by ext; simp [P]
  simpa [this] using key Finset.univ

end Koszul

section Monomial

variable {Λ : Type*} [CommRing Λ] {n : Type*} [Fintype n] [DecidableEq n]

/-- The exponent `(N, …, N)`. -/
def constExp (n : Type*) [Fintype n] (N : ℕ) : n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ => N

/-- The coefficient of `X^(N,…,N)` vanishes on the ideal `(X_i^(N+1))`. -/
theorem coeff_eq_zero_of_mem_span_X_pow (N : ℕ) {p : MvPolynomial n Λ}
    (hp : p ∈ Ideal.span (Set.range fun i : n => (MvPolynomial.X i : MvPolynomial n Λ) ^ (N + 1))) :
    MvPolynomial.coeff (constExp n N) p = 0 := by
  have hrange : (Set.range fun i : n => (MvPolynomial.X i : MvPolynomial n Λ) ^ (N + 1)) =
      (fun s => MvPolynomial.monomial s (1 : Λ)) ''
        (Set.range fun i : n => Finsupp.single i (N + 1)) := by
    ext q
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and, MvPolynomial.X_pow_eq_monomial]
  rw [hrange, MvPolynomial.mem_ideal_span_monomial_image] at hp
  by_contra h
  obtain ⟨_, ⟨i, rfl⟩, hle⟩ := hp _ (MvPolynomial.mem_support_iff.mpr h)
  have := hle i
  simp [constExp] at this

theorem coeff_constExp_mul_prod (N : ℕ) (q : MvPolynomial n Λ) :
    MvPolynomial.coeff (constExp n N) (q * ∏ i, (MvPolynomial.X i : MvPolynomial n Λ) ^ N) =
      MvPolynomial.constantCoeff q := by
  have hprod : (∏ i, (MvPolynomial.X i : MvPolynomial n Λ) ^ N) =
      MvPolynomial.monomial (constExp n N) 1 := by
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype]
    · rfl
    · intro i; simp
  rw [hprod, MvPolynomial.coeff_mul_monomial', if_pos le_rfl, tsub_self, mul_one,
    MvPolynomial.constantCoeff]
  rfl

end Monomial

section Socle

variable {Λ R : Type*} [CommRing Λ] [CommRing R] [Algebra Λ R]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **Socle lemma (abstract Wiebe).** Let `f = T y` in `R`, assume every syzygy of `y` is a
Koszul syzygy and `u y_i^(N+1) ∈ (f)`. Let `Φ : R → Λ[X]` be a `Λ`-algebra map with
`Φ (y_i) = X_i`, and let `u, s ∈ R` have `Φ`-images of unit constant term. Then
`λ s det T ∈ (f)` (with `λ ∈ Λ`) forces `λ = 0`. -/
theorem eq_zero_of_smul_det_mem (y f : n → R) (T : Matrix n n R) (hT : T *ᵥ y = f)
    (hkos : ∀ v : n → R, v ⬝ᵥ y = 0 → v ∈ koszulSubmodule y)
    (N : ℕ) (u : R) (hu : ∀ i, u * y i ^ (N + 1) ∈ Ideal.span (Set.range f))
    (Φ : R →ₐ[Λ] MvPolynomial n Λ) (hΦ : ∀ i, Φ (y i) = MvPolynomial.X i)
    (hΦu : IsUnit (MvPolynomial.constantCoeff (Φ u)))
    (s : R) (hΦs : IsUnit (MvPolynomial.constantCoeff (Φ s)))
    (l : Λ) (hl : algebraMap Λ R l * s * T.det ∈ Ideal.span (Set.range f)) : l = 0 := by
  classical
  choose C hC using fun i => (Ideal.mem_span_range_iff_exists_fun).mp (hu i)
  let Cm : Matrix n n R := Matrix.of fun i j => C i j
  let g : n → R := fun i => u * y i ^ (N + 1)
  let 𝔞 : Ideal R := Ideal.span (Set.range g)
  have hCf : Cm *ᵥ f = g := by
    funext i
    simp only [mulVec, dotProduct, Cm, Matrix.of_apply, g]
    exact hC i
  let S : Matrix n n R := Cm * T
  let D : Matrix n n R := Matrix.diagonal fun i => u * y i ^ N
  have hSy : S *ᵥ y = g := by
    simp only [S, ← mulVec_mulVec, hT, hCf]
  have hDy : ∀ k, D k ⬝ᵥ y = g k := by
    intro k
    simp only [D, g, dotProduct, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    ring
  have hgmem : ∀ k, g k ∈ 𝔞 := fun k => Ideal.subset_span ⟨k, rfl⟩
  have hSD : ∀ k, S k - D k ∈ koszulSubmodule y := by
    intro k
    apply hkos
    have : S k ⬝ᵥ y = g k := congrFun hSy k
    rw [sub_dotProduct, this, hDy k, sub_self]
  have hind : S.det - D.det ∈ 𝔞 :=
    det_sub_det_mem S D y 𝔞 (fun k => (hDy k) ▸ hgmem k) hSD
  -- `det C · f_j ∈ 𝔞`
  have hadj : ∀ j, Cm.det * f j ∈ 𝔞 := by
    intro j
    have h := congrFun (congrArg (fun v => Cm.adjugate *ᵥ v) hCf) j
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply,
      smul_eq_mul] at h
    rw [h]
    simp only [mulVec, dotProduct]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hgmem k)
  have hspan : ∀ x ∈ Ideal.span (Set.range f), Cm.det * x ∈ 𝔞 := by
    intro x hx
    obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hx
    rw [Finset.mul_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [mul_left_comm]
    exact Ideal.mul_mem_left _ _ (hadj j)
  have hS : algebraMap Λ R l * s * S.det ∈ 𝔞 := by
    have := hspan _ hl
    have e : algebraMap Λ R l * s * S.det = Cm.det * (algebraMap Λ R l * s * T.det) := by
      simp only [S, det_mul]; ring
    rw [e]; exact this
  have hDmem : algebraMap Λ R l * s * D.det ∈ 𝔞 := by
    have e : algebraMap Λ R l * s * D.det =
        algebraMap Λ R l * s * S.det - algebraMap Λ R l * s * (S.det - D.det) := by ring
    rw [e]
    exact sub_mem hS (Ideal.mul_mem_left _ _ hind)
  -- apply `Φ`
  have hΦ𝔞 : ∀ x ∈ 𝔞, Φ x ∈ Ideal.span (Set.range fun i : n =>
      (MvPolynomial.X i : MvPolynomial n Λ) ^ (N + 1)) := by
    intro x hx
    obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hx
    rw [map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_mul, map_mul, map_pow, hΦ i]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
  have h0 := coeff_eq_zero_of_mem_span_X_pow N (hΦ𝔞 _ hDmem)
  have hDdet : Φ (algebraMap Λ R l * s * D.det) =
      (MvPolynomial.C l * Φ s * Φ u ^ Fintype.card n) *
        ∏ i, (MvPolynomial.X i : MvPolynomial n Λ) ^ N := by
    simp only [D, det_diagonal, map_mul, map_prod, map_pow, hΦ, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  rw [hDdet, coeff_constExp_mul_prod, map_mul, map_mul, map_pow,
    MvPolynomial.constantCoeff_C] at h0
  have hunit : IsUnit (MvPolynomial.constantCoeff (Φ s) *
      MvPolynomial.constantCoeff (Φ u) ^ Fintype.card n) := hΦs.mul (hΦu.pow _)
  have : l * (MvPolynomial.constantCoeff (Φ s) *
      MvPolynomial.constantCoeff (Φ u) ^ Fintype.card n) = 0 := by
    rw [← h0]; ring
  exact (hunit.mul_left_eq_zero).mp this

end Socle

end ArithCoh.Faltings.ResidueDuality
