module

public import RequestProject.Geometry.P1Cohomology

/-!
# The explicit Serre residue pairing on `ℙ¹_R` and perfect relative duality (G5, G6)

**The pairing.**  A global section `s = (f e₀, g e∞)` of `O(n)` and a Čech `1`-cochain `η e₀'` of
`O(-n-2) ⊗ M` multiply to the `1`-cochain `f·η` of `O(-2) ⊗ M` (frames multiply:
`e₀^{(n)} e₀^{(-n-2)} = e₀^{(-2)}`), and `O(-2) ≅ ω_{ℙ¹/R}` by `e₀ ↦ dx`
(`RequestProject/Geometry/P1Dualizing.lean`).  The pairing is the residue at `x = 0` of the
differential `f(x) η(x) dx`, i.e. the coefficient of `x⁻¹` in `f·η`:

  `⟨s, η⟩ = Res_{x=0} (f η dx) = Σ_i f_i η_{-1-i}`.

For `M = R`, `resPairC_eq_residue` proves that this *is* the coefficient of `T⁻¹` in the product
`toLaurent f * η` computed in the actual ring `R[T;T⁻¹]`.

We prove: bilinearity (by construction), independence of the Čech representative
(`serrePairing` is defined on `H¹ = coker δ`), the explicit basis pairing
`⟨x^i, [x^{-1-j}]⟩ = δ_{ij}` (`serrePairing_basis`: with these orderings the Gram matrix is the
**identity**; ordering the `H¹` basis as `x^{-n-1}, …, x⁻¹` makes it the anti-diagonal identity),
left and right nondegeneracy, and the induced linear equivalences, for every integer `n` and every
coefficient module `M`:

* **(G6)** `serreDualityH1 : H¹(O(-n-2) ⊗ M) ≃ₗ[R] Hom_R(H⁰(O(n)), M)`;
* **(complementary)** `serreDualityH0 : H⁰(O(-n-2) ⊗ M) ≃ₗ[R] Hom_R(H¹(O(n)), M)`.

No theorem named "Serre duality" is invoked: the equivalences are proved from the coefficient
computations of `P1Cohomology.lean`.
-/

@[expose] public section

noncomputable section

namespace ArithCoh.P1Cech

open ArithCoh.P1

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-! ### Chain-level residue pairings -/

/-- Chain-level residue pairing `M`-valued on the right: `(f, η) ↦ Res_{x=0}(f η dx) =
Σ_i f_i • η_{-1-i}`, for `f ∈ R[x]`, `η ∈ M[x,x⁻¹]`. -/
def resPairC : (ℕ →₀ R) →ₗ[R] (ℤ →₀ M) →ₗ[R] M :=
  Finsupp.lsum R (fun i : ℕ => LinearMap.toSpanSingleton R _ (Finsupp.lapply (-1 - (i : ℤ))))

/-- Chain-level residue pairing `M`-valued on the left: `(f, η) ↦ Σ_i η_{-1-i} • f_i`, for
`f ∈ M[x]`, `η ∈ R[x,x⁻¹]`. -/
def resPairC' : (ℕ →₀ M) →ₗ[R] (ℤ →₀ R) →ₗ[R] M :=
  Finsupp.lsum R (fun i : ℕ => LinearMap.smulRightₗ (Finsupp.lapply (-1 - (i : ℤ))))

variable {R M}

lemma resPairC_apply (f : ℕ →₀ R) (η : ℤ →₀ M) :
    resPairC R M f η = f.sum (fun i r => r • η (-1 - (i : ℤ))) := by
  simp [resPairC, Finsupp.lsum_apply, Finsupp.sum, LinearMap.sum_apply]

lemma resPairC'_apply (f : ℕ →₀ M) (η : ℤ →₀ R) :
    resPairC' R M f η = f.sum (fun i m => η (-1 - (i : ℤ)) • m) := by
  simp [resPairC', Finsupp.lsum_apply, Finsupp.sum, LinearMap.sum_apply]

lemma resPairC_single_left (i : ℕ) (r : R) (η : ℤ →₀ M) :
    resPairC R M (Finsupp.single i r) η = r • η (-1 - (i : ℤ)) := by
  simp [resPairC]

lemma resPairC'_single_left (i : ℕ) (m : M) (η : ℤ →₀ R) :
    resPairC' R M (Finsupp.single i m) η = η (-1 - (i : ℤ)) • m := by
  simp [resPairC']

/-- **The pairing is the residue of the product in the actual ring `R[T;T⁻¹]`.**  For a
polynomial `p ∈ R[x]` and a Laurent polynomial `η ∈ R[T;T⁻¹]`, `resPairC p η` is the coefficient
of `T⁻¹` in `p(T) · η`, i.e. `Res_{T=0} (p η dT)`. -/
theorem resPairC_eq_residue (p : Polynomial R) (η : LaurentPolynomial R) :
    resPairC R R p.toFinsupp η = (Polynomial.toLaurent p * η) (-1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.toFinsupp_add, map_add, LinearMap.add_apply, hp, hq, map_add, add_mul]
    rfl
  | monomial i r =>
    rw [Polynomial.toFinsupp_monomial, resPairC_single_left, Polynomial.toLaurent_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.single_mul_apply, smul_eq_mul]
    congr 2
    ring

/-- Finite-sum form of the pairing for `f` of degree `< a`. -/
lemma resPairC_eq_sum {a : ℕ} (f : ℕ →₀ R) (hf : ∀ j, a ≤ j → f j = 0) (η : ℤ →₀ M) :
    resPairC R M f η = ∑ i : Fin a, f i • η (-1 - (i : ℕ)) := by
  rw [resPairC_apply, Finsupp.sum_of_support_subset f (s := Finset.range a)]
  · rw [Finset.sum_range (fun i => f i • η (-1 - (i : ℤ)))]
  · intro j hj
    rw [Finset.mem_range]
    by_contra h
    exact (Finsupp.mem_support_iff.1 hj) (hf j (by omega))
  · intro i _; simp

lemma resPairC'_eq_sum {a : ℕ} (f : ℕ →₀ M) (hf : ∀ j, a ≤ j → f j = 0) (η : ℤ →₀ R) :
    resPairC' R M f η = ∑ i : Fin a, η (-1 - (i : ℕ)) • f i := by
  rw [resPairC'_apply, Finsupp.sum_of_support_subset f (s := Finset.range a)]
  · rw [Finset.sum_range (fun i => η (-1 - (i : ℤ)) • f i)]
  · intro j hj
    rw [Finset.mem_range]
    by_contra h
    exact (Finsupp.mem_support_iff.1 hj) (hf j (by omega))
  · intro i _; simp

/-- Global sections of `O(n)` have `f_j = 0` for `j ≥ (n+1)₊`. -/
lemma H0_fst_eq_zero' {n : ℤ} (s : H0 R M n) (j : ℕ) (hj : h0rank n ≤ j) : (s : C0 M).1 j = 0 :=
  H0_fst_eq_zero s.2 (by have := (lt_h0rank_iff n j).not.1 (by omega); omega)

/-! ### The pairing on Čech cohomology -/

variable (R M)

/-- **(G5) The Serre residue pairing** `H⁰(O(n)) × H¹(O(-n-2) ⊗ M) → M`,
`⟨(f e₀, g e∞), [η]⟩ = Res_{x=0}(f η dx)`.  It is well defined on Čech classes: if `η` is a
coboundary then its coefficients `η_k`, `-n-2 < k < 0`, vanish, while `f_i = 0` for `i > n`. -/
def serrePairing (n : ℤ) : H0 R R n →ₗ[R] H1 R M (-n - 2) →ₗ[R] M :=
  ((LinearMap.range (cechD R M (-n - 2))).liftQ
      ((resPairC R M ∘ₗ LinearMap.fst R _ _ ∘ₗ (H0 R R n).subtype).flip) (by
    intro η hη
    rw [mem_range_cechD_iff] at hη
    rw [LinearMap.mem_ker]
    ext s
    simp only [LinearMap.flip_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, LinearMap.fst_apply, LinearMap.zero_apply]
    rw [resPairC_apply]
    apply Finset.sum_eq_zero
    intro i _
    dsimp only
    by_cases hi : (i : ℤ) ≤ n
    · rw [hη _ (by omega) (by omega), smul_zero]
    · rw [H0_fst_eq_zero s.2 (by omega), zero_smul])).flip

/-- The complementary residue pairing `H⁰(O(-n-2) ⊗ M) × H¹(O(n)) → M`. -/
def serrePairing' (n : ℤ) : H0 R M (-n - 2) →ₗ[R] H1 R R n →ₗ[R] M :=
  ((LinearMap.range (cechD R R n)).liftQ
      ((resPairC' R M ∘ₗ LinearMap.fst R _ _ ∘ₗ (H0 R M (-n - 2)).subtype).flip) (by
    intro η hη
    rw [mem_range_cechD_iff] at hη
    rw [LinearMap.mem_ker]
    ext s
    simp only [LinearMap.flip_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, LinearMap.fst_apply, LinearMap.zero_apply]
    rw [resPairC'_apply]
    apply Finset.sum_eq_zero
    intro i _
    dsimp only
    by_cases hi : (i : ℤ) ≤ -n - 2
    · rw [hη _ (by omega) (by omega), zero_smul]
    · rw [H0_fst_eq_zero s.2 (by omega), smul_zero])).flip

variable {R M}

/-- Independence of the Čech representative: the pairing is computed on any representative. -/
@[simp] lemma serrePairing_mk (n : ℤ) (s : H0 R R n) (η : C1 M) :
    serrePairing R M n s (Submodule.Quotient.mk η) = resPairC R M (s : C0 R).1 η := rfl

@[simp] lemma serrePairing'_mk (n : ℤ) (s : H0 R M (-n - 2)) (η : C1 R) :
    serrePairing' R M n s (Submodule.Quotient.mk η) = resPairC' R M (s : C0 M).1 η := rfl

/-- Pairing a global section with the class of a monomial `m x^{-1-i}` extracts `f_i • m`. -/
lemma serrePairing_mk_single (n : ℤ) (s : H0 R R n) (i : ℕ) (m : M) :
    serrePairing R M n s (Submodule.Quotient.mk (Finsupp.single (-1 - (i : ℤ)) m)) =
      (s : C0 R).1 i • m := by
  rw [serrePairing_mk, resPairC_apply, Finsupp.sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Finsupp.single_apply, if_neg (by omega), smul_zero]
  · intro hi
    rw [Finsupp.notMem_support_iff.1 hi, zero_smul]

/-- **Explicit basis pairing.**  `⟨x^i, [x^{-1-j}]⟩ = δ_{ij}`: with the monomial bases the Gram
matrix of the residue pairing is the identity. -/
theorem serrePairing_basis (n : ℤ) (i : Fin (h0rank n)) (j : Fin (h1rank (-n - 2))) :
    serrePairing R R n (h0Basis R n i) (h1Basis R (-n - 2) j) =
      if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  rw [h1Basis_apply, serrePairing_mk_single, h0Basis_apply, smul_eq_mul, mul_one,
    Finsupp.single_apply]

/-! ### Perfectness -/

/-- A pairing which, in coordinates `H ≃ R^a`, `K ≃ M^a`, is the standard pairing
`Σ_i h_i • k_i`, induces an isomorphism `K ≃ Hom_R(H, M)`. -/
theorem bijective_of_coord_pairing {a : ℕ} {H K : Type*} [AddCommGroup H] [Module R H]
    [AddCommGroup K] [Module R K] (eH : H ≃ₗ[R] (Fin a → R)) (eK : K ≃ₗ[R] (Fin a → M))
    (P : K →ₗ[R] H →ₗ[R] M) (hP : ∀ k h, P k h = ∑ i, eH h i • eK k i) :
    Function.Bijective P := by
  classical
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro k hk
    rw [LinearMap.mem_ker] at hk
    have : eK k = 0 := by
      funext i
      have h1 := congrArg (fun φ => φ (eH.symm (Pi.single i 1))) hk
      simp only [hP, LinearEquiv.apply_symm_apply, LinearMap.zero_apply] at h1
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
        (by simp)] at h1
      simpa using h1
    rw [Submodule.mem_bot]
    exact eK.map_eq_zero_iff.1 this
  · intro φ
    refine ⟨eK.symm (fun i => φ (eH.symm (Pi.single i 1))), ?_⟩
    ext h
    rw [hP]
    simp only [LinearEquiv.apply_symm_apply]
    conv_rhs => rw [← eH.symm_apply_apply h, pi_eq_sum_univ (eH h)]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e : (fun j => if i = j then (1 : R) else 0) = Pi.single i 1 :=
      funext fun j => by simp [Pi.single_apply, eq_comm]
    rw [e]

lemma h1rank_neg_sub_two (n : ℤ) : h1rank (-n - 2) = h0rank n := by
  unfold h1rank h0rank; congr 1; ring

lemma h0rank_neg_sub_two (n : ℤ) : h0rank (-n - 2) = h1rank n := by
  unfold h1rank h0rank; congr 1; ring

variable (R M)

/-- **Left nondegeneracy.**  If `⟨s, η⟩ = 0` for all `η ∈ H¹(O(-n-2))`, then `s = 0`. -/
theorem serrePairing_left_nondegenerate (n : ℤ) (s : H0 R R n)
    (hs : ∀ η : H1 R R (-n - 2), serrePairing R R n s η = 0) : s = 0 := by
  apply h0Coord_injective (M := R) n
  rw [map_zero]
  funext i
  have := hs (Submodule.Quotient.mk (Finsupp.single (-1 - ((i : ℕ) : ℤ)) 1))
  rw [serrePairing_mk_single, smul_eq_mul, mul_one] at this
  exact this

/-- **Right nondegeneracy.**  If `⟨s, η⟩ = 0` for all global sections `s` of `O(n)`, then the
class `η ∈ H¹(O(-n-2) ⊗ M)` is zero. -/
theorem serrePairing_right_nondegenerate (n : ℤ) (η : H1 R M (-n - 2))
    (hη : ∀ s : H0 R R n, serrePairing R M n s η = 0) : η = 0 := by
  induction η using Submodule.Quotient.induction_on with
  | _ η =>
  rw [← (h1Equiv R M (-n - 2)).map_eq_zero_iff, h1Equiv_mk]
  funext j
  have hj : (j : ℕ) < h0rank n := h1rank_neg_sub_two n ▸ j.2
  have := hη (h0Basis R n ⟨j, hj⟩)
  rw [serrePairing_mk, h0Basis_apply, resPairC_single_left, one_smul] at this
  exact this

/-- The coordinate form of `serrePairing`. -/
lemma serrePairing_coord (n : ℤ) (s : H0 R R n) (η : H1 R M (-n - 2)) :
    serrePairing R M n s η = ∑ i : Fin (h0rank n), h0Equiv R R n s i •
      ((h1Equiv R M (-n - 2)).trans
        (LinearEquiv.funCongrLeft R M (finCongr (h1rank_neg_sub_two n).symm))) η i := by
  induction η using Submodule.Quotient.induction_on with
  | _ η =>
  rw [serrePairing_mk, resPairC_eq_sum (a := h0rank n) _ (H0_fst_eq_zero' s)]
  rfl

/-- **(G6) Relative genus-zero Serre duality on `ℙ¹_R` (explicit model).**  For every integer
`n`, every commutative ring `R` and every `R`-module `M`, the residue pairing induces

  `H¹(ℙ¹_R, O(-n-2) ⊗ M) ≃ₗ[R] Hom_R(H⁰(ℙ¹_R, O(n)), M)`,   `[η] ↦ (s ↦ Res(s η dx))`.

For `M = R` this is `H¹(O(-n-2)) ≃ H⁰(O(n))^∨`. -/
def serreDualityH1 (n : ℤ) : H1 R M (-n - 2) ≃ₗ[R] (H0 R R n →ₗ[R] M) :=
  LinearEquiv.ofBijective (serrePairing R M n).flip
    (bijective_of_coord_pairing (h0Equiv R R n) _ _ (fun η s => serrePairing_coord R M n s η))

@[simp] lemma serreDualityH1_apply (n : ℤ) (η : H1 R M (-n - 2)) (s : H0 R R n) :
    serreDualityH1 R M n η s = serrePairing R M n s η := rfl

/-- The coordinate form of `serrePairing'`. -/
lemma serrePairing'_coord (n : ℤ) (s : H0 R M (-n - 2)) (η : H1 R R n) :
    serrePairing' R M n s η = ∑ i : Fin (h1rank n), h1Equiv R R n η i •
      ((h0Equiv R M (-n - 2)).trans
        (LinearEquiv.funCongrLeft R M (finCongr (h0rank_neg_sub_two n).symm))) s i := by
  induction η using Submodule.Quotient.induction_on with
  | _ η =>
  have hs : ∀ j, h1rank n ≤ j → (s : C0 M).1 j = 0 := fun j hj =>
    H0_fst_eq_zero' s j (by rw [h0rank_neg_sub_two]; exact hj)
  rw [serrePairing'_mk, resPairC'_eq_sum (a := h1rank n) _ hs]
  rfl

/-- **Complementary Serre duality (explicit model).**  For every integer `n`,

  `H⁰(ℙ¹_R, O(-n-2) ⊗ M) ≃ₗ[R] Hom_R(H¹(ℙ¹_R, O(n)), M)`,   `s ↦ ([η] ↦ Res(s η dx))`. -/
def serreDualityH0 (n : ℤ) : H0 R M (-n - 2) ≃ₗ[R] (H1 R R n →ₗ[R] M) :=
  LinearEquiv.ofBijective (serrePairing' R M n)
    (bijective_of_coord_pairing (h1Equiv R R n) _ _ (fun s η => serrePairing'_coord R M n s η))

@[simp] lemma serreDualityH0_apply (n : ℤ) (s : H0 R M (-n - 2)) (η : H1 R R n) :
    serreDualityH0 R M n s η = serrePairing' R M n s η := rfl

/-- **(G6) Perfectness, as a statement.**  The residue pairing induces a bijection
`H¹(ℙ¹_R, O(-n-2) ⊗ M) → Hom_R(H⁰(ℙ¹_R, O(n)), M)`, `[η] ↦ (s ↦ Res(s η dx))`. -/
theorem serrePairing_flip_bijective (n : ℤ) : Function.Bijective (serrePairing R M n).flip :=
  (serreDualityH1 R M n).bijective

/-- **Complementary perfectness.**  The residue pairing induces a bijection
`H⁰(ℙ¹_R, O(-n-2) ⊗ M) → Hom_R(H¹(ℙ¹_R, O(n)), M)`. -/
theorem serrePairing'_bijective (n : ℤ) : Function.Bijective (serrePairing' R M n) :=
  (serreDualityH0 R M n).bijective

end ArithCoh.P1Cech
