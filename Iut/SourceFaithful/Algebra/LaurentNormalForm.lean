
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Laurent normal form for `R[x,y]/(xy - Q)` (polynomial level)

Isolated kernel (namespace `GateAKernels.LaurentNormalForm`). For any commutative ring `R` and
any `Q : R`:

* `nfEquiv`: `R[x,y]/(xy - Q)` is free with basis `{xⁿ}_{n ≥ 0} ∪ {yᵐ}_{m ≥ 1}`; inverse
  given by `coord` (`x^i y^j ↦ Q^min(i,j)` at index `i - j`); `nf_injective_mod` (uniqueness);
  `coord_map` (naturality in `R`).
* `toLaurent`: `x ↦ T`, `y ↦ Q T⁻¹`; `toLaurent_coeff_eq_sum` (coefficient `n` is
  `Σ_{i-j=n} c_{ij} Q^j`), `toLaurent_apply_eq` (coefficient `n` is `Q^max(0,-n)·coord_n`),
  `ker_toLaurent` (kernel `= (xy - Q)` when `Q` is a nonzerodivisor).
-/



namespace GateAKernels.LaurentNormalForm

open MvPolynomial

variable {R : Type*} [CommRing R] (Q : R)

/-- The relation `x*y - Q` in `R[x,y]` (`x = X 0`, `y = X 1`). -/
noncomputable def rel : MvPolynomial (Fin 2) R := X 0 * X 1 - C Q

/-- The ideal `(x*y - Q)`. -/
noncomputable def relIdeal : Ideal (MvPolynomial (Fin 2) R) := Ideal.span {rel Q}

/-- Normal-form monomials: `x^n` for `n ≥ 0`, `y^m` for `n = -m < 0`. -/
noncomputable def mono (n : ℤ) : MvPolynomial (Fin 2) R :=
  if 0 ≤ n then X 0 ^ n.toNat else X 1 ^ (-n).toNat

/-- Normal-form coordinates of the monomial `x^i y^j`: `Q^min(i,j)` at index `i - j`. -/
noncomputable def coordMono (s : Fin 2 →₀ ℕ) : ℤ →₀ R :=
  Finsupp.single ((s 0 : ℤ) - s 1) (Q ^ min (s 0) (s 1))

/-- The normal-form coordinate map `R[x,y] → (ℤ →₀ R)`. -/
noncomputable def coord : MvPolynomial (Fin 2) R →ₗ[R] (ℤ →₀ R) :=
  (basisMonomials (Fin 2) R).constr R (coordMono Q)

/-- The normal-form reconstruction `(ℤ →₀ R) → R[x,y]`, `a ↦ Σ aₙ xⁿ + Σ a₋ₘ yᵐ`. -/
noncomputable def nf : (ℤ →₀ R) →ₗ[R] MvPolynomial (Fin 2) R :=
  Finsupp.linearCombination R mono

theorem coord_monomial (s : Fin 2 →₀ ℕ) (a : R) :
    coord Q (monomial s a) = a • coordMono Q s := by
  have : (monomial s a : MvPolynomial (Fin 2) R) = a • basisMonomials (Fin 2) R s := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, coord, Module.Basis.constr_basis]

/-- `coord` kills every multiple of `x*y - Q` (valid for an arbitrary `Q`). -/
theorem coord_mul_rel (p : MvPolynomial (Fin 2) R) : coord Q (p * rel Q) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    have e : monomial s a * rel Q = monomial (s + Finsupp.single 0 1 + Finsupp.single 1 1) a
        - monomial s (a * Q) := by
      simp only [rel, mul_sub, X, monomial_mul, mul_one, add_assoc]
      rw [mul_comm (monomial s a), C_mul_monomial, mul_comm Q a]
    rw [e, map_sub, coord_monomial, coord_monomial, coordMono, coordMono]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    simp only [Fin.isValue, zero_ne_one, one_ne_zero, Finsupp.smul_single, smul_eq_mul]
    push_cast
    rw [show (s 0:ℤ) + 1 + 0 - ((s 1:ℤ) + 0 + 1) = s 0 - s 1 by ring, sub_eq_zero]
    congr 1
    simp only [Fin.isValue, add_zero, Nat.add_min_add_right]
    ring
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]

theorem coord_eq_zero_of_mem {p : MvPolynomial (Fin 2) R} (hp : p ∈ relIdeal Q) :
    coord Q p = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
  exact coord_mul_rel Q q

theorem coord_mono (n : ℤ) : coord Q (mono n : MvPolynomial (Fin 2) R) = Finsupp.single n 1 := by
  unfold mono
  split_ifs with h
  · rw [X_pow_eq_monomial, coord_monomial, coordMono, one_smul, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide), Nat.min_zero, pow_zero, Nat.cast_zero, sub_zero,
      Int.toNat_of_nonneg h]
  · rw [X_pow_eq_monomial, coord_monomial, coordMono, one_smul, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide), Nat.zero_min, pow_zero, Nat.cast_zero, zero_sub]
    congr 1
    omega

theorem coord_nf (a : ℤ →₀ R) : coord Q (nf a) = a := by
  have : coord Q ∘ₗ nf = LinearMap.id :=
    Finsupp.lhom_ext (fun n b => by
      rw [LinearMap.comp_apply, nf, Finsupp.linearCombination_single, map_smul, coord_mono,
        Finsupp.smul_single, smul_eq_mul, mul_one, LinearMap.id_apply])
  exact LinearMap.congr_fun this a

theorem mk_X_pow_mul_X_pow (i j : ℕ) :
    Ideal.Quotient.mk (relIdeal Q) (X 0 ^ i * X 1 ^ j) =
      Ideal.Quotient.mk (relIdeal Q) (C (Q ^ min i j) * mono ((i : ℤ) - j)) := by
  have hxy : Ideal.Quotient.mk (relIdeal Q) (X 0) * Ideal.Quotient.mk (relIdeal Q) (X 1) =
      Ideal.Quotient.mk (relIdeal Q) (C Q) := by
    rw [← map_mul, Ideal.Quotient.eq]; exact Ideal.subset_span rfl
  rcases le_total j i with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hm : (mono ((↑(j + k) : ℤ) - j) : MvPolynomial (Fin 2) R) = X 0 ^ k := by
      simp [mono]
    rw [hm, show min (j + k) j = j by omega]
    simp only [map_mul, map_pow, ← hxy]
    ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hm : (mono ((↑i : ℤ) - ↑(i + k)) : MvPolynomial (Fin 2) R) = X 1 ^ k := by
      simp only [mono]
      split_ifs with h0
      · have : k = 0 := by omega
        subst this; simp
      · congr; omega
    rw [hm, show min i (i + k) = i by omega]
    simp only [map_mul, map_pow, ← hxy]
    ring

theorem monomial_eq_X_pow (s : Fin 2 →₀ ℕ) (a : R) :
    (monomial s a : MvPolynomial (Fin 2) R) = C a * (X 0 ^ s 0 * X 1 ^ s 1) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]

/-- Every polynomial is congruent mod `(x*y - Q)` to its normal form. -/
theorem mk_nf_coord (p : MvPolynomial (Fin 2) R) :
    Ideal.Quotient.mk (relIdeal Q) (nf (coord Q p)) = Ideal.Quotient.mk (relIdeal Q) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [coord_monomial, coordMono, Finsupp.smul_single, nf, Finsupp.linearCombination_single,
      monomial_eq_X_pow, map_mul, mk_X_pow_mul_X_pow, ← map_mul, smul_eq_mul, smul_eq_C_mul,
      C_mul, mul_assoc]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, map_add]

theorem sub_nf_coord_mem (p : MvPolynomial (Fin 2) R) : p - nf (coord Q p) ∈ relIdeal Q := by
  rw [← Ideal.Quotient.eq, mk_nf_coord]

/-! ### The normal-form isomorphism (any `Q`) -/

/-- **Normal form, polynomial level (arbitrary `Q`).** `R[x,y]/(xy - Q)` is free over `R`
with basis `{xⁿ}_{n ≥ 0} ∪ {yᵐ}_{m ≥ 1}`: the map `a ↦ [Σ aₙ xⁿ + Σ a₋ₘ yᵐ]` is an
`R`-linear isomorphism `(ℤ →₀ R) ≃ R[x,y]/(xy - Q)`, with inverse induced by `coord`. -/
noncomputable def nfEquiv : (ℤ →₀ R) ≃ₗ[R] (MvPolynomial (Fin 2) R ⧸ relIdeal Q) :=
  LinearEquiv.ofBijective ((Ideal.Quotient.mkₐ R (relIdeal Q)).toLinearMap ∘ₗ nf) (by
    constructor
    · intro a b h
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk] at h
      have hm : nf a - nf b ∈ relIdeal Q := Ideal.Quotient.eq.1 h
      have := coord_eq_zero_of_mem Q hm
      rwa [map_sub, coord_nf, coord_nf, sub_eq_zero] at this
    · intro z
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨coord Q p, by simp [mk_nf_coord]⟩)

@[simp] theorem nfEquiv_apply (a : ℤ →₀ R) :
    nfEquiv Q a = Ideal.Quotient.mk (relIdeal Q) (nf a) := rfl

theorem nfEquiv_symm_mk (p : MvPolynomial (Fin 2) R) :
    (nfEquiv Q).symm (Ideal.Quotient.mk (relIdeal Q) p) = coord Q p := by
  rw [LinearEquiv.symm_apply_eq, nfEquiv_apply, mk_nf_coord]

/-- **Uniqueness of the normal form.** Two normal forms that agree modulo `(xy - Q)` have the
same coefficients. -/
theorem nf_injective_mod {a b : ℤ →₀ R} (h : nf a - nf b ∈ relIdeal Q) : a = b := by
  have := coord_eq_zero_of_mem Q h
  rwa [map_sub, coord_nf, coord_nf, sub_eq_zero] at this

/-- **Naturality in the coefficient ring** (used for the inverse system `R/Iᵏ`). -/
theorem coord_map {R' : Type*} [CommRing R'] (g : R →+* R') (p : MvPolynomial (Fin 2) R) :
    coord (g Q) (MvPolynomial.map g p) = Finsupp.mapRange g (map_zero g) (coord Q p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [map_monomial, coord_monomial, coord_monomial, coordMono, coordMono,
      Finsupp.smul_single, Finsupp.smul_single, Finsupp.mapRange_single, smul_eq_mul,
      smul_eq_mul, map_mul, map_pow]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, Finsupp.mapRange_add (map_add g)]

/-! ### The Laurent map `x ↦ T`, `y ↦ Q T⁻¹` -/

open LaurentPolynomial in
/-- The Laurent map `R[x,y] → R[T,T⁻¹]`, `x ↦ T`, `y ↦ Q·T⁻¹`. -/
noncomputable def toLaurent : MvPolynomial (Fin 2) R →ₐ[R] LaurentPolynomial R :=
  aeval (fun i => if i = 0 then T 1 else LaurentPolynomial.C Q * T (-1))

open LaurentPolynomial in
theorem toLaurent_rel : toLaurent Q (rel Q) = 0 := by
  simp only [toLaurent, rel, map_sub, map_mul, aeval_X, aeval_C, Fin.isValue, if_true,
    one_ne_zero, if_false]
  rw [← LaurentPolynomial.C_eq_algebraMap, mul_left_comm, ← T_add]
  norm_num

theorem relIdeal_le_ker : relIdeal Q ≤ RingHom.ker (toLaurent Q) := by
  rw [relIdeal, Ideal.span_le, Set.singleton_subset_iff]
  exact toLaurent_rel Q

open LaurentPolynomial in
/-- Image of a monomial: `x^i y^j ↦ Q^j · T^(i-j)`. -/
theorem toLaurent_monomial (s : Fin 2 →₀ ℕ) (c : R) :
    toLaurent Q (monomial s c) = AddMonoidAlgebra.single ((s 0 : ℤ) - s 1) (c * Q ^ s 1) := by
  rw [monomial_eq_X_pow]
  simp only [toLaurent, map_mul, map_pow, aeval_X, aeval_C, Fin.isValue, if_true,
    one_ne_zero, if_false]
  rw [← LaurentPolynomial.C_eq_algebraMap, mul_pow, T_pow, T_pow, ← map_pow,
    LaurentPolynomial.single_eq_C_mul_T, map_mul]
  have : ((s 0 : ℤ) - s 1) = (s 0 : ℕ) * 1 + (s 1 : ℕ) * (-1) := by ring
  rw [this, T_add]
  ring

/-- **Explicit Laurent coefficient formula (polynomial level).** The `n`-th coefficient of the
image of `Σ c_{ij} xⁱ yʲ` is `Σ_{i - j = n} c_{ij} Qʲ`, i.e. `Σ_{j ≥ max(0,-n)} c_{n+j,j} Qʲ`. -/
theorem toLaurent_coeff_eq_sum (p : MvPolynomial (Fin 2) R) (n : ℤ) :
    (toLaurent Q p).coeff n =
      ∑ s ∈ p.support.filter (fun s => (s 0 : ℤ) - s 1 = n), coeff s p * Q ^ s 1 := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [Finset.sum_filter]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [toLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem toLaurent_mono (n : ℤ) :
    toLaurent Q (mono n) = AddMonoidAlgebra.single n (Q ^ (-n).toNat) := by
  unfold mono
  split_ifs with h
  · rw [X_pow_eq_monomial, toLaurent_monomial]
    have e0 : (Finsupp.single (0 : Fin 2) n.toNat) 0 = n.toNat := Finsupp.single_eq_same
    have e1 : (Finsupp.single (0 : Fin 2) n.toNat) 1 = 0 := Finsupp.single_eq_of_ne (by decide)
    rw [e0, e1, Nat.cast_zero, sub_zero, Int.toNat_of_nonneg h, pow_zero, one_mul,
      show (-n).toNat = 0 by omega, pow_zero]
  · rw [X_pow_eq_monomial, toLaurent_monomial]
    have e0 : (Finsupp.single (1 : Fin 2) (-n).toNat) 0 = 0 := Finsupp.single_eq_of_ne (by decide)
    have e1 : (Finsupp.single (1 : Fin 2) (-n).toNat) 1 = (-n).toNat := Finsupp.single_eq_same
    rw [e0, e1, Nat.cast_zero, zero_sub, one_mul, show -(((-n).toNat : ℕ) : ℤ) = n by omega]

/-- The Laurent image of a normal form: coefficient `n` is `Q^max(0,-n) · aₙ`
(negative coefficients are `Qᵐ · a₋ₘ`, i.e. `a₋ₘ = (Laurent coefficient)/Qᵐ`). -/
theorem toLaurent_nf_apply (a : ℤ →₀ R) (n : ℤ) :
    (toLaurent Q (nf a)).coeff n = Q ^ (-n).toNat * a n := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, Finsupp.add_apply, mul_add]
  | single m b =>
    rw [nf, Finsupp.linearCombination_single, map_smul, toLaurent_mono,
      AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single]
    rw [Finsupp.smul_single, Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs with h1
    · subst h1; ring
    · rw [mul_zero]

/-- The Laurent coefficients factor through the normal-form coordinates:
`(Laurent coeff)ₙ = Q^max(0,-n) · (coord p)ₙ`. -/
theorem toLaurent_apply_eq (p : MvPolynomial (Fin 2) R) (n : ℤ) :
    (toLaurent Q p).coeff n = Q ^ (-n).toNat * coord Q p n := by
  have h : toLaurent Q p = toLaurent Q (nf (coord Q p)) := by
    have := relIdeal_le_ker Q (sub_nf_coord_mem Q p)
    rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at this
  rw [h, toLaurent_nf_apply]

/-- **Kernel of the Laurent map.** If `Q` is a nonzerodivisor, the kernel of
`x ↦ T`, `y ↦ Q T⁻¹` is exactly `(xy - Q)`. -/
theorem ker_toLaurent (hQ : Q ∈ nonZeroDivisors R) :
    RingHom.ker (toLaurent Q) = relIdeal Q := by
  refine le_antisymm (fun p hp => ?_) (relIdeal_le_ker Q)
  have hc : coord Q p = 0 := by
    ext n
    have h0 : Q ^ (-n).toNat * coord Q p n = 0 := by
      rw [← toLaurent_apply_eq, show toLaurent Q p = 0 from hp]; rfl
    exact (mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hQ _)).1 h0
  have := sub_nf_coord_mem Q p
  rwa [hc, map_zero, sub_zero] at this

/-- The induced map on `R[x,y]/(xy-Q)` is injective when `Q` is a nonzerodivisor. -/
theorem toLaurent_quot_injective (hQ : Q ∈ nonZeroDivisors R) :
    Function.Injective (Ideal.Quotient.lift (relIdeal Q) (toLaurent Q).toRingHom
      (fun _ hp => relIdeal_le_ker Q hp)) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.Quotient.lift_mk] at hz
  rw [Ideal.Quotient.eq_zero_iff_mem, ← ker_toLaurent Q hQ]
  exact hz

end GateAKernels.LaurentNormalForm

-- Local pinned-toolchain declaration audits.
#print axioms GateAKernels.LaurentNormalForm.rel
#print axioms GateAKernels.LaurentNormalForm.relIdeal
#print axioms GateAKernels.LaurentNormalForm.mono
#print axioms GateAKernels.LaurentNormalForm.coordMono
#print axioms GateAKernels.LaurentNormalForm.coord
#print axioms GateAKernels.LaurentNormalForm.nf
#print axioms GateAKernels.LaurentNormalForm.coord_monomial
#print axioms GateAKernels.LaurentNormalForm.coord_mul_rel
#print axioms GateAKernels.LaurentNormalForm.coord_eq_zero_of_mem
#print axioms GateAKernels.LaurentNormalForm.coord_mono
#print axioms GateAKernels.LaurentNormalForm.coord_nf
#print axioms GateAKernels.LaurentNormalForm.mk_X_pow_mul_X_pow
#print axioms GateAKernels.LaurentNormalForm.monomial_eq_X_pow
#print axioms GateAKernels.LaurentNormalForm.mk_nf_coord
#print axioms GateAKernels.LaurentNormalForm.sub_nf_coord_mem
#print axioms GateAKernels.LaurentNormalForm.nfEquiv
#print axioms GateAKernels.LaurentNormalForm.nfEquiv_apply
#print axioms GateAKernels.LaurentNormalForm.nfEquiv_symm_mk
#print axioms GateAKernels.LaurentNormalForm.nf_injective_mod
#print axioms GateAKernels.LaurentNormalForm.coord_map
#print axioms GateAKernels.LaurentNormalForm.toLaurent
#print axioms GateAKernels.LaurentNormalForm.toLaurent_rel
#print axioms GateAKernels.LaurentNormalForm.relIdeal_le_ker
#print axioms GateAKernels.LaurentNormalForm.toLaurent_monomial
#print axioms GateAKernels.LaurentNormalForm.toLaurent_coeff_eq_sum
#print axioms GateAKernels.LaurentNormalForm.toLaurent_mono
#print axioms GateAKernels.LaurentNormalForm.toLaurent_nf_apply
#print axioms GateAKernels.LaurentNormalForm.toLaurent_apply_eq
#print axioms GateAKernels.LaurentNormalForm.ker_toLaurent
#print axioms GateAKernels.LaurentNormalForm.toLaurent_quot_injective
