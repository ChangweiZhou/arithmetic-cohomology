module

public import RequestProject.Jorgenson.ForwardSphereSpinGeometric
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Multiplicity of the spin eigenvalue `(k+1)²` on `S = O(-1)` over `P¹`

`E_k = span_ℂ {Φ_{k,a} | a ∈ ℂ}` (coherent sections, `Lop_Phi`).

* `PhiPoly k ∈ R2[a]`: `Φ_{k,a}` as a polynomial of degree `≤ 2k+1` in the parameter;
  `cf k j` its coefficients, `Phi_eq_sum`: `Φ_{k,a} = Σ_j a^j c_j`.
* `cf_eq`: explicit binomial expansion; `Eu_cf`: `c_j` has weight `k - j` for the rotation
  generator `Eu = Z∂_Z − Z̄∂_{Z̄}`; `cf_ne_zero`.
* `cf_mem_E` (separating functional + `Polynomial.funext`), `E_eq_span_cfam`,
  `cfam_linearIndependent` (eigenvectors of `Eu` with distinct eigenvalues).
* `E_le_eigenspace`: `E_k ⊆ ker(Lop (k+1) − (k+1)²)`; `finrank_E`: `dim E_k = 2(k+1)`.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace ArithCoh.Jorgenson.ForwardSphere.SpinMult

open SpinGeometric

/-- `Lop n` as a `ℂ`-linear endomorphism of `R2`. -/
def LopL (n : ℕ) : Module.End ℂ R2 where
  toFun := Lop n
  map_add' P Q := by
    simp only [Lop, Q1, map_add, map_sub, Derivation.leibniz, smul_eq_mul]; ring
  map_smul' c P := by
    simp only [Lop, Q1, smul_eq_C_mul, RingHom.id_apply, map_sub, Derivation.leibniz,
      pderiv_C, smul_eq_mul]
    simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero]; ring

theorem LopL_apply (n : ℕ) (P : R2) : LopL n P = Lop n P := rfl

/-- The weight operator `Z ∂_Z − Z̄ ∂_{Z̄}` (generator of the rotations `z ↦ e^{iθ} z`). -/
def Eu : Derivation ℂ R2 R2 := (X 0 : R2) • pderiv 0 - (X 1 : R2) • pderiv 1

theorem Eu_apply (P : R2) : Eu P = X 0 * pderiv 0 P - X 1 * pderiv 1 P := by
  simp [Eu, smul_eq_mul]

theorem Eu_wt : Eu wt = 0 := by
  simp [Eu_apply, wt, Derivation.leibniz, pderiv_X]; ring

set_option linter.unnecessarySeqFocus false in
theorem Eu_X0_pow_X1_pow (a b : ℕ) :
    Eu (X 0 ^ a * X 1 ^ b) = (((a : ℂ) - b) • (X 0 ^ a * X 1 ^ b : R2)) := by
  simp only [Eu_apply, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply,
      smul_eq_mul, nsmul_eq_mul, smul_eq_C_mul]
  rcases a with _ | a <;> rcases b with _ | b <;> simp <;> ring_nf <;> simp

/-- The coherent family as a polynomial in the parameter `a`. -/
def PhiPoly (k : ℕ) : Polynomial R2 :=
  (Polynomial.C (X 1) * Polynomial.X + 1) ^ (k + 1) * (Polynomial.X - Polynomial.C (X 0)) ^ k

theorem PhiPoly_eval (k : ℕ) (a : ℂ) : (PhiPoly k).eval (C a) = Phi k a := by
  simp only [PhiPoly, Phi, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  ring

theorem natDegree_PhiPoly (k : ℕ) : (PhiPoly k).natDegree ≤ 2 * k + 1 := by
  unfold PhiPoly
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (Polynomial.C (X 1 : R2) * Polynomial.X + 1).natDegree ≤ 1 := by
    compute_degree
  have h2 : (Polynomial.X - Polynomial.C (X 0 : R2)).natDegree ≤ 1 := by
    compute_degree
  have := Polynomial.natDegree_pow_le_of_le (k + 1) h1
  have := Polynomial.natDegree_pow_le_of_le k h2
  omega

/-- The coefficients `c_j` of `Φ_{k,a}` in the parameter `a`. -/
def cf (k j : ℕ) : R2 := (PhiPoly k).coeff j

theorem Phi_eq_sum (k : ℕ) (a : ℂ) :
    Phi k a = ∑ j ∈ Finset.range (2 * k + 2), a ^ j • cf k j := by
  rw [← PhiPoly_eval, (PhiPoly k).as_sum_range' (2 * k + 2) (by have := natDegree_PhiPoly k; omega)]
  simp [Polynomial.eval_finset_sum, cf, smul_eq_C_mul, mul_comm]


theorem coeff_C_mul_X_add_one_pow (r : R2) (n p : ℕ) :
    ((Polynomial.C r * Polynomial.X + 1) ^ n).coeff p = r ^ p * (n.choose p : R2) := by
  rw [add_pow, Polynomial.finset_sum_coeff]
  simp only [one_pow, mul_one, mul_pow, ← Polynomial.C_pow]
  have : ∀ m ∈ Finset.range (n + 1), (Polynomial.C (r ^ m) * Polynomial.X ^ m *
      ((n.choose m : ℕ) : Polynomial R2)).coeff p =
      if p = m then r ^ p * (n.choose p : R2) else 0 := by
    intro m _
    rw [← Polynomial.C_eq_natCast, mul_comm, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h <;> simp [h, mul_comm]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [Finset.mem_range, not_lt] at h
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem coeff_X_sub_C_pow' (s : R2) (n q : ℕ) :
    ((Polynomial.X - Polynomial.C s) ^ n).coeff q = (-s) ^ (n - q) * (n.choose q : R2) := by
  rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.coeff_X_add_C_pow]

theorem cf_eq (k j : ℕ) :
    cf k j = ∑ x ∈ Finset.antidiagonal j,
      (X 1 ^ x.1 * ((k + 1).choose x.1 : R2)) * ((-X 0) ^ (k - x.2) * (k.choose x.2 : R2)) := by
  simp only [cf, PhiPoly, Polynomial.coeff_mul, coeff_C_mul_X_add_one_pow, coeff_X_sub_C_pow']

theorem Eu_term (k p q : ℕ) :
    Eu ((X 1 ^ p * ((k + 1).choose p : R2)) * ((-X 0) ^ (k - q) * (k.choose q : R2))) =
      ((k : ℂ) - (p + q)) • ((X 1 ^ p * ((k + 1).choose p : R2)) *
        ((-X 0) ^ (k - q) * (k.choose q : R2))) := by
  by_cases hq : q ≤ k
  · have e : (X 1 ^ p * ((k + 1).choose p : R2)) * ((-X 0) ^ (k - q) * (k.choose q : R2)) =
        (((k + 1).choose p * k.choose q * (-1) ^ (k - q) : ℂ)) • (X 0 ^ (k - q) * X 1 ^ p) := by
      rw [smul_eq_C_mul, neg_pow]; simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    rw [e, Eu.map_smul, Eu_X0_pow_X1_pow, smul_comm, Nat.cast_sub hq]
    congr 1; ring
  · rw [Nat.choose_eq_zero_of_lt (n := k) (k := q) (by omega)]; simp

theorem Eu_cf (k j : ℕ) : Eu (cf k j) = ((k : ℂ) - j) • cf k j := by
  rw [cf_eq, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Eu_term, ← (Finset.mem_antidiagonal.mp hx)]; push_cast; rfl


theorem eval_cf (f : Fin 2 → ℂ) (k j : ℕ) :
    MvPolynomial.eval f (cf k j) =
      ((Polynomial.C (f 1) * Polynomial.X + 1) ^ (k + 1) *
        (Polynomial.X - Polynomial.C (f 0)) ^ k).coeff j := by
  rw [cf, ← Polynomial.coeff_map]; simp [PhiPoly]

theorem cf_ne_zero (k j : ℕ) (hj : j ≤ 2 * k + 1) : cf k j ≠ 0 := by
  intro h
  rcases le_or_gt j k with hjk | hjk
  · have e := eval_cf ![-1, 0] k j
    rw [h, map_zero] at e
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_zero, zero_mul, zero_add, one_pow,
      one_mul, map_neg, map_one, sub_neg_eq_add, Polynomial.coeff_X_add_one_pow] at e
    exact (Nat.choose_pos hjk).ne' (by exact_mod_cast e.symm)
  · have e := eval_cf ![0, 1] k j
    rw [h, map_zero] at e
    obtain ⟨d, rfl⟩ : ∃ d, j = d + k := ⟨j - k, by omega⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_one, one_mul, map_zero, sub_zero,
      Polynomial.coeff_mul_X_pow, Polynomial.coeff_X_add_one_pow] at e
    exact (Nat.choose_pos (by omega : d ≤ k + 1)).ne' (by exact_mod_cast e.symm)

/-! ### The multiplicity space `E_k = span {Φ_{k,a}}` -/

/-- `E_k = span_ℂ {Φ_{k,a} | a ∈ ℂ}`. -/
def E (k : ℕ) : Submodule ℂ R2 := Submodule.span ℂ (Set.range (Phi k))

/-- The `2(k+1)` coefficient polynomials `c_0, …, c_{2k+1}`. -/
def cfam (k : ℕ) (i : Fin (2 * k + 2)) : R2 := cf k i

theorem E_le_eigenspace (k : ℕ) :
    E k ≤ Module.End.eigenspace (LopL (k + 1)) (((k : ℂ) + 1) ^ 2) := by
  rw [E, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, LopL_apply, Lop_Phi, smul_eq_C_mul]

theorem cf_mem_E (k j : ℕ) : cf k j ∈ E k := by
  by_contra hc
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
  have hvan : ∀ a : ℂ, f (Phi k a) = 0 := fun a => by
    have : f (Phi k a) ∈ (E k).map f := Submodule.mem_map_of_mem (Submodule.subset_span ⟨a, rfl⟩)
    rw [hmap] at this; simpa using this
  set H : Polynomial ℂ := ∑ i ∈ Finset.range (2 * k + 2), Polynomial.monomial i (f (cf k i))
  have hH : H = 0 := by
    apply Polynomial.funext
    intro a
    rw [Polynomial.eval_zero, ← hvan a, Phi_eq_sum, map_sum]
    simp [H, Polynomial.eval_finset_sum, mul_comm]
  have hj : j < 2 * k + 2 := by
    by_contra hj
    exact hf (by rw [cf, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by have := natDegree_PhiPoly k; omega), map_zero])
  apply hf
  have := congrArg (fun p => p.coeff j) hH
  simpa [H, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, hj] using this

theorem E_eq_span_cfam (k : ℕ) : E k = Submodule.span ℂ (Set.range (cfam k)) := by
  apply le_antisymm
  · rw [E, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [Phi_eq_sum, SetLike.mem_coe]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨⟨j, Finset.mem_range.mp hj⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact cf_mem_E k i

theorem cfam_linearIndependent (k : ℕ) : LinearIndependent ℂ (cfam k) := by
  refine Module.End.eigenvectors_linearIndependent' (Eu : R2 →ₗ[ℂ] R2)
    (fun i : Fin (2 * k + 2) => (k : ℂ) - (i : ℕ)) ?_ (cfam k) fun i => ?_
  · intro i i' h
    simp only [sub_right_inj, Nat.cast_inj] at h
    exact Fin.ext h
  · refine ⟨?_, cf_ne_zero k i (by omega)⟩
    rw [Module.End.mem_eigenspace_iff]
    exact Eu_cf k i

/-- **Multiplicity**: `dim E_k = 2(k+1)`. -/
theorem finrank_E (k : ℕ) : Module.finrank ℂ (E k) = 2 * (k + 1) := by
  rw [E_eq_span_cfam, finrank_span_eq_card (cfam_linearIndependent k), Fintype.card_fin]; ring

end ArithCoh.Jorgenson.ForwardSphere.SpinMult
