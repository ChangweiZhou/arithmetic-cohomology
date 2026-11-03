import Mathlib

/-! # FRR Z08, part 1: integrality from an affine root

For `F ∈ K[σ]`, `a : σ → S` in a subalgebra and `c : σ → K`, the univariate polynomial
`F(a + c·T) ∈ S[T]` has degree `≤ deg F` and `T^{deg F}`-coefficient `F_top(c)`
(`aeval_affineLin_natDegree_coeff`). Hence (`isIntegral_of_affine_root`) if `F(a + c·t) = 0`
and `F_top(c) ≠ 0`, then `t` is integral over `S`. This is the step that makes a generic
linear projection finite (linear Noether normalization).
-/

set_option autoImplicit false
noncomputable section
open Polynomial

namespace ArithCoh.Deligne.FRR

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R] {σ : Type*}

/-- The affine linear polynomial `a + c·X` over `R`. -/
def affineLin (a : σ → R) (c : σ → K) (i : σ) : R[X] :=
  Polynomial.C (a i) + Polynomial.C (algebraMap K R (c i)) * Polynomial.X

theorem affineLin_natDegree_le (a : σ → R) (c : σ → K) (i : σ) :
    (affineLin a c i).natDegree ≤ 1 := by
  unfold affineLin
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem affineLin_coeff_one (a : σ → R) (c : σ → K) (i : σ) :
    (affineLin a c i).coeff 1 = algebraMap K R (c i) := by
  simp [affineLin, coeff_C]

theorem affineLin_prod_pow (a : σ → R) (c : σ → K) (e : σ → ℕ) (s : Finset σ) :
    (∏ i ∈ s, affineLin a c i ^ e i).natDegree ≤ ∑ i ∈ s, e i ∧
      (∏ i ∈ s, affineLin a c i ^ e i).coeff (∑ i ∈ s, e i) =
        algebraMap K R (∏ i ∈ s, c i ^ e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hpow : (affineLin a c j ^ e j).natDegree ≤ e j := by
      have := natDegree_pow_le_of_le (e j) (affineLin_natDegree_le a c j)
      simpa using this
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    refine ⟨(natDegree_mul_le).trans (add_le_add hpow ih.1), ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le hpow ih.1, ih.2, map_mul]
    congr 1
    have h := coeff_pow_of_natDegree_le (m := e j) (affineLin_natDegree_le a c j)
    rw [mul_one] at h
    rw [h, affineLin_coeff_one, map_pow]

/-- The monomial case of `aeval_affineLin_natDegree_coeff`. -/
theorem monomial_aeval_affineLin (a : σ → R) (c : σ → K) (α : σ →₀ ℕ) (r : K) (d : ℕ)
    (hα : α.degree ≤ d) :
    (MvPolynomial.aeval (affineLin a c) (MvPolynomial.monomial α r)).natDegree ≤ d ∧
      (MvPolynomial.aeval (affineLin a c) (MvPolynomial.monomial α r)).coeff d =
        algebraMap K R (MvPolynomial.eval c
          (MvPolynomial.homogeneousComponent d (MvPolynomial.monomial α r))) := by
  classical
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply, Finsupp.prod]
  have hdeg : α.degree = ∑ i ∈ α.support, α i := Finsupp.degree_apply α
  obtain ⟨h1, h2⟩ := affineLin_prod_pow a c α α.support
  rw [← hdeg] at h1 h2
  refine ⟨(natDegree_C_mul_le _ _).trans (h1.trans hα), ?_⟩
  rw [MvPolynomial.homogeneousComponent_of_mem (n := α.degree)
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (MvPolynomial.isHomogeneous_monomial _ rfl))]
  split_ifs with h
  · subst h
    rw [coeff_C_mul, h2, MvPolynomial.eval_monomial, Finsupp.prod, map_mul]
  · rw [map_zero, map_zero, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (h1.trans_lt (lt_of_le_of_ne hα (fun h' => h h'.symm))),
      mul_zero]

theorem aeval_affineLin_natDegree_coeff (a : σ → R) (c : σ → K) (F : MvPolynomial σ K) (d : ℕ)
    (hF : F.totalDegree ≤ d) :
    (MvPolynomial.aeval (affineLin a c) F).natDegree ≤ d ∧
      (MvPolynomial.aeval (affineLin a c) F).coeff d =
        algebraMap K R (MvPolynomial.eval c (MvPolynomial.homogeneousComponent d F)) := by
  classical
  have hα : ∀ α ∈ F.support, α.degree ≤ d := fun α hα' =>
    (MvPolynomial.le_totalDegree hα').trans hF
  rw [F.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun α h =>
    (monomial_aeval_affineLin a c α _ d (hα α h)).1, ?_⟩
  rw [finset_sum_coeff]
  exact Finset.sum_congr rfl fun α h => (monomial_aeval_affineLin a c α _ d (hα α h)).2

end ArithCoh.Deligne.FRR

namespace ArithCoh.Deligne.FRR

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] {σ : Type*}

/-- **Integrality from an affine root.** If `F(a + c·t) = 0` with `a` in a subalgebra `S` and the
top homogeneous component of `F` does not vanish at `c`, then `t` is integral over `S`. -/
theorem isIntegral_of_affine_root (S : Subalgebra K A) (a : σ → S) (c : σ → K) (t : A)
    (F : MvPolynomial σ K)
    (hroot : MvPolynomial.aeval (fun i => (a i : A) + algebraMap K A (c i) * t) F = 0)
    (hlead : MvPolynomial.eval c (MvPolynomial.homogeneousComponent F.totalDegree F) ≠ 0) :
    IsIntegral S t := by
  classical
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨Polynomial.X, monic_X, Subsingleton.elim _ _⟩
  set d := F.totalDegree
  set G : S[X] := MvPolynomial.aeval (affineLin a c) F
  obtain ⟨hdeg, hcoeff⟩ := aeval_affineLin_natDegree_coeff a c F d le_rfl
  set u : K := MvPolynomial.eval c (MvPolynomial.homogeneousComponent d F)
  have hu : IsUnit (algebraMap K S u) := (isUnit_iff_ne_zero.mpr hlead).map _
  have hne : G.coeff d ≠ 0 := by
    rw [hcoeff]; exact hu.ne_zero
  have hnat : G.natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero hdeg hne
  have hlc : G.leadingCoeff = algebraMap K S u := by
    rw [leadingCoeff, hnat, hcoeff]
  refine ⟨Polynomial.C (algebraMap K S u⁻¹) * G, ?_, ?_⟩
  · apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [hlc, ← map_mul, inv_mul_cancel₀ hlead, map_one]
  · rw [eval₂_mul, eval₂_C]
    have hG : G.eval₂ (algebraMap S A) t = 0 := by
      have h1 : ((Polynomial.aeval t).restrictScalars K).comp
          (MvPolynomial.aeval (affineLin a c)) =
          MvPolynomial.aeval (fun i => (Polynomial.aeval t) (affineLin a c i)) :=
        MvPolynomial.comp_aeval _ _
      have h2 := congrArg (fun φ => φ F) h1
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h2
      rw [← Polynomial.aeval_def]
      change (Polynomial.aeval t) G = 0
      rw [h2]
      convert hroot using 3
      funext i
      rw [affineLin, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
        ← IsScalarTower.algebraMap_apply K S A]
      rfl
    rw [hG, mul_zero]

end ArithCoh.Deligne.FRR
