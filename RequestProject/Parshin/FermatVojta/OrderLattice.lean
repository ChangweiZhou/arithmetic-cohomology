module

public import RequestProject.Mumford.SemistableBookkeeping
public import Mathlib.LinearAlgebra.Quotient.Pi
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.FermatVojta

/-!
The order index is computed from a coordinate submodule, rather than supplied as
an index hypothesis. A chosen integral power basis is geometric input: this file
does not construct an unramified Kummer extension or its ring of integers.
For such a basis the coordinate submodule is proved to be the actual algebra
adjoined by the scaled generator.
-/

section Coordinates

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {p : ℕ} (b : Module.Basis (Fin p) R M) (π : R) (N : ℕ)

/-- The diagonal coordinate ideals of the scaled integral basis. -/
def scaledPowerCoordinateLattice : Submodule R (Fin p → R) :=
  Submodule.pi Set.univ (fun i => Ideal.span {π ^ (N * i.val)})

/-- The integral submodule whose `i`-th coordinate is divisible by `π^(N*i)`. -/
def scaledPowerLattice : Submodule R M :=
  (scaledPowerCoordinateLattice (p := p) π N).comap b.equivFun.toLinearMap

theorem mem_scaledPowerLattice (x : M) :
    x ∈ scaledPowerLattice b π N ↔
      ∀ i : Fin p, b.equivFun x i ∈ Ideal.span {π ^ (N * i.val)} := by
  simp [scaledPowerLattice, scaledPowerCoordinateLattice, Submodule.mem_pi]

/-- This submodule is exactly the span of the scaled basis vectors. -/
theorem scaledPowerLattice_eq_span :
    scaledPowerLattice b π N =
      Submodule.span R (Set.range (fun i : Fin p => π ^ (N * i.val) • b i)) := by
  classical
  apply le_antisymm
  · intro x hx
    have hcoord := (mem_scaledPowerLattice b π N x).mp hx
    have hcoeff : ∀ i : Fin p, ∃ c : R, c * π ^ (N * i.val) = b.equivFun x i :=
      fun i => Ideal.mem_span_singleton'.mp (hcoord i)
    choose c hc using hcoeff
    have hxsum : x = ∑ i : Fin p, c i • (π ^ (N * i.val) • b i) := by
      calc
        x = ∑ i : Fin p, b.equivFun x i • b i := by
          simpa only [Module.Basis.equivFun_apply] using (b.sum_repr x).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← hc i, mul_smul]
    rw [hxsum]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply (mem_scaledPowerLattice b π N _).mpr
    intro j
    simp only [map_smul, Pi.smul_apply, Module.Basis.equivFun_self, smul_eq_mul]
    split_ifs with hij
    · subst j
      simpa using Ideal.mem_span_singleton_self (π ^ (N * i.val))
    · simp

/-- Explicit quotient decomposition of the actual scaled integral submodule. -/
def scaledPowerLatticeQuotientEquiv :
    (M ⧸ scaledPowerLattice b π N) ≃ₗ[R]
      (∀ i : Fin p, R ⧸ Ideal.span {π ^ (N * i.val)}) :=
  (Submodule.Quotient.equiv _ _ b.equivFun
    (Submodule.map_comap_eq_of_surjective b.equivFun.surjective _)).trans
      (Submodule.quotientPi (fun i : Fin p => Ideal.span {π ^ (N * i.val)}))

end Coordinates

/-- Sum of the diagonal valuation weights, computed independently of the quotient. -/
theorem sum_scaledPowerWeights (p N : ℕ) :
    (∑ i : Fin p, N * i.val) = N * (p * (p - 1) / 2) := by
  rw [← Finset.mul_sum]
  congr 1
  rw [← @Finset.sum_range ℕ _ p (fun i => i)]
  exact Finset.sum_range_id p

/-- The same weight in the customary order-index notation. -/
theorem scaledPowerWeight_eq (p N : ℕ) :
    N * (p * (p - 1) / 2) = N * p * (p - 1) / 2 := by
  rw [← Nat.mul_div_assoc N p.even_mul_pred_self.two_dvd, Nat.mul_assoc]

section DVR

variable {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] {p : ℕ}
  (b : Module.Basis (Fin p) R M) {π : R} (hπ : Irreducible π) (N : ℕ)

include hπ

/-- Every diagonal factor has its actual DVR length. -/
theorem length_uniformizerPower (m : ℕ) :
    Module.length R (R ⧸ Ideal.span {π ^ m}) = (m : ℕ∞) := by
  have hnonzero : ∀ r : R, π * r = 0 → r = 0 :=
    fun r hr => (mul_eq_zero.mp hr).resolve_left hπ.ne_zero
  haveI : (Ideal.span {π}).IsMaximal :=
    hπ.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal R
  rw [ArithCoh.Mumford.length_quotient_pow R π hnonzero m,
    ArithCoh.Mumford.length_residue, mul_one]

/-- The integral index length is a theorem about the lattice quotient. -/
theorem length_scaledPowerLattice :
    Module.length R (M ⧸ scaledPowerLattice b π N) =
      ((N * (p * (p - 1) / 2) : ℕ) : ℕ∞) := by
  rw [(scaledPowerLatticeQuotientEquiv b π N).length_eq,
    Module.length_pi_of_fintype]
  simp_rw [length_uniformizerPower hπ]
  norm_cast
  exact sum_scaledPowerWeights p N

/-- With finite residue field, the integral index is the cardinal of that same quotient. -/
theorem natCard_scaledPowerLattice [Finite (IsLocalRing.ResidueField R)] :
    Nat.card (M ⧸ scaledPowerLattice b π N) =
      Nat.card (IsLocalRing.ResidueField R) ^ (N * (p * (p - 1) / 2)) := by
  have hprime : (Ideal.span {π} : Ideal R).IsPrime := by
    rw [← hπ.maximalIdeal_eq]
    infer_instance
  letI := hprime
  have hbot : (Ideal.span {π} : Ideal R) ≠ ⊥ := by
    rw [← hπ.maximalIdeal_eq]
    exact IsDiscreteValuationRing.not_a_field R
  have hcard : ∀ m : ℕ, Nat.card (R ⧸ Ideal.span {π ^ m}) =
      Nat.card (IsLocalRing.ResidueField R) ^ m := by
    intro m
    rw [← Submodule.cardQuot_apply, ← Ideal.span_singleton_pow,
      cardQuot_pow_of_prime hbot, Submodule.cardQuot_apply, ← hπ.maximalIdeal_eq]
    rfl
  rw [Nat.card_congr (scaledPowerLatticeQuotientEquiv b π N).toEquiv, Nat.card_pi]
  simp_rw [hcard]
  rw [Finset.prod_pow_eq_pow_sum, sum_scaledPowerWeights]

end DVR

section Adjoin

variable {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S] [Algebra R S]
  {p : ℕ} (b : Module.Basis (Fin p) R S) (α : S) (a π : R) (N : ℕ)

/-- The chosen integral power basis and Kummer equation identify the computed
lattice with `R[π^N α]`. No order-index formula is assumed. -/
theorem scaledPowerLattice_eq_adjoin (hp : 0 < p)
    (hb : ∀ i : Fin p, b i = α ^ i.val)
    (hα : α ^ p = algebraMap R S a) :
    scaledPowerLattice b π N =
      (Algebra.adjoin R {algebraMap R S (π ^ N) * α}).toSubmodule := by
  classical
  let β : S := algebraMap R S (π ^ N) * α
  let f : Polynomial R := Polynomial.X ^ p - Polynomial.C (π ^ (N * p) * a)
  have hf : f.Monic := Polynomial.monic_X_pow_sub_C _ (Nat.ne_of_gt hp)
  have hdegree : f.natDegree = p := by
    exact Polynomial.natDegree_X_pow_sub_C
  have hroot : Polynomial.aeval β f = 0 := by
    simp only [f, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    simp [β, mul_pow, hα, ← pow_mul]
  rw [scaledPowerLattice_eq_span]
  rw [← Submodule.span_range_natDegree_eq_adjoin hf hroot, hdegree]
  congr 1
  ext x
  simp only [Set.mem_range, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨i.val, i.isLt, ?_⟩
    simp only [β, mul_pow, ← map_pow, ← pow_mul, Algebra.smul_def, hb]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    simp only [β, mul_pow, ← map_pow, ← pow_mul, Algebra.smul_def, hb]

/-- Length of the actual scaled monogenic order quotient. Its defining hypotheses
are a power basis and its equation, rather than the desired order index. -/
theorem length_scaledAdjoin [IsDomain R] [IsDiscreteValuationRing R]
    (hπ : Irreducible π) (hp : 0 < p)
    (hb : ∀ i : Fin p, b i = α ^ i.val)
    (hα : α ^ p = algebraMap R S a) :
    Module.length R
      (S ⧸ (Algebra.adjoin R {algebraMap R S (π ^ N) * α}).toSubmodule) =
      ((N * p * (p - 1) / 2 : ℕ) : ℕ∞) := by
  rw [← scaledPowerLattice_eq_adjoin b α a π N hp hb hα,
    length_scaledPowerLattice b hπ N, scaledPowerWeight_eq]

/-- Exact cardinality of the actual order quotient over a DVR with finite residue field. -/
theorem natCard_scaledAdjoin [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)]
    (hπ : Irreducible π) (hp : 0 < p)
    (hb : ∀ i : Fin p, b i = α ^ i.val)
    (hα : α ^ p = algebraMap R S a) :
    Nat.card
      (S ⧸ (Algebra.adjoin R {algebraMap R S (π ^ N) * α}).toSubmodule) =
      Nat.card (IsLocalRing.ResidueField R) ^ (N * p * (p - 1) / 2) := by
  rw [← scaledPowerLattice_eq_adjoin b α a π N hp hb hα,
    natCard_scaledPowerLattice b hπ N, scaledPowerWeight_eq]

end Adjoin

end ArithCoh.Parshin.FermatVojta
