module

public import RequestProject.Mumford.SemistableBookkeeping
public import Mathlib.LinearAlgebra.Quotient.Pi
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.Basis.Submodule

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.FermatTameNormalization

/-! Actual arbitrary diagonal lattices, quotient factors, and integral
normalizing bases. No desired index or integral-closure equality is an input. -/

section Coordinates

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {p : ℕ} (b : Module.Basis (Fin p) R M) (π : R) (q : Fin p → ℕ)

/-- The diagonal coordinate ideals of the scaled integral basis. -/
def weightedCoordinateLattice : Submodule R (Fin p → R) :=
  Submodule.pi Set.univ (fun i => Ideal.span {π ^ (q i)})

/-- The integral submodule whose `i`-th coordinate is divisible by `π^(q i)`. -/
def weightedLattice : Submodule R M :=
  (weightedCoordinateLattice (p := p) π q).comap b.equivFun.toLinearMap

theorem mem_weightedLattice (x : M) :
    x ∈ weightedLattice b π q ↔
      ∀ i : Fin p, b.equivFun x i ∈ Ideal.span {π ^ (q i)} := by
  simp [weightedLattice, weightedCoordinateLattice, Submodule.mem_pi]

/-- This submodule is exactly the span of the scaled basis vectors. -/
theorem weightedLattice_eq_span :
    weightedLattice b π q =
      Submodule.span R (Set.range (fun i : Fin p => π ^ (q i) • b i)) := by
  classical
  apply le_antisymm
  · intro x hx
    have hcoord := (mem_weightedLattice b π q x).mp hx
    have hcoeff : ∀ i : Fin p, ∃ c : R, c * π ^ (q i) = b.equivFun x i :=
      fun i => Ideal.mem_span_singleton'.mp (hcoord i)
    choose c hc using hcoeff
    have hxsum : x = ∑ i : Fin p, c i • (π ^ (q i) • b i) := by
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
    apply (mem_weightedLattice b π q _).mpr
    intro j
    simp only [map_smul, Pi.smul_apply, Module.Basis.equivFun_self, smul_eq_mul]
    split_ifs with hij
    · subst j
      simpa using Ideal.mem_span_singleton_self (π ^ (q i))
    · simp

/-- Explicit quotient decomposition of the actual scaled integral submodule. -/
def weightedLatticeQuotientEquiv :
    (M ⧸ weightedLattice b π q) ≃ₗ[R]
      (∀ i : Fin p, R ⧸ Ideal.span {π ^ (q i)}) :=
  (Submodule.Quotient.equiv _ _ b.equivFun
    (Submodule.map_comap_eq_of_surjective b.equivFun.surjective _)).trans
      (Submodule.quotientPi (fun i : Fin p => Ideal.span {π ^ (q i)}))

end Coordinates

section FractionalBasis

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
  {n : ℕ} (b : Module.Basis (Fin n) F E) (piF : F) (hpiF : piF ≠ 0)
  (q : Fin n → ℕ)

/-- The actual fractionally rescaled vector-space basis. -/
def normalizingBasis : Module.Basis (Fin n) F E :=
  b.unitsSMul (fun i => ((Units.mk0 piF hpiF)^(q i))⁻¹)

theorem normalizingBasis_apply (i : Fin n) :
    normalizingBasis b piF hpiF q i = (piF^(q i))⁻¹ • b i := by
  simp [normalizingBasis, Module.Basis.unitsSMul_apply, Units.smul_def]

/-- Rescaling changes the actual coordinates by the inverse diagonal. -/
theorem normalizingBasis_repr (z : E) (i : Fin n) :
    (normalizingBasis b piF hpiF q).repr z i = piF^(q i) * b.repr z i := by
  simp [normalizingBasis, Module.Basis.repr_unitsSMul, Units.smul_def]

theorem normalizingBasis_unscale (i : Fin n) :
    piF^(q i) • normalizingBasis b piF hpiF q i = b i := by
  rw [normalizingBasis_apply, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hpiF), one_smul]

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra R F] [Module R E]
  [IsScalarTower R F E] [Module.IsTorsionFree R F]

/-- The candidate integral module is constructed as an actual R-span in E. -/
def normalizingSpan : Submodule R E :=
  Submodule.span R (Set.range (normalizingBasis b piF hpiF q))

theorem mem_normalizingSpan (z : E) :
    z ∈ normalizingSpan (R := R) b piF hpiF q ↔
      ∀ i, piF^(q i) * b.repr z i ∈ Set.range (algebraMap R F) := by
  rw [normalizingSpan, Module.Basis.mem_span_iff_repr_mem]
  simp_rw [normalizingBasis_repr]

/-- An actual R-basis for the candidate module, without assuming maximality. -/
def normalizingIntegralBasis : Module.Basis (Fin n) R
    (normalizingSpan (R := R) b piF hpiF q) :=
  (normalizingBasis b piF hpiF q).restrictScalars R

theorem normalizingIntegralBasis_apply (i : Fin n) :
    ((normalizingIntegralBasis (R := R) b piF hpiF q) i : E) =
      (piF^(q i))⁻¹ • b i := by
  change (((normalizingBasis b piF hpiF q).restrictScalars R) i : E) = _
  rw [Module.Basis.restrictScalars_apply, normalizingBasis_apply]

end FractionalBasis

section DVR

variable {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] {p : ℕ}
  (b : Module.Basis (Fin p) R M) {π : R} (hπ : Irreducible π) (q : Fin p → ℕ)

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
theorem length_weightedLattice :
    Module.length R (M ⧸ weightedLattice b π q) =
      ((∑ i : Fin p, q i) : ℕ∞) := by
  rw [(weightedLatticeQuotientEquiv b π q).length_eq,
    Module.length_pi_of_fintype]
  simp_rw [length_uniformizerPower hπ]

/-- With finite residue field, the integral index is the cardinal of that same quotient. -/
theorem natCard_weightedLattice [Finite (IsLocalRing.ResidueField R)] :
    Nat.card (M ⧸ weightedLattice b π q) =
      Nat.card (IsLocalRing.ResidueField R) ^ ((∑ i : Fin p, q i)) := by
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
  rw [Nat.card_congr (weightedLatticeQuotientEquiv b π q).toEquiv, Nat.card_pi]
  simp_rw [hcard]
  rw [Finset.prod_pow_eq_pow_sum]

end DVR

end ArithCoh.Parshin.FermatTameNormalization
