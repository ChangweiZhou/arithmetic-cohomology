module

public import RequestProject.Faltings.ActualArithmeticChiCohomologyRows
public import Mathlib.RingTheory.Flat.Localization

/-!
# Canonical generic cancellation of the actual boundary torsion factor

The integral inclusion B → Bsat is not an isomorphism. Its literal scalar
extension to the fraction field is proved bijective by clearing the torsion
denominator of each saturated boundary. This supplies the canonical map
needed to contract the retained boundary determinants in cohomological λ.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct nonZeroDivisors

namespace ArithCoh.Faltings.ActualRR

open SerreLambda

variable {R P0 P1 : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  (d : P0 →ₗ[R] P1) (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

theorem actualBoundaryInclusion_generic_surjective :
    Function.Surjective ((actualBoundaryInclusion d).baseChange K) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul k x =>
    obtain ⟨a, ha⟩ := (mem_saturatedBoundaries d (x : P1)).mp x.2
    have haK : algebraMap R K (a : R) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors a.2
    let y : LinearMap.range d := ⟨(a : R) • (x : P1), ha⟩
    have hy : actualBoundaryInclusion d y = (a : R) • x := by
      apply Subtype.ext
      rfl
    refine ⟨(k / algebraMap R K (a : R)) ⊗ₜ[R] y, ?_⟩
    rw [LinearMap.baseChange_tmul, hy, ← TensorProduct.smul_tmul]
    congr 1
    rw [Algebra.smul_def]
    field_simp
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩

theorem actualBoundaryInclusion_generic_injective :
    Function.Injective ((actualBoundaryInclusion d).baseChange K) := by
  letI : Module.Flat R K := IsLocalization.flat K R⁰
  exact Module.Flat.lTensor_preserves_injective_linearMap
    (M := K) (actualBoundaryInclusion d) (Submodule.inclusion_injective _)

/-- This is the literal generic boundary inclusion, not a chosen abstract
vector-space equivalence with the same ranks. -/
def genericActualBoundaryEquiv :
    (K ⊗[R] LinearMap.range d) ≃ₗ[K] K ⊗[R] saturatedBoundaries d :=
  LinearEquiv.ofBijective ((actualBoundaryInclusion d).baseChange K)
    ⟨actualBoundaryInclusion_generic_injective d K,
      actualBoundaryInclusion_generic_surjective d K⟩

@[simp] theorem genericActualBoundaryEquiv_tmul (k : K) (b : LinearMap.range d) :
    genericActualBoundaryEquiv d K (k ⊗ₜ[R] b) =
      k ⊗ₜ[R] actualBoundaryInclusion d b := rfl

variable (b : IntegralDeterminantData R K (LinearMap.range d))
  (s : IntegralDeterminantData R K (saturatedBoundaries d))

theorem genericBoundaryRankEquality : b.rank = s.rank := by
  have h := Fintype.card_congr (b.basis.indexEquiv
    (s.basis.map (genericActualBoundaryEquiv d K).symm))
  simpa using h

/-- The actual generic differential determinant that contracts the boundary
factor. Its scalar is computed from the literal inclusion, never supplied. -/
def genericBoundaryDeterminantScalar : K :=
  determinantScalar (b.basis.reindex (finCongr (genericBoundaryRankEquality d K b s)))
    s.basis (genericActualBoundaryEquiv d K)

theorem genericBoundaryDeterminantScalar_ne_zero :
    genericBoundaryDeterminantScalar d K b s ≠ 0 :=
  determinantScalar_ne_zero _ _ _

end ArithCoh.Faltings.ActualRR
