import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Algebra.Module.DedekindDomain

/-! P1 (revised): a finitely generated torsion module over `𝓞 K` is a finite group, hence of
finite length. -/

open NumberField

section general
-- (the original question: is there an instance for a general Dedekind domain?)
variable {R M : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
/-- Not an instance: `Module.IsTorsion` is a `Prop`, so there can be no instance. -/
example (hM : Module.IsTorsion R M) : IsArtinian R M := by
  sorry
end general

section numberField
variable (K : Type*) [Field K] [NumberField K] (M : Type*) [AddCommGroup M] [Module (𝓞 K) M]
  [Module.Finite (𝓞 K) M]

-- Step 1: a nonzero element killing the whole module.
theorem exists_nonzero_smul_eq_zero (hM : Module.IsTorsion (𝓞 K) M) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ ∀ m : M, a • m = 0 := by
  sorry

-- Step 2: finiteness.
theorem finite_of_torsion (hM : Module.IsTorsion (𝓞 K) M) : Finite M := by
  sorry

-- Step 3: finite length.
theorem length_ne_top_of_torsion (hM : Module.IsTorsion (𝓞 K) M) :
    Module.length (𝓞 K) M ≠ ⊤ := by
  haveI := finite_of_torsion K M hM
  exact Module.length_ne_top
end numberField
