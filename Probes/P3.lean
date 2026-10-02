import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! P3/P4: invertibility of lattices; from `FractionalIdeal` to units of `Submodule R K`. -/

open scoped nonZeroDivisors

-- P3a: the Mathlib instance, for units of the submodule monoid of an algebra.
example {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [FaithfulSMul R K]
    (I : (Submodule R K)ˣ) : Module.Invertible R I := inferInstance

-- P4: a nonzero fractional ideal of a Dedekind domain is a unit as a submodule.
example {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) :
    IsUnit (I : Submodule R K) := by
  sorry

-- P3b: a finitely generated nonzero R-submodule of an abstract K-line is invertible.
example {R K V : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    (hV : Module.finrank K V = 1) (Λ : Submodule R V) (hΛ : Λ.FG) (hne : Λ ≠ ⊥) :
    Module.Invertible R Λ := by
  sorry
