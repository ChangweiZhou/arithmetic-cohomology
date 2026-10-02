import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! P3/P4 (revised, with proofs): invertibility of lattices over a Dedekind domain. -/

open scoped nonZeroDivisors

section
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

-- P3a: the Mathlib instance for units of the submodule monoid of an algebra.
example [FaithfulSMul R K] (I : (Submodule R K)ˣ) : Module.Invertible R I := inferInstance

-- P4: a nonzero fractional ideal is a unit as a submodule of `K`.
theorem isUnit_coe_of_ne_zero (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) :
    IsUnit (I : Submodule R K) := by
  have hu : IsUnit I := hI.isUnit
  exact hu.map (FractionalIdeal.coeSubmoduleHom R⁰ K)

-- P3b': a nonzero finitely generated `R`-submodule of `K` is invertible.
theorem invertible_of_fg_ne_bot (Λ : Submodule R K) (hfg : Λ.FG) (hne : Λ ≠ ⊥) :
    Module.Invertible R Λ := by
  have hfrac : IsFractional R⁰ Λ := FractionalIdeal.isFractional_of_fg hfg
  let I : FractionalIdeal R⁰ K := ⟨Λ, hfrac⟩
  have hI : I ≠ 0 := by
    intro h
    apply hne
    have : (I : Submodule R K) = (0 : FractionalIdeal R⁰ K) := by rw [h]
    simpa [I] using this
  obtain ⟨u, hu⟩ := isUnit_coe_of_ne_zero I hI
  haveI : Module.Invertible R (u : Submodule R K) := inferInstance
  have hΛ : (u : Submodule R K) = Λ := hu
  exact Module.Invertible.congr (LinearEquiv.ofEq _ _ hΛ)
end
