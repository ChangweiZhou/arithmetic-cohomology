import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! P3c: a nonzero finitely generated `R`-submodule of an abstract `K`-line is invertible. -/

open scoped nonZeroDivisors

variable {R K V : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

theorem isUnit_coe_of_ne_zero' (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) :
    IsUnit (I : Submodule R K) :=
  (hI.isUnit).map (FractionalIdeal.coeSubmoduleHom R⁰ K)

theorem invertible_of_fg_ne_bot' (Λ : Submodule R K) (hfg : Λ.FG) (hne : Λ ≠ ⊥) :
    Module.Invertible R Λ := by
  have hfrac : IsFractional R⁰ Λ := FractionalIdeal.isFractional_of_fg hfg
  let I : FractionalIdeal R⁰ K := ⟨Λ, hfrac⟩
  have hI : I ≠ 0 := by
    intro h
    apply hne
    have : (I : Submodule R K) = (0 : FractionalIdeal R⁰ K) := by rw [h]
    simpa [I] using this
  obtain ⟨u, hu⟩ := isUnit_coe_of_ne_zero' I hI
  haveI : Module.Invertible R (u : Submodule R K) := inferInstance
  have hΛ : (u : Submodule R K) = Λ := hu
  exact Module.Invertible.congr (LinearEquiv.ofEq _ _ hΛ)

/-- Transport along a `K`-linear equivalence `K ≃ V`: a lattice in an abstract `K`-line is invertible. -/
theorem invertible_of_equiv (e : K ≃ₗ[K] V) (Λ : Submodule R V) (hfg : Λ.FG) (hne : Λ ≠ ⊥) :
    Module.Invertible R Λ := by
  let eR : V ≃ₗ[R] K := (e.symm).restrictScalars R
  let Λ' : Submodule R K := Λ.map eR.toLinearMap
  have hfg' : Λ'.FG := hfg.map _
  have hne' : Λ' ≠ ⊥ := by
    intro h
    apply hne
    have h' : Λ.map eR.toLinearMap = (⊥ : Submodule R V).map eR.toLinearMap := by
      simpa [Λ'] using h
    exact Submodule.map_injective_of_injective eR.injective h'
  haveI := invertible_of_fg_ne_bot' Λ' hfg' hne'
  exact Module.Invertible.congr (eR.submoduleMap Λ).symm
