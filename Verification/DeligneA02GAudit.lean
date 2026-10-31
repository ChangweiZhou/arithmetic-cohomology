import RequestProject.Deligne.FRR.A02GenusOne
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Analysis.Complex.Basic

/-! Axiom audit for A02G (A02 at genus one, worker wF2): the base-change rank tower, genus one from the
canonical degree, and horizontal effectivity. The `example` checks the instance pattern used by the consumer
patch `docs/consumer_patches/FaltingsA02GenusOneSection.lean` (`𝓞 K → K → ℂ` through `σ`, as in FRR's
`originalHRPointBasis`). -/

open ArithCoh.Deligne.FRR NumberField
open scoped TensorProduct

example {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (M : Type) [AddCommGroup M] [Module (𝓞 K) M] :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    Module.finrank ℂ (ℂ ⊗[𝓞 K] M) = Module.finrank K (K ⊗[𝓞 K] M) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  haveI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact frrA02G_finrank_tower (𝓞 K) K ℂ M

#print axioms frrA02G_finrank_tower
#print axioms frrA02G_genus_eq_one
#print axioms frrA02G_horizontal_of_effective
