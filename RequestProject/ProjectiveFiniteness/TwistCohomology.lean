module

public import RequestProject.ProjectiveFiniteness.P0Twist
public import RequestProject.PNCohomology.TwistResolution
public import RequestProject.TwistGeneration.FiniteTwistSums
public import RequestProject.TwistGeneration.KernelLinearSequences
public import RequestProject.SheafCohomology.CoeffSheaf
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! Finite cohomology of the actual finite categorical sums of canonical twists. -/
@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 5000
open AlgebraicGeometry CategoryTheory Limits Opposite
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves
  ArithCoh.TwistGeneration

local instance twistCohomologyHasFiniteBiproducts (X : Scheme.{0}) :
    HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts

namespace ArithCoh.ProjectiveFiniteness

/-- Finite sums of actual cohomology classes map onto the cohomology of the
finite categorical biproduct. The splitting is its canonical finite decomposition. -/
theorem biproduct_cohomology_finite {X : Scheme.{0}} {R : Type} [CommRing R]
    (φ : R →+* Γ(X, ⊤)) {A : Type} [Fintype A] (F : A → X.Modules) (q : ℕ)
    (hF : ∀ a, Module.Finite R (HR φ (F a) q)) :
    Module.Finite R (HR φ (⨁ F) q) := by
  classical
  haveI (a : A) : Module.Finite R (HR φ (F a) q) := hF a
  let g : (∀ a, HR φ (F a) q) →ₗ[R] HR φ (⨁ F) q :=
    ∑ a, (cohomologyLinearMap φ (biproduct.ι F a) q).comp (LinearMap.proj a)
  apply Module.Finite.of_surjective g
  intro x
  refine ⟨fun a => cohomologyLinearMap φ (biproduct.π F a) q x, ?_⟩
  change (∑ a, (cohomologyLinearMap φ (biproduct.ι F a) q).comp
    (LinearMap.proj a)) _ = x
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    cohomologyLinearMap_apply]
  simp_rw [← H'map_comp, ← Functor.map_comp]
  rw [← H'map_sum, ← Functor.map_sum, biproduct.total, CategoryTheory.Functor.map_id, H'map_id]

/-- Every finite categorical sum of the actual projective twists has finite
canonical base-linear cohomology in every degree. There is no dimension restriction. -/
theorem twistSum_cohomology_finite (R : Type) [CommRing R] (N : ℕ)
    {A : Type} [Finite A] (n : A → ℤ) (q : ℕ) :
    Module.Finite R (HR (baseHom (structureMap R N)) (twistSum R N n) q) := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  haveI := biproduct_cohomology_finite (baseHom (structureMap R N))
    (fun a => PNTwist R N (n a)) q (fun a => pntwist_cohomology_finite R N (n a) q)
  exact Module.Finite.equiv
    (HR_linearEquiv_of_iso (baseHom (structureMap R N))
      (biproduct.isoCoproduct (fun a => PNTwist R N (n a))) q)

end ArithCoh.ProjectiveFiniteness
