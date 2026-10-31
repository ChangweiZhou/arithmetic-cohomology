import RequestProject.Deligne.A06T3Reduction
import RequestProject.Deligne.A06T3XSigma

/-!
# A06 T3e: `finrank_{𝓞_K} H¹(X, ω) = 1`, and target 3 from torsion-freeness and a surjective trace

* **`h1Omega_finrank_eq_one`**: `finrank_{𝓞_K} H¹(X, omegaAdj) = 1`. Inputs: `hSmooth`, FRR's
  `e = omegaAdjKaehlerIso C σ hSmooth`, and the flat base-change equivalences
  `b0 : ℂ ⊗ H⁰(X, 𝒪) ≃ H⁰(X_σ, 𝒪)`, `b1 : ℂ ⊗ H¹(X, ω) ≃ H¹(X_σ, ω)`, which FRR constructs as
  `arithmeticPointH0/H1 C σ L hL` (`rr/FaltingsRiemannRochBaseChange.lean`). Chain:
  `finrank_{𝓞_K} H¹(ω) = finrank_ℂ (ℂ ⊗ H¹(ω)) = h¹(X_σ, ω) = h⁰(X_σ, 𝒪) = finrank_{𝓞_K} H⁰(𝒪) = 1`
  (`finrank_tensor_eq`, `b1`, `finrank_h0_unit_eq_h1_omega_proof`, `b0`, `h0UnitEquiv`).
* **`h1OmegaDualTarget_of_surjectiveTrace`**: `H1OmegaDualTarget C` from the same inputs and
  `htr`: if `H¹(X, 𝒪)` is torsion-free then `H¹(X, ω)` is torsion-free and has a surjective
  `𝓞_K`-linear trace to `𝓞_K`. `htr` is exactly the open content (relative duality over `𝓞_K`
  in degree one); it is not proved here.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.RelativeCanonical ArithCoh.Archimedean

namespace ArithCoh.Deligne.A06.T3

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [IsIntegral C.X] (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (e : complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C) ≅
    (complexFibreMap C.toProjectiveFlatRelativeCurve σ).kaehler)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

include hGI hSmooth e in
theorem h1Omega_finrank_eq_one
    (b0 : letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra;
      (ℂ ⊗[𝓞 K] HR (baseHom C.f) O 0) ≃ₗ[ℂ]
        HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 0)
    (b1 : letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra;
      (ℂ ⊗[𝓞 K] HR (baseHom C.f) (omegaAdj C) 1) ≃ₗ[ℂ]
        HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) 1) :
    Module.finrank (𝓞 K) (HR (baseHom C.f) (omegaAdj C) 1) = 1 := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  have hinj : Function.Injective (algebraMap (𝓞 K) ℂ) :=
    σ.injective.comp (IsFractionRing.injective (𝓞 K) K)
  rw [← finrank_tensor_eq hinj, b1.finrank_eq, ← finrank_h0_unit_eq_h1_omega_proof C σ hSmooth e,
    ← b0.finrank_eq, finrank_tensor_eq hinj, (h0UnitEquiv C₀ hGI).finrank_eq, Module.finrank_self]

include hGI hSmooth e in
/-- **Target 3 (3a) from its open content `htr`** (torsion-freeness of `H¹(X, ω)` and a surjective
trace, given `H¹(X, 𝒪)` torsion-free); the rank is proved (`h1Omega_finrank_eq_one`). -/
theorem h1OmegaDualTarget_of_surjectiveTrace
    (b0 : letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra;
      (ℂ ⊗[𝓞 K] HR (baseHom C.f) O 0) ≃ₗ[ℂ]
        HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 0)
    (b1 : letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra;
      (ℂ ⊗[𝓞 K] HR (baseHom C.f) (omegaAdj C) 1) ≃ₗ[ℂ]
        HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) 1)
    (htr : Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) O 1) →
      Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) (omegaAdj C) 1) ∧
      ∃ t : HR (baseHom C.f) (omegaAdj C) 1 →ₗ[𝓞 K] 𝓞 K, Function.Surjective t) :
    H1OmegaDualTarget C :=
  h1OmegaDualTarget_of_trace C hGI fun h =>
    ⟨h1Omega_finrank_eq_one C σ hGI hSmooth e b0 b1, htr h⟩

end ArithCoh.Deligne.A06.T3
