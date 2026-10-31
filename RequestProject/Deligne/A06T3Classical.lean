import RequestProject.Deligne.A06T3Rank

/-!
# A06 T3f: target 3 (3a) from the named classical input `RelativeDualityTrace`

FRR decided (2026-10-31) to keep the degree-one case of Grothendieck relative duality over `𝓞_K`
as a **named classical input**, the same way the Tate/Ogg input is kept. Faltings uses it implicitly
(`H¹(X, ω) ≅ 𝓞_K`). Everything else in target 3 is proved (`A06T3Lattice`, `A06T3H0`,
`A06T3Reduction`, `A06T3XSigma`, `A06T3Rank`).

* **`RelativeDualityTrace C`** (a `Prop`, *not* proved here): if `H¹(X, 𝒪)` is torsion-free over
  `𝓞_K`, then `H¹(X, ω)` is torsion-free and has a surjective `𝓞_K`-linear trace `H¹(X, ω) → 𝓞_K`.
* **`h1OmegaDualTarget_of_relativeDuality`**: `H1OmegaDualTarget C` from that input, together with
  the proved rank-one result.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.RelativeCanonical ArithCoh.Archimedean

namespace ArithCoh.Deligne.A06.T3

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)

/-- **Classical input: Grothendieck relative duality over `𝓞_K` in degree one, trace form.**

For `f : X → Spec 𝓞_K`, if `H¹(X, 𝒪)` is torsion-free (cohomological flatness in degree 0), then
`H¹(X, ω_{X/𝓞_K})` is torsion-free and the trace `H¹(X, ω) → 𝓞_K` is surjective. This is
`R¹f_*ω ≅ (f_*𝒪)^∨` from `Rf_*ω[1] ≅ RHom(Rf_*𝒪, 𝓞_K)` (Hartshorne III.11 / Conrad,
*Grothendieck duality and base change*), and it is **not proved in this repository**.

Proving it needs four things: base change of `H¹(ω)` to the special fibres, Serre duality on each
fibre `X_v` over the finite field `k(v)`, cohomological flatness, and a trace that is nonzero modulo
every `v`. See "Handoff after T3" in `docs/DELIGNE_FORMALIZATION_STATUS.md`. -/
def RelativeDualityTrace : Prop :=
  Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) (SheafOfModules.unit C.X.ringCatSheaf) 1) →
    Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) (omegaAdj C) 1) ∧
    ∃ t : HR (baseHom C.f) (omegaAdj C) 1 →ₗ[𝓞 K] 𝓞 K, Function.Surjective t

variable (σ : K →+* ℂ) [IsIntegral C.X]
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (e : complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C) ≅
    (complexFibreMap C.toProjectiveFlatRelativeCurve σ).kaehler)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

include hGI hSmooth e in
/-- **Target 3 (3a) from the classical input `RelativeDualityTrace`.** The rank is proved
(`h1Omega_finrank_eq_one`), and `b0`/`b1` are FRR's `arithmeticPointH0/H1`. -/
theorem h1OmegaDualTarget_of_relativeDuality
    (b0 : letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra;
      (ℂ ⊗[𝓞 K] HR (baseHom C.f) O 0) ≃ₗ[ℂ]
        HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 0)
    (b1 : letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra;
      (ℂ ⊗[𝓞 K] HR (baseHom C.f) (omegaAdj C) 1) ≃ₗ[ℂ]
        HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) 1)
    (hRD : RelativeDualityTrace C) :
    H1OmegaDualTarget C :=
  h1OmegaDualTarget_of_surjectiveTrace C σ hGI hSmooth e b0 b1 hRD

end ArithCoh.Deligne.A06.T3
