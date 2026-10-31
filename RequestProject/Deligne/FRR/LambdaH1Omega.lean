import RequestProject.Deligne.A06T3Classical
import RequestProject.PNCohomology.CohomologyIsoCore
import RequestProject.Deligne.FRR.LambdaDetAlgebra
/-! # § Lambda (worker wF3), part C: `H¹(X, ω) ≅ 𝓞_K` by the trace, and `λ(RΓ(ω̂))` has lattice `det H⁰`

From the named classical input `ArithCoh.Deligne.A06.T3.RelativeDualityTrace C` (A06, commit
782782eb1; **not proved**, kept as a named input) and A06's proved `h1Omega_finrank_eq_one`:
* `frrLambdaTrace`: the trace `H¹(X, ω) → 𝓞_K` of the named input; `frrLambdaTrace_bijective`
  (surjective + torsion-free + rank one, `bijective_of_surjective_of_finrank_eq_one`);
* **`frrLambdaH1OmegaEquiv : H¹(X, ω) ≃ₗ[𝓞_K] 𝓞_K`** (the trace), and `frrLambdaH1Equiv eL` for any
  `eL : L ≅ omegaAdj C` (FRR: `faltingsCanonicalEOmegaHat X : O(ω̂) ≅ omegaAdj`);
* **`frrLambda_omega_lattice`**: FRR's lattice `𝔡(H⁰)·𝔡(H¹)⁻¹·𝔱(H¹)·𝔱(H⁰)⁻¹` of `λ(RΓ(X, L))` is
  `𝔡(H⁰)·(u)⁻¹`, `u = det_{b₁}(1 ⊗ g)`, `g = (frrLambdaH1Equiv eL)⁻¹ 1` the class of trace `1`.

Frame arguments (explicit, FRR's): `σ`, `e = omegaAdjKaehlerIso C σ hSmooth`,
`b0 = arithmeticPointH0 C₀ σ 𝒪 _`, `b1 = arithmeticPointH1 C₀ σ (omegaAdj C) _`.

**Premise `hCF`** (`H¹(X, 𝒪)` torsion-free): this is the hypothesis of `RelativeDualityTrace` itself
(as stated in A06), not a new input. It is genuinely needed: by duality `H¹(X, ω)_tors` is dual to
`H¹(X, 𝒪)_tors`, so without it `H¹(X, ω) ≇ 𝓞_K`. It is cohomological flatness in degree `0`
(`h⁰(X_v, 𝒪) = 1` for all `v`); it is not proved in this repository (see docs/FALTINGS_FRR_ROWS.md § Lambda).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct nonZeroDivisors
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Deligne.A06.T3

namespace ArithCoh.Deligne.FRR

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [IsIntegral C.X] (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (e : complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C) ≅
    (complexFibreMap C.toProjectiveFlatRelativeCurve σ).kaehler)
  (b0 : letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra;
      (ℂ ⊗[𝓞 K] HR (baseHom C.f) (SheafOfModules.unit C.X.ringCatSheaf) 0) ≃ₗ[ℂ]
        HR (baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ))
          (complexLine C.toProjectiveFlatRelativeCurve σ (SheafOfModules.unit C.X.ringCatSheaf)) 0)
  (b1 : letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra;
      (ℂ ⊗[𝓞 K] HR (baseHom C.f) (omegaAdj C) 1) ≃ₗ[ℂ]
        HR (baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ))
          (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) 1)
  (hRD : RelativeDualityTrace C)
  (hCF : Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) (SheafOfModules.unit C.X.ringCatSheaf) 1))

/-- The trace `H¹(X, ω) → 𝓞_K` supplied by the named input. -/
def frrLambdaTrace : HR (baseHom C.f) (omegaAdj C) 1 →ₗ[𝓞 K] 𝓞 K :=
  (hRD hCF).2.choose

theorem frrLambdaTrace_surjective : Function.Surjective (frrLambdaTrace C hRD hCF) :=
  (hRD hCF).2.choose_spec

include hGI hSmooth e b0 b1 in
theorem frrLambdaTrace_bijective : Function.Bijective (frrLambdaTrace C hRD hCF) := by
  haveI := h1Omega_finite C
  haveI := (hRD hCF).1
  exact bijective_of_surjective_of_finrank_eq_one (h1Omega_finrank_eq_one C σ hGI hSmooth e b0 b1)
    _ (frrLambdaTrace_surjective C hRD hCF)

/-- **`H¹(X, ω) ≅ 𝓞_K` by the trace.** -/
def frrLambdaH1OmegaEquiv : HR (baseHom C.f) (omegaAdj C) 1 ≃ₗ[𝓞 K] 𝓞 K :=
  LinearEquiv.ofBijective (frrLambdaTrace C hRD hCF)
    (frrLambdaTrace_bijective C σ hGI hSmooth e b0 b1 hRD hCF)

theorem frrLambdaH1OmegaEquiv_apply (x : HR (baseHom C.f) (omegaAdj C) 1) :
    frrLambdaH1OmegaEquiv C σ hGI hSmooth e b0 b1 hRD hCF x = frrLambdaTrace C hRD hCF x := rfl

/-- The same for any `L ≅ ω` (FRR: `O(ω̂) ≅ omegaAdj`, `faltingsCanonicalEOmegaHat`). -/
def frrLambdaH1Equiv {L : C.X.Modules} (eL : L ≅ omegaAdj C) :
    HR (baseHom C.f) L 1 ≃ₗ[𝓞 K] 𝓞 K :=
  (ArithCoh.PNCoh.HR_linearEquiv_of_iso (baseHom C.f) eL 1).trans
    (frrLambdaH1OmegaEquiv C σ hGI hSmooth e b0 b1 hRD hCF)

theorem frrLambdaH1Equiv_symm_one_trace {L : C.X.Modules} (eL : L ≅ omegaAdj C) :
    frrLambdaTrace C hRD hCF (ArithCoh.PNCoh.HR_linearEquiv_of_iso (baseHom C.f) eL 1
      ((frrLambdaH1Equiv C σ hGI hSmooth e b0 b1 hRD hCF eL).symm 1)) = 1 := by
  have := (frrLambdaH1Equiv C σ hGI hSmooth e b0 b1 hRD hCF eL).apply_symm_apply 1
  exact this


/-- **Item 1, lattice form, at the cohomology of any `L ≅ ω`**: FRR's
`𝔡(H⁰)·𝔡(H¹)⁻¹·𝔱(H¹)·𝔱(H⁰)⁻¹` is `𝔡(H⁰)·(u)⁻¹`, `u = det_{b₁}(1 ⊗ g)`, `g ∈ H¹(X, L)` the class of
trace `1`. -/
theorem frrLambda_omega_lattice {L : C.X.Modules} (eL : L ≅ omegaAdj C)
    [Module.Finite (𝓞 K) (HR (baseHom C.f) L 0)] [Module.Finite (𝓞 K) (HR (baseHom C.f) L 1)]
    [Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) L 0)] {n0 n1 : ℕ}
    (c0 : Module.Basis (Fin n0) K (K ⊗[𝓞 K] HR (baseHom C.f) L 0))
    (c1 : Module.Basis (Fin n1) K (K ⊗[𝓞 K] HR (baseHom C.f) L 1)) (t0 t1 : Ideal (𝓞 K))
    (ht0 : Ideal.absNorm t0 = Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 0)))
    (ht1 : Ideal.absNorm t1 = Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 1))) :
    ((frrLambdaFrac (ArithCoh.SerreLambda.IntegralDeterminantData.ofBasis (𝓞 K) K _ c0).lattice :
          FractionalIdeal (𝓞 K)⁰ K) *
        ((frrLambdaFrac (ArithCoh.SerreLambda.IntegralDeterminantData.ofBasis (𝓞 K) K _ c1).lattice)⁻¹ :
          (FractionalIdeal (𝓞 K)⁰ K)ˣ)) *
      (t1 : FractionalIdeal (𝓞 K)⁰ K) * (t0 : FractionalIdeal (𝓞 K)⁰ K)⁻¹ =
    (frrLambdaFrac (ArithCoh.SerreLambda.IntegralDeterminantData.ofBasis (𝓞 K) K _ c0).lattice :
        FractionalIdeal (𝓞 K)⁰ K) *
      FractionalIdeal.spanSingleton (𝓞 K)⁰
        (frrLambdaGenCoord (frrLambdaH1Equiv C σ hGI hSmooth e b0 b1 hRD hCF eL) c1)⁻¹ :=
  frrLambda_lattice_of_h1Equiv c0 c1 t0 t1 ht0 ht1 _
end ArithCoh.Deligne.FRR
