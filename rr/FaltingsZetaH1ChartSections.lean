import FaltingsZetaDualOrdersK                    -- this worker (uncompiled): frrZ_hdual_of_h1, frrZI0/I1/I01
import FaltingsRiemannRochBaseChange              -- FRR: arithmeticPointH1
import RequestProject.Deligne.FRR.A02GenusOne     -- frrA02G_finrank_tower
import RequestProject.Deligne.FRR.ZKChartCover    -- compiled core, milestone Z15U: frrZK_complexH1_finrank

/-! # Row Z15 `hdual`, (R3) steps 1, 2, 6 on FRR's surface (worker wF1, session 16)

SOURCE ONLY / UNCOMPILED here. Compiled cores: Z15U (`frrZK_complexH1Equiv`, (R3) step 2), Z15T (step 6).

* **`frrZ_h1_of_chartSections`**: for any `A06.ChartSections` model of `complexLine C σ O(D)` on the charts
  `W₀ = frrZKW0`, `W₁ = frrZKW1` of `X_σ` with `Mᵢ = ℂ ⊗_K Iᵢ(D)`, `M₀₁ = ℂ ⊗_K I₀₁(D)`, `rᵢ = (inclusion).baseChange ℂ`,
  `faltingsZetaH1 D = dim_K I₀₁ ⧸ (I₀ + I₁)` (step 1: `originalHRRank` is `dim_K (K ⊗ H¹)` `= dim_ℂ (ℂ ⊗ H¹)`
  (`frrA02G_finrank_tower`) `= dim_ℂ H¹(X_σ, L_σ)` (`arithmeticPointH1`, `RR.divisorSheaf_locallyRankOne`); step 2:
  `frrZK_complexH1_finrank`; step 6: `frrZ_h1_lattice_baseChange`);
* **`frrZ_hdual_of_chartSections`**: FRR's `hdual` (with `κ = frrZKappaFRR`) from such a model for every `D` and FRR cover;
  `frrZetaFacts_of_chartSections`. The only remaining input is the model itself ((R3) steps 3–5).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module IntermediateField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Calculus ArithCoh.Archimedean.H1BaseChange
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
open ArithCoh.Deligne ArithCoh.Deligne.FRR ArithCoh.Deligne.A06 ArithCoh.RelativeCanonical
open scoped Classical TensorProduct

namespace ArithCoh.Faltings.Zeta
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (hGI : GeometricallyIrreducible (genericFibreMap C))

attribute [local instance] frrZConstAlgebra frrZConstAlgebraK

/-- The (R3) model on `X_σ` for `O(D)`: chart sections `ℂ ⊗_K Iᵢ(D)` with restrictions `inclusion ⊗ ℂ`. -/
abbrev FrrZChartModel (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) : Type :=
  letI : Algebra K ℂ := σ.toAlgebra
  ChartSections (baseHom (complexFibreMap C σ))
    (complexLine C σ (RR.divisorSheaf C hregular hdim (includeFinite (RR.Prime C) (InfinitePlace K) d)))
    (frrZKW0 C σ hSmooth) (frrZKW1 C σ hSmooth)
    ((Submodule.inclusion (frrZI0_le_I01 C hregular hdim σ hSmooth hGI d hxV B)).baseChange ℂ)
    ((Submodule.inclusion (frrZI1_le_I01 C hregular hdim σ hSmooth hGI d hxV B)).baseChange ℂ)

/-- **(R3) from a chart model**: `h¹(D) = dim_K I₀₁(D) ⧸ (I₀(D) + I₁(D))`. -/
theorem frrZ_h1_of_chartSections (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x))
    (S : FrrZChartModel C hregular hdim σ hSmooth hGI d hxV B) :
    faltingsZetaH1 C hregular hdim d =
      finrank K (frrZI01 C hregular hdim σ hSmooth hGI d hxV B ⧸
        (frrZI0 C hregular hdim σ hSmooth hGI d hxV B ⊔ frrZI1 C hregular hdim σ hSmooth hGI d hxV B).comap
          (frrZI01 C hregular hdim σ hSmooth hGI d hxV B).subtype) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  haveI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hL := RR.divisorSheaf_locallyRankOne C hregular hdim (includeFinite (RR.Prime C) (InfinitePlace K) d)
  calc faltingsZetaH1 C hregular hdim d
      = finrank K (K ⊗[𝓞 K] HR (baseHom C.f)
          (RR.divisorSheaf C hregular hdim (includeFinite (RR.Prime C) (InfinitePlace K) d)) 1) := rfl
    _ = finrank ℂ (ℂ ⊗[𝓞 K] HR (baseHom C.f)
          (RR.divisorSheaf C hregular hdim (includeFinite (RR.Prime C) (InfinitePlace K) d)) 1) :=
        (frrA02G_finrank_tower (𝓞 K) K ℂ _).symm
    _ = finrank ℂ (HR (baseHom (complexFibreMap C σ)) (complexLine C σ
          (RR.divisorSheaf C hregular hdim (includeFinite (RR.Prime C) (InfinitePlace K) d))) 1) :=
        (arithmeticPointH1 C σ _ hL).finrank_eq
    _ = _ := frrZK_complexH1_finrank _ hL S
    _ = _ := frrZ_h1_lattice_baseChange C hregular hdim σ hSmooth hGI d hxV B

/-- **FRR's `hdual` from the (R3) chart models** (`κ = frrZKappaFRR`; (R4) is `frrZ_hD0`). -/
theorem frrZ_hdual_of_chartSections
    (hS : ∀ (d : RR.Prime C →₀ ℤ) (V : C.X → C.X.Opens) (hxV : ∀ x, x ∈ V x)
      (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)),
      FrrZChartModel C hregular hdim σ hSmooth hGI d hxV B) :
    ∀ d, faltingsZetaH1 C hregular hdim d =
      faltingsZetaH0 C hregular hdim (frrZKappaFRR C hregular hdim σ hSmooth hGI - d) :=
  frrZ_hdual_of_h1 C hregular hdim σ hSmooth hGI fun d V hxV B =>
    frrZ_h1_of_chartSections C hregular hdim σ hSmooth hGI d hxV B (hS d V hxV B)

/-- `FaltingsZetaGenericCurveFacts` from the (R3) chart models. -/
theorem frrZetaFacts_of_chartSections
    (hS : ∀ (d : RR.Prime C →₀ ℤ) (V : C.X → C.X.Opens) (hxV : ∀ x, x ∈ V x)
      (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)),
      FrrZChartModel C hregular hdim σ hSmooth hGI d hxV B) :
    FaltingsZetaGenericCurveFacts C hregular hdim :=
  frrZetaFacts_of_dual C hregular hdim σ hSmooth hGI _
    (frrZ_hdual_of_chartSections C hregular hdim σ hSmooth hGI hS)

end ArithCoh.Faltings.Zeta
