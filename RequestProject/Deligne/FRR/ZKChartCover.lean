import RequestProject.Deligne.FRR.ZKChart
import RequestProject.Deligne.FRR.ZGenericFibre
import RequestProject.Deligne.TwoChartHR
import RequestProject.ProjectiveFiniteness.AffineQuasicoherent
import RequestProject.ClosedImmersion.FiniteLineBundleAtlasCore
import RequestProject.ClosedImmersion.LineBundleCoherence
import RequestProject.RelativeCanonical.LocalLineFramesCore

/-! # Row Z15 `hdual` (R3) step 2 and (R4)(G4): the charts of `X_σ`, horizontal primes on the charts (worker wF1)

Mathlib + A06 + our tree (no FRR closure).
* `frrZKW0`, `frrZKW1`: `Wᵢ = X_σ ×_{X_K} Uᵢ` (`complexFibreToGeneric⁻¹ Uᵢ`), affine (`frrZKW0_affine`, `frrZKW1_affine`:
  `complexFibreToGeneric` is affine, base change of `Spec ℂ → Spec K`); `X_σ` is quasi-compact;
* `frrZ_complexLine_isQuasicoherent`: `complexLine C σ L` is quasicoherent for locally rank-one `L` (finite affine atlas);
* **`frrZK_complexH1Equiv`** ((R3) step 2): for any `ChartSections` model `(r₀, r₁)` of `complexLine L` on `W₀`, `W₁`,
  `HR(X_σ, complexLine L, 1) ≃ₗ[ℂ] coker(cech2 r₀ r₁)` (A06 `hr1Equiv`; `H¹(Wᵢ, L_σ) = 0` by
  `affine_Hq_subsingleton_of_isQuasicoherent`), `frrZK_complexH1_finrank`;
* **`frrZK_horizontal_mem_chart`** ((G4)): a point of `X` over `⊥ ∈ Spec 𝓞_K` lies on `V₀` or `V₁` (it is `ι x`,
  `x ∈ U₀ ⊔ U₁ = X_K`, `Uᵢ = ι⁻¹ Vᵢ`).
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.SheafCoh ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Deligne.A06

namespace ArithCoh.Deligne.FRR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

/-- `W₀ = X_σ ×_{X_K} U₀`. -/
abbrev frrZKW0 : (complexFibre C σ).Opens := complexFibreToGeneric C σ ⁻¹ᵁ (frrZKChart C σ hSmooth).U

/-- `W₁ = X_σ ×_{X_K} U₁`. -/
abbrev frrZKW1 : (complexFibre C σ).Opens := complexFibreToGeneric C σ ⁻¹ᵁ (frrZKChart C σ hSmooth).V

instance frrZ_complexFibreToGeneric_isAffineHom : IsAffineHom (complexFibreToGeneric C σ) :=
  MorphismProperty.pullback_fst _ _ inferInstance

theorem frrZKW0_affine : IsAffineOpen (frrZKW0 C σ hSmooth) :=
  (frrZKChart C σ hSmooth).affU.preimage _

theorem frrZKW1_affine : IsAffineOpen (frrZKW1 C σ hSmooth) :=
  (frrZKChart C σ hSmooth).affV.preimage _

instance frrZ_complexFibre_compactSpace : CompactSpace (complexFibre C σ) := by
  haveI := complexFibreMap_isProper C σ
  exact QuasiCompact.compactSpace_of_compactSpace (complexFibreMap C σ)

theorem frrZ_complexLine_isQuasicoherent (L : C.X.Modules) (hL : LocallyRankOne L) :
    (complexLine C σ L).IsQuasicoherent :=
  have ⟨_, ⟨A⟩⟩ := ArithCoh.ClosedImmersion.exists_finiteAffineAtlas _
    (ArithCoh.SerreLambda.localFrames_of_locallyRankOne _ (complexLine_locallyRankOne C σ L hL))
  ArithCoh.ClosedImmersion.lineBundle_isQuasicoherent A

variable {C σ hSmooth}

/-- **(R3) step 2**: `H¹(X_σ, L_σ) ≃ₗ[ℂ] coker(M₀ × M₁ → M₀₁)` for any model of the chart sections on `W₀`, `W₁`. -/
def frrZK_complexH1Equiv (L : C.X.Modules) (hL : LocallyRankOne L)
    {M0 M1 M01 : Type} [AddCommGroup M0] [Module ℂ M0] [AddCommGroup M1] [Module ℂ M1]
    [AddCommGroup M01] [Module ℂ M01] {r0 : M0 →ₗ[ℂ] M01} {r1 : M1 →ₗ[ℂ] M01}
    (S : ChartSections (baseHom (complexFibreMap C σ)) (complexLine C σ L) (frrZKW0 C σ hSmooth)
      (frrZKW1 C σ hSmooth) r0 r1) :
    HR (baseHom (complexFibreMap C σ)) (complexLine C σ L) 1 ≃ₗ[ℂ] (M01 ⧸ LinearMap.range (cech2 r0 r1)) :=
  haveI := frrZ_complexLine_isQuasicoherent C σ L hL
  hr1Equiv (frrZKChart_complex_sup C σ hSmooth)
    (ArithCoh.ProjectiveFiniteness.affine_Hq_subsingleton_of_isQuasicoherent _ (frrZKW0_affine C σ hSmooth) 1 one_pos)
    (ArithCoh.ProjectiveFiniteness.affine_Hq_subsingleton_of_isQuasicoherent _ (frrZKW1_affine C σ hSmooth) 1 one_pos) S

theorem frrZK_complexH1_finrank (L : C.X.Modules) (hL : LocallyRankOne L)
    {M0 M1 M01 : Type} [AddCommGroup M0] [Module ℂ M0] [AddCommGroup M1] [Module ℂ M1]
    [AddCommGroup M01] [Module ℂ M01] {r0 : M0 →ₗ[ℂ] M01} {r1 : M1 →ₗ[ℂ] M01}
    (S : ChartSections (baseHom (complexFibreMap C σ)) (complexLine C σ L) (frrZKW0 C σ hSmooth)
      (frrZKW1 C σ hSmooth) r0 r1) :
    Module.finrank ℂ (HR (baseHom (complexFibreMap C σ)) (complexLine C σ L) 1) =
      Module.finrank ℂ (M01 ⧸ LinearMap.range (cech2 r0 r1)) :=
  (frrZK_complexH1Equiv L hL S).finrank_eq

variable (C σ hSmooth)

/-- **(G4)** Every point of `X` over the generic point of `Spec 𝓞_K` lies on `V₀` or on `V₁`. -/
theorem frrZK_horizontal_mem_chart (q : C.X) (hq : (C.f q).asIdeal = ⊥) :
    q ∈ frrZKChartV0 C σ hSmooth ∨ q ∈ frrZKChartV1 C σ hSmooth := by
  have hq' : q ∈ Set.range (genericFibreι C) := by
    change q ∈ Set.range (frrZGenFibι K C.f)
    rw [frrZ_genericFibre_range]
    exact PrimeSpectrum.ext hq
  obtain ⟨x, rfl⟩ := hq'
  have hx : x ∈ (frrZKChart C σ hSmooth).U ⊔ (frrZKChart C σ hSmooth).V := (frrZKChart C σ hSmooth).sup ▸ trivial
  rw [frrZKChart_U, frrZKChart_V] at hx
  exact (TopologicalSpace.Opens.mem_sup).mp hx

end ArithCoh.Deligne.FRR
