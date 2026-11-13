import FaltingsZetaR3Geom
import RequestProject.Deligne.FRR.ZR3ChartBase

/-! # Row Z15 `hdual` (R3) steps 3–5: the two-chart model of `H¹(X_σ, L_σ)` by `ℂ ⊗_K K·L_{Vᵢ}(φ)` (worker wF1)

For a line bundle `L ≅ chartModule V g` with local equations `φ` (FRR: `frrCanonicalRep_divisorSheaf`), affine opens
`V₀`, `V₁`, `V₀ ⊓ V₁` of `X` through the generic point, and `Wᵢ = X_σ ×_X Vᵢ`:
`aᵢ = (ℂ ⊗ frrR3ChartGen) ∘ frrR3Geom : Γ(Wᵢ, L_σ) ≃ₗ[ℂ] ℂ ⊗_K K·L_{Vᵢ}(φ)`, and restriction is `ℂ ⊗ (inclusion)`
(`frrR3Geom_res`, `frrR3ChartGen_natural`). **`frrR3ChartSections`**: an A06 `ChartSections` on `W₀`, `W₁`.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
open AlgebraicGeometry CategoryTheory Opposite NumberField
open scoped TensorProduct
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Deligne.FRR
open ArithCoh.Deligne.A06 ArithCoh.Archimedean.H1BaseChange ArithCoh.Geom

namespace ArithCoh.Faltings.Zeta
variable {K : Type} [Field K] [NumberField K] {C : ProjectiveFlatRelativeCurve K} [IsIntegral C.X] {σ : K →+* ℂ}
  {L : C.X.Modules} (hL : LocallyRankOne L)
  {ι : Type} {V : ι → C.X.Opens} (hV : ∀ i, genericPoint C.X ∈ V i) {g : ChartCocycle V}
  {φ : ι → C.X.functionFieldˣ}
  (hg : ∀ i j, frrZGerm (V i ⊓ V j) ⟨hV i, hV j⟩ (g.transition i j) * (φ j : C.X.functionField) = φ i)
  [Algebra (𝓞 K) C.X.functionField] [Algebra K C.X.functionField] [IsScalarTower (𝓞 K) K C.X.functionField]
  (hR : ∀ r, algebraMap (𝓞 K) C.X.functionField r = frrZGerm ⊤ trivial (baseHom C.f r))
  (e : L ≅ chartModule V g) (i₀ : ι)

omit [Algebra K C.X.functionField] [IsScalarTower (𝓞 K) K C.X.functionField] in
include hR in
/-- `𝓞_K → Γ(X, W)` (the structure algebra) lifts the constants. -/
theorem frrR3_hρ {W : C.X.Opens} (hW : genericPoint C.X ∈ W) (r : 𝓞 K) :
    frrZGerm W hW (letI := C.f.sectionsAlgebra W; algebraMap (𝓞 K) Γ(C.X, W) r) =
      algebraMap (𝓞 K) C.X.functionField r := by
  rw [hR, ← frrZGerm_res le_top hW]
  congr 1

/-- `Iᵂ = K·L_W(φ)`. -/
abbrev frrR3I {W : C.X.Opens} (hW : genericPoint C.X ∈ W) : Submodule K C.X.functionField :=
  Submodule.span K (frrZRatOnR V hV (baseHom C.f) hR hW φ : Set C.X.functionField)

include hL in
/-- **`aᵂ : Γ(X_σ ×_X W, L_σ) ≃ₗ[ℂ] ℂ ⊗_K K·L_W(φ)`**. -/
def frrR3ChartA {W : C.X.Opens} (hWa : IsAffineOpen W) (hW : genericPoint C.X ∈ W) :
    letI : Algebra K ℂ := σ.toAlgebra
    RSec (baseAction (baseHom (complexFibreMap C σ)) (complexLine C σ L)) (frrR3W C σ W) ≃ₗ[ℂ]
      ℂ ⊗[K] frrR3I hV hR (φ := φ) hW :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI := C.f.sectionsAlgebra W
  letI : Module (𝓞 K) Γ(L, W) := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, W))
  (frrR3Geom (σ := σ) hL hWa).trans (LinearEquiv.baseChange K ℂ _ _
    (frrR3ChartGen hV hg (baseHom C.f) hR e i₀ hW (algebraMap (𝓞 K) Γ(C.X, W)) (frrR3_hρ hR hW)))

/-- **Restriction is `ℂ ⊗ (Iᵂ ⊆ Iᵂ')`.** -/
theorem frrR3ChartA_res {W W' : C.X.Opens} (hWa : IsAffineOpen W) (hWa' : IsAffineOpen W') (h : W' ≤ W)
    (hW : genericPoint C.X ∈ W) (hW' : genericPoint C.X ∈ W') (hI : frrR3I hV hR (φ := φ) hW ≤ frrR3I hV hR (φ := φ) hW')
    (s : RSec (baseAction (baseHom (complexFibreMap C σ)) (complexLine C σ L)) (frrR3W C σ W)) :
    letI : Algebra K ℂ := σ.toAlgebra
    frrR3ChartA hL hV hg hR e i₀ hWa' hW' (sres (modAb (complexLine C σ L))
        ((complexFibreToGeneric C σ).preimage_mono ((genericFibreι C).preimage_mono h)) s) =
      (Submodule.inclusion hI).baseChange ℂ (frrR3ChartA hL hV hg hR e i₀ hWa hW s) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI := C.f.sectionsAlgebra W
  letI := C.f.sectionsAlgebra W'
  letI : Module (𝓞 K) Γ(L, W) := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, W))
  letI : Module (𝓞 K) Γ(L, W') := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, W'))
  change LinearEquiv.baseChange K ℂ _ _ _ (frrR3Geom hL hWa' (sres _ _ s)) =
    (Submodule.inclusion hI).baseChange ℂ (LinearEquiv.baseChange K ℂ _ _ _ (frrR3Geom hL hWa s))
  rw [frrR3Geom_res hL hWa hWa' h]
  induction frrR3Geom hL hWa s using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c x =>
    rw [LinearMap.lTensor_tmul, LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul,
      LinearMap.baseChange_eq_ltensor, frrR3ChartGen_natural hV hg (baseHom C.f) hR e i₀ h hW hW' _ _
        (frrR3_hρ hR hW) (frrR3_hρ hR hW') _ (baseLinearSectionRestriction_apply C.f L h) hI]

include hL hg in
/-- **The (R3) chart model**: `ChartSections` of `L_σ` on `W₀ = X_σ ×_X V₀`, `W₁ = X_σ ×_X V₁` with
`Mᵢ = ℂ ⊗_K K·L_{Vᵢ}(φ)`, `M₀₁ = ℂ ⊗_K K·L_{V₀ ⊓ V₁}(φ)` and `rᵢ = ℂ ⊗ inclusion`. -/
def frrR3ChartSections {V₀ V₁ : C.X.Opens} (ha0 : IsAffineOpen V₀) (ha1 : IsAffineOpen V₁)
    (ha01 : IsAffineOpen (V₀ ⊓ V₁)) (hη0 : genericPoint C.X ∈ V₀) (hη1 : genericPoint C.X ∈ V₁)
    (h0 : frrR3I hV hR (φ := φ) hη0 ≤ frrR3I hV hR (φ := φ) (W := V₀ ⊓ V₁) ⟨hη0, hη1⟩)
    (h1 : frrR3I hV hR (φ := φ) hη1 ≤ frrR3I hV hR (φ := φ) (W := V₀ ⊓ V₁) ⟨hη0, hη1⟩)
    {W₀ W₁ : (complexFibre C σ).Opens} (hW₀ : W₀ = frrR3W C σ V₀) (hW₁ : W₁ = frrR3W C σ V₁) :
    letI : Algebra K ℂ := σ.toAlgebra
    ChartSections (baseHom (complexFibreMap C σ)) (complexLine C σ L) W₀ W₁
      ((Submodule.inclusion h0).baseChange ℂ) ((Submodule.inclusion h1).baseChange ℂ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  subst hW₀ hW₁
  exact
    { a0 := frrR3ChartA hL hV hg hR e i₀ ha0 hη0
      a1 := frrR3ChartA hL hV hg hR e i₀ ha1 hη1
      a01 := frrR3ChartA hL hV hg hR e i₀ ha01 ⟨hη0, hη1⟩
      h0 := fun s => frrR3ChartA_res hL hV hg hR e i₀ ha0 ha01 inf_le_left hη0 _ h0 s
      h1 := fun s => frrR3ChartA_res hL hV hg hR e i₀ ha1 ha01 inf_le_right hη1 _ h1 s }

end ArithCoh.Faltings.Zeta
