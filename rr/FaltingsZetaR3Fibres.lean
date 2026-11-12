import FaltingsZetaR3Rectangle
import RequestProject.Deligne.FRR.ZR3Fibres
import RequestProject.Deligne.TwoChartHR

/-! # Row Z15 `hdual` (R3) step 3: sections of `L_σ` on `X_σ ×_X V` as `ℂ ⊗_K K ⊗_{𝓞_K} Γ(V, L)` (worker wF1)

For an affine open `V ⊆ X` and `L` locally rank one, with `U_V = X_K ×_X V` and `W_V = X_σ ×_{X_K} U_V`:
* `frrR3G2 : K ⊗_{𝓞_K} Γ(V, L) ≃ₗ[K] Γ(U_V, L_K)` (FRR rectangle comparison for `Spec K → Spec 𝓞_K`);
* `frrR3G1 : ℂ ⊗_K Γ(U, L_K) ≃ₗ[ℂ] Γ(X_σ ×_{X_K} U, pullback L_K)` (the same for `Spec ℂ → Spec K`, `σ`);
* `frrR3SecIso`: `complexLineIteratedPullbackIso` on sections, `ℂ`-linearly for A06's base action;
* **`frrR3Geom : Γ(W_V, L_σ) ≃ₗ[ℂ] ℂ ⊗_K (K ⊗_{𝓞_K} Γ(V, L))`** and **`frrR3Geom_res`** (restriction to `V' ≤ V` is
  `ℂ ⊗ K ⊗ res`), from FRR's `tensorModuleEquiv_restrict_curve` twice.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open scoped TensorProduct
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Deligne.FRR
open ArithCoh.Archimedean.H1BaseChange ArithCoh.Archimedean.H1BaseChange.RelativeRectangle

namespace ArithCoh.Faltings.Zeta
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (L : C.X.Modules) (hL : LocallyRankOne L)

/-- `K ≃+* Γ(Spec K, ⊤)`. -/
abbrev frrR3PsiK : K ≃+* Γ(Spec (CommRingCat.of K), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm

/-- `ℂ ≃+* Γ(Spec ℂ, ⊤)`. -/
abbrev frrR3PsiC : ℂ ≃+* Γ(Spec (CommRingCat.of ℂ), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.symm

omit [NumberField K] in
theorem frrR3_hψK (r : 𝓞 K) : frrR3PsiK (algebraMap (𝓞 K) K r) =
    (letI := (genericBaseMap K).sectionsAlgebra ⊤; algebraMap (𝓞 K) Γ(Spec (CommRingCat.of K), ⊤) r) :=
  (frrR3_spec_sectionsAlgebra (algebraMap (𝓞 K) K) r).symm

omit [NumberField K] in
theorem frrR3_hψC (k : K) : (letI : Algebra K ℂ := σ.toAlgebra; frrR3PsiC (algebraMap K ℂ k)) =
    (letI := (complexEmbeddingMap K σ).sectionsAlgebra ⊤; algebraMap K Γ(Spec (CommRingCat.of ℂ), ⊤) k) :=
  (frrR3_spec_sectionsAlgebra σ k).symm

theorem frrR3_rect_generic (V : C.X.Opens) :
    rectangle C.f (genericBaseMap K) V ⊤ = genericFibreι C ⁻¹ᵁ V := by
  rw [rectangle, Scheme.Hom.preimage_top, inf_top_eq]; rfl

theorem frrR3_rect_complex (U : (genericFibre C).Opens) :
    rectangle (genericFibreMap C) (complexEmbeddingMap K σ) U ⊤ = complexFibreToGeneric C σ ⁻¹ᵁ U := by
  rw [rectangle, Scheme.Hom.preimage_top, inf_top_eq]; rfl

include hL in
/-- **`K ⊗_{𝓞_K} Γ(V, L) ≃ₗ[K] Γ(X_K ×_X V, L_K)`**. -/
def frrR3G2 {V : C.X.Opens} (hV : IsAffineOpen V) :
    letI := C.f.sectionsAlgebra V
    letI : Module (𝓞 K) Γ(L, V) := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, V))
    letI := (genericFibreMap C).sectionsAlgebra (genericFibreι C ⁻¹ᵁ V)
    letI : Module K Γ(genericLine C L, genericFibreι C ⁻¹ᵁ V) :=
      Module.compHom _ (algebraMap K Γ(genericFibre C, genericFibreι C ⁻¹ᵁ V))
    K ⊗[𝓞 K] Γ(L, V) ≃ₗ[K] Γ(genericLine C L, genericFibreι C ⁻¹ᵁ V) :=
  haveI := frrR3_restrict_isQuasicoherent L hL hV
  frrR3Tensor C.f (genericBaseMap K) K (frrR3PsiK (K := K)) (isAffineOpen_top _) L hV (frrR3_hψK (K := K))
    (frrR3_rect_generic C V)

include hL in
/-- **`ℂ ⊗_K Γ(U, L_K) ≃ₗ[ℂ] Γ(X_σ ×_{X_K} U, pullback L_K)`**. -/
def frrR3G1 {U : (genericFibre C).Opens} (hU : IsAffineOpen U) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI := (genericFibreMap C).sectionsAlgebra U
    letI : Module K Γ(genericLine C L, U) := Module.compHom _ (algebraMap K Γ(genericFibre C, U))
    letI : Module ℂ Γ(coefficient (genericFibreMap C) (complexEmbeddingMap K σ) (genericLine C L),
        complexFibreToGeneric C σ ⁻¹ᵁ U) :=
      Module.compHom _ (frrR3ScalarHom (genericFibreMap C) (complexEmbeddingMap K σ) ℂ frrR3PsiC
        (complexFibreToGeneric C σ ⁻¹ᵁ U))
    ℂ ⊗[K] Γ(genericLine C L, U) ≃ₗ[ℂ]
      Γ(coefficient (genericFibreMap C) (complexEmbeddingMap K σ) (genericLine C L), complexFibreToGeneric C σ ⁻¹ᵁ U) :=
  letI : Algebra K ℂ := σ.toAlgebra
  haveI := frrR3_restrict_isQuasicoherent (genericLine C L) (genericLine_locallyRankOne C L hL) hU
  frrR3Tensor (genericFibreMap C) (complexEmbeddingMap K σ) ℂ frrR3PsiC (isAffineOpen_top _) (genericLine C L) hU
    (frrR3_hψC σ) (frrR3_rect_complex C σ U)

/-- `complexLineIteratedPullbackIso` on sections over `W`, `ℂ`-linearly. -/
def frrR3SecIso (W : (complexFibre C σ).Opens) :
    letI : Module ℂ Γ(coefficient (genericFibreMap C) (complexEmbeddingMap K σ) (genericLine C L), W) :=
      Module.compHom _ (frrR3ScalarHom (genericFibreMap C) (complexEmbeddingMap K σ) ℂ frrR3PsiC W)
    Γ(coefficient (genericFibreMap C) (complexEmbeddingMap K σ) (genericLine C L), W) ≃ₗ[ℂ]
      RSec (baseAction (baseHom (complexFibreMap C σ)) (complexLine C σ L)) W := by
  letI : Module ℂ Γ(coefficient (genericFibreMap C) (complexEmbeddingMap K σ) (genericLine C L), W) :=
    Module.compHom _ (frrR3ScalarHom (genericFibreMap C) (complexEmbeddingMap K σ) ℂ frrR3PsiC W)
  exact
    { toFun := fun x => (complexLineIteratedPullbackIso C σ L).inv.app W x
      invFun := fun y => (complexLineIteratedPullbackIso C σ L).hom.app W y
      left_inv := fun x => by
        change ((complexLineIteratedPullbackIso C σ L).inv ≫ (complexLineIteratedPullbackIso C σ L).hom).app W x = x
        rw [Iso.inv_hom_id]; rfl
      right_inv := fun y => by
        change ((complexLineIteratedPullbackIso C σ L).hom ≫ (complexLineIteratedPullbackIso C σ L).inv).app W y = y
        rw [Iso.hom_inv_id]; rfl
      map_add' := fun x y => map_add _ x y
      map_smul' := fun c x => by
        change (complexLineIteratedPullbackIso C σ L).inv.app W
            ((frrR3ScalarHom (genericFibreMap C) (complexEmbeddingMap K σ) ℂ frrR3PsiC W c) • x) =
          baseSec (baseHom (complexFibreMap C σ)) W c • (complexLineIteratedPullbackIso C σ L).inv.app W x
        rw [frrR3_baseSec_eq]
        exact Scheme.Modules.Hom.app_smul _ _ x }

variable {C σ L}

theorem frrR3SecIso_res {W W' : (complexFibre C σ).Opens} (hWW : W' ≤ W)
    (y : Γ(coefficient (genericFibreMap C) (complexEmbeddingMap K σ) (genericLine C L), W)) :
    sres (modAb (complexLine C σ L)) hWW (frrR3SecIso C σ L W y) =
      frrR3SecIso C σ L W' ((coefficient (genericFibreMap C) (complexEmbeddingMap K σ) (genericLine C L)).presheaf.map
        (homOfLE hWW).op y) :=
  (congrArg (fun z => z y) ((complexLineIteratedPullbackIso C σ L).inv.mapPresheaf.naturality (homOfLE hWW).op)).symm

set_option maxRecDepth 20000 in
theorem frrR3G2_res {V V' : C.X.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (h : V' ≤ V)
    (x : letI := C.f.sectionsAlgebra V
      letI : Module (𝓞 K) Γ(L, V) := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, V))
      K ⊗[𝓞 K] Γ(L, V)) :
    letI := C.f.sectionsAlgebra V
    letI := C.f.sectionsAlgebra V'
    letI : Module (𝓞 K) Γ(L, V) := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, V))
    letI : Module (𝓞 K) Γ(L, V') := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, V'))
    (genericLine C L).presheaf.map (homOfLE ((genericFibreι C).preimage_mono h)).op (frrR3G2 C L hL hV x) =
      frrR3G2 C L hL hV' ((baseLinearSectionRestriction C.f L h).lTensor K x) := by
  haveI := frrR3_restrict_isQuasicoherent L hL hV
  haveI := frrR3_restrict_isQuasicoherent L hL hV'
  exact frrR3Tensor_restrict C.f (genericBaseMap K) K (frrR3PsiK (K := K)) (isAffineOpen_top _) L hV
    (frrR3_hψK (K := K)) h hV' (frrR3_rect_generic C V) (frrR3_rect_generic C V') _ x

set_option maxRecDepth 20000 in
theorem frrR3G1_res {U U' : (genericFibre C).Opens} (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U' ≤ U)
    (y : letI : Algebra K ℂ := σ.toAlgebra
      letI := (genericFibreMap C).sectionsAlgebra U
      letI : Module K Γ(genericLine C L, U) := Module.compHom _ (algebraMap K Γ(genericFibre C, U))
      ℂ ⊗[K] Γ(genericLine C L, U)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI := (genericFibreMap C).sectionsAlgebra U
    letI := (genericFibreMap C).sectionsAlgebra U'
    letI : Module K Γ(genericLine C L, U) := Module.compHom _ (algebraMap K Γ(genericFibre C, U))
    letI : Module K Γ(genericLine C L, U') := Module.compHom _ (algebraMap K Γ(genericFibre C, U'))
    (coefficient (genericFibreMap C) (complexEmbeddingMap K σ) (genericLine C L)).presheaf.map
        (homOfLE ((complexFibreToGeneric C σ).preimage_mono h)).op (frrR3G1 C σ L hL hU y) =
      frrR3G1 C σ L hL hU' ((baseLinearSectionRestriction (genericFibreMap C) (genericLine C L) h).lTensor ℂ y) := by
  letI : Algebra K ℂ := σ.toAlgebra
  haveI := frrR3_restrict_isQuasicoherent (genericLine C L) (genericLine_locallyRankOne C L hL) hU
  haveI := frrR3_restrict_isQuasicoherent (genericLine C L) (genericLine_locallyRankOne C L hL) hU'
  exact frrR3Tensor_restrict (genericFibreMap C) (complexEmbeddingMap K σ) ℂ frrR3PsiC (isAffineOpen_top _)
    (genericLine C L) hU (frrR3_hψC σ) h hU' (frrR3_rect_complex C σ U) (frrR3_rect_complex C σ U') _ y

end ArithCoh.Faltings.Zeta
