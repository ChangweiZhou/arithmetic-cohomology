import FaltingsZetaR3Fibres

/-! # Row Z15 `hdual` (R3) step 3: `Γ(X_σ ×_X V, L_σ) ≃ₗ[ℂ] ℂ ⊗_K K ⊗_{𝓞_K} Γ(V, L)`, compatible with restriction

`frrR3Geom` (`frrR3SecIso⁻¹`, `frrR3G1⁻¹`, `(ℂ ⊗ frrR3G2)⁻¹`), **`frrR3Geom_res`**.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
open AlgebraicGeometry CategoryTheory Opposite NumberField
open scoped TensorProduct
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Deligne.FRR
open ArithCoh.Archimedean.H1BaseChange ArithCoh.Archimedean.H1BaseChange.RelativeRectangle

namespace ArithCoh.Faltings.Zeta
variable {K : Type} [Field K] [NumberField K] {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {L : C.X.Modules} (hL : LocallyRankOne L)

/-- `W_V = X_σ ×_{X_K} (X_K ×_X V)`. -/
abbrev frrR3W (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (V : C.X.Opens) : (complexFibre C σ).Opens :=
  complexFibreToGeneric C σ ⁻¹ᵁ (genericFibreι C ⁻¹ᵁ V)

include hL in
/-- **`Γ(W_V, L_σ) ≃ₗ[ℂ] ℂ ⊗_K (K ⊗_{𝓞_K} Γ(V, L))`**. -/
def frrR3Geom {V : C.X.Opens} (hV : IsAffineOpen V) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI := C.f.sectionsAlgebra V
    letI : Module (𝓞 K) Γ(L, V) := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, V))
    RSec (baseAction (baseHom (complexFibreMap C σ)) (complexLine C σ L)) (frrR3W C σ V) ≃ₗ[ℂ]
      ℂ ⊗[K] (K ⊗[𝓞 K] Γ(L, V)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI := C.f.sectionsAlgebra V
  letI : Module (𝓞 K) Γ(L, V) := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, V))
  letI := (genericFibreMap C).sectionsAlgebra (genericFibreι C ⁻¹ᵁ V)
  letI : Module K Γ(genericLine C L, genericFibreι C ⁻¹ᵁ V) :=
    Module.compHom _ (algebraMap K Γ(genericFibre C, genericFibreι C ⁻¹ᵁ V))
  letI : Module ℂ Γ(coefficient (genericFibreMap C) (complexEmbeddingMap K σ) (genericLine C L), frrR3W C σ V) :=
    Module.compHom _ (frrR3ScalarHom (genericFibreMap C) (complexEmbeddingMap K σ) ℂ frrR3PsiC (frrR3W C σ V))
  ((frrR3SecIso C σ L (frrR3W C σ V)).symm.trans (frrR3G1 C σ L hL (hV.preimage (genericFibreι C))).symm).trans
    (LinearEquiv.baseChange K ℂ _ _ (frrR3G2 C L hL hV)).symm

theorem frrR3Geom_symm_tmul {V : C.X.Opens} (hV : IsAffineOpen V) (c : ℂ)
    (x : letI := C.f.sectionsAlgebra V
      letI : Module (𝓞 K) Γ(L, V) := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, V))
      K ⊗[𝓞 K] Γ(L, V)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI := C.f.sectionsAlgebra V
    letI : Module (𝓞 K) Γ(L, V) := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, V))
    letI := (genericFibreMap C).sectionsAlgebra (genericFibreι C ⁻¹ᵁ V)
    letI : Module K Γ(genericLine C L, genericFibreι C ⁻¹ᵁ V) :=
      Module.compHom _ (algebraMap K Γ(genericFibre C, genericFibreι C ⁻¹ᵁ V))
    (frrR3Geom hL hV).symm (c ⊗ₜ x) =
      frrR3SecIso C σ L (frrR3W C σ V) (frrR3G1 C σ L hL (hV.preimage (genericFibreι C)) (c ⊗ₜ frrR3G2 C L hL hV x)) :=
  rfl

/-- **Restriction**: `Γ(W_V, L_σ) → Γ(W_{V'}, L_σ)` is `ℂ ⊗ K ⊗ res`. -/
theorem frrR3Geom_res {V V' : C.X.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (h : V' ≤ V)
    (s : RSec (baseAction (baseHom (complexFibreMap C σ)) (complexLine C σ L)) (frrR3W C σ V)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI := C.f.sectionsAlgebra V
    letI := C.f.sectionsAlgebra V'
    letI : Module (𝓞 K) Γ(L, V) := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, V))
    letI : Module (𝓞 K) Γ(L, V') := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, V'))
    frrR3Geom hL hV' (sres (modAb (complexLine C σ L))
        ((complexFibreToGeneric C σ).preimage_mono ((genericFibreι C).preimage_mono h)) s) =
      ((baseLinearSectionRestriction C.f L h).baseChange K).lTensor ℂ (frrR3Geom hL hV s) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI := C.f.sectionsAlgebra V
  letI := C.f.sectionsAlgebra V'
  letI : Module (𝓞 K) Γ(L, V) := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, V))
  letI : Module (𝓞 K) Γ(L, V') := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, V'))
  letI := (genericFibreMap C).sectionsAlgebra (genericFibreι C ⁻¹ᵁ V)
  letI := (genericFibreMap C).sectionsAlgebra (genericFibreι C ⁻¹ᵁ V')
  letI : Module K Γ(genericLine C L, genericFibreι C ⁻¹ᵁ V) :=
    Module.compHom _ (algebraMap K Γ(genericFibre C, genericFibreι C ⁻¹ᵁ V))
  letI : Module K Γ(genericLine C L, genericFibreι C ⁻¹ᵁ V') :=
    Module.compHom _ (algebraMap K Γ(genericFibre C, genericFibreι C ⁻¹ᵁ V'))
  obtain ⟨t, rfl⟩ := (frrR3Geom hL hV).symm.surjective s
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c x =>
    rw [LinearMap.lTensor_tmul, LinearMap.baseChange_eq_ltensor, frrR3Geom_symm_tmul, frrR3Geom_symm_tmul,
      frrR3SecIso_res, ← frrR3G2_res hL hV hV' h]
    erw [frrR3G1_res hL (hV.preimage (genericFibreι C)) (hV'.preimage (genericFibreι C))
      ((genericFibreι C).preimage_mono h)]
    rw [LinearMap.lTensor_tmul, baseLinearSectionRestriction_apply]

end ArithCoh.Faltings.Zeta
