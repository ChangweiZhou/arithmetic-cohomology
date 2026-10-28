import Mathlib.Combinatorics.Quiver.ReflQuiver
import RequestProject.Archimedean.ComplexFibreChartSections

/-!
# Base change of an arbitrary affine open of the arithmetic curve to `X_σ`

`ComplexFibreChartTensor`/`ComplexFibreChartSections` treat the standard curve charts. The
same cartesian-square argument works for every affine open `U ⊆ C.X`: the inverse image
`ι⁻¹ U ⊆ X_σ` is `Spec (ℂ ⊗[𝓞 K] Γ(C.X, U))`, with the left inclusion the geometric
complex scalars and the right inclusion pullback by `complexFibreι`
(`complexFibreAffineSectionRingEquiv_includeLeft/Right`). Consequently
`Γ(X_σ, ι⁻¹ U)` is the pushout `ℂ ⊗[𝓞 K] Γ(C.X, U)` (`complexFibreAffine_isPushout`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.Archimedean
open TensorProduct

namespace ArithCoh.Jorgenson.OmegaAdjKaehler

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The arithmetic scalars on an arbitrary open of the curve. -/
def affineScalar (U : C.X.Opens) : 𝓞 K →+* Γ(C.X, U) :=
  (resO (le_top : U ≤ ⊤)).comp (C.f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom)

/-- The arithmetic action on `Γ(C.X, U)`. -/
def affineScalarAlgebra (U : C.X.Opens) : Algebra (𝓞 K) Γ(C.X, U) :=
  (affineScalar C U).toAlgebra

/-- The tensor product, with both arithmetic actions explicit. -/
abbrev affineTensor (U : C.X.Opens) : Type :=
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
  ℂ ⊗[𝓞 K] Γ(C.X, U)

theorem affineScalar_spec (U : C.X.Opens) (hU : IsAffineOpen U) :
    Spec.map (CommRingCat.ofHom (affineScalar C U)) = hU.fromSpec ≫ C.f := by
  change Spec.map ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ≫
    C.f.appLE ⊤ U (by simp)) = _
  rw [Spec.map_comp]
  simpa only [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] using
    (IsAffineOpen.SpecMap_appLE_fromSpec C.f
      (isAffineOpen_top (Spec (CommRingCat.of (𝓞 K)))) hU (by simp))

theorem complexFibreAffine_isPullback (U : C.X.Opens) :
    IsPullback (complexFibreι C σ ∣_ U)
      ((complexFibreι C σ ⁻¹ᵁ U).ι ≫ complexFibreMap C σ)
      (U.ι ≫ C.f) (complexArithmeticBaseMap K σ) :=
  (isPullback_morphismRestrict (complexFibreι C σ) U).paste_vert
    (complexFibre_isPullback C σ)

theorem complexFibreAffine_tensor_isPullback (U : C.X.Opens) (hU : IsAffineOpen U) :
    letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
    letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
    IsPullback
      ((complexFibreι C σ ⁻¹ᵁ U).ι ≫ complexFibreMap C σ)
      ((complexFibreι C σ ∣_ U) ≫ hU.isoSpec.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) ℂ)))
      (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) Γ(C.X, U)))) := by
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
  refine (complexFibreAffine_isPullback C σ U).flip.of_iso
    (Iso.refl _) (Iso.refl _) hU.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simpa only [Iso.refl_hom, Category.comp_id, Category.id_comp] using
      complexArithmeticBaseMap_eq_spec K σ
  · change (U.ι ≫ C.f) ≫ 𝟙 _ = hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (affineScalar C U))
    rw [affineScalar_spec C U hU]
    simp only [IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]

/-- The spectrum presentation of `ι⁻¹ U`. -/
def complexFibreAffineTensorIso (U : C.X.Opens) (hU : IsAffineOpen U) :
    (complexFibreι C σ ⁻¹ᵁ U).toScheme ≅ Spec (CommRingCat.of (affineTensor C σ U)) := by
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
  exact (complexFibreAffine_tensor_isPullback C σ U hU).isoPullback ≪≫
    pullbackSpecIso (𝓞 K) ℂ Γ(C.X, U)

@[reassoc] theorem complexFibreAffineTensorIso_hom_left (U : C.X.Opens) (hU : IsAffineOpen U) :
    letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
    letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
    (complexFibreAffineTensorIso C σ U hU).hom ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom : ℂ →+* affineTensor C σ U)) =
      (complexFibreι C σ ⁻¹ᵁ U).ι ≫ complexFibreMap C σ := by
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
  simp only [complexFibreAffineTensorIso, Iso.trans_hom, Category.assoc,
    pullbackSpecIso_hom_fst, IsPullback.isoPullback_hom_fst]

@[reassoc] theorem complexFibreAffineTensorIso_hom_right (U : C.X.Opens) (hU : IsAffineOpen U) :
    letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
    letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
    (complexFibreAffineTensorIso C σ U hU).hom ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight.toRingHom :
            Γ(C.X, U) →+* affineTensor C σ U)) =
      (complexFibreι C σ ∣_ U) ≫ hU.isoSpec.hom := by
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
  change (complexFibreAffineTensorIso C σ U hU).hom ≫
      Spec.map (CommRingCat.ofHom
        (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight :
          Γ(C.X, U) →ₐ[𝓞 K] affineTensor C σ U))) = _
  simp only [complexFibreAffineTensorIso, Iso.trans_hom, Category.assoc,
    pullbackSpecIso_hom_snd, IsPullback.isoPullback_hom_snd]

theorem complexFibreAffine_isAffineOpen (U : C.X.Opens) (hU : IsAffineOpen U) :
    IsAffineOpen (complexFibreι C σ ⁻¹ᵁ U) :=
  IsAffine.of_isIso (complexFibreAffineTensorIso C σ U hU).hom

end ArithCoh.Jorgenson.OmegaAdjKaehler
