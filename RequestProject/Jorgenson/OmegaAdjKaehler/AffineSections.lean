import RequestProject.Jorgenson.OmegaAdjKaehler.AffineTensor

/-!
# Sections over `ι⁻¹ U` are the pushout `ℂ ⊗[𝓞 K] Γ(C.X, U)`

The section-ring equivalence induced by `complexFibreAffineTensorIso`, its two inclusions,
and the resulting `Algebra.IsPushout` instance (`complexFibreAffine_isPushout`) for the
actual algebra structures: `ℂ` by `affineSectionAlgebra (complexFibreMap C σ)`, and
`Γ(C.X, U)` by pullback along `complexFibreι`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.Archimedean
open TensorProduct

namespace ArithCoh.Jorgenson.OmegaAdjKaehler

theorem gammaSpec_inv_pullback' {R S : CommRingCat} {X : Scheme}
    (f : R ⟶ S) (g : X ⟶ Spec S) :
    f ≫ (Scheme.ΓSpecIso S).inv ≫ g.appTop =
      (Scheme.ΓSpecIso R).inv ≫ (g ≫ Spec.map f).appTop := by
  simpa only [Category.assoc, Scheme.Hom.comp_appTop] using
    congrArg (fun h => h ≫ g.appTop) (Scheme.ΓSpecIso_inv_naturality f)

theorem open_ι_appTop_topIso' {X : Scheme} (U : X.Opens) :
    U.ι.appTop ≫ U.topIso.hom =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
  rfl

theorem restrict_appTop_topIso' {X Y : Scheme} (f : X ⟶ Y) (U : Y.Opens) :
    U.topIso.inv ≫ (f ∣_ U).appTop ≫ (f ⁻¹ᵁ U).topIso.hom = f.app U := by
  have h := congrArg Scheme.Hom.appTop (Scheme.Opens.toSpecΓ_naturality f U)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    Scheme.Opens.toSpecΓ_appTop, Scheme.Opens.toSpecΓ_appTop] at h
  have h' := congrArg (fun g =>
    (Scheme.ΓSpecIso Γ(Y, U)).inv ≫ g ≫ (f ⁻¹ᵁ U).topIso.hom) h
  simpa only [Category.assoc, Scheme.ΓSpecIso_naturality_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h'.symm

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (U : C.X.Opens) (hU : IsAffineOpen U)

/-- The section-ring equivalence of `complexFibreAffineTensorIso`. -/
def complexFibreAffineSectionRingEquiv :
    affineTensor C σ U ≃+* Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (affineTensor C σ U))).symm ≪≫
    Scheme.Γ.mapIso (complexFibreAffineTensorIso C σ U hU).op ≪≫
    (complexFibreι C σ ⁻¹ᵁ U).topIso).commRingCatIsoToRingEquiv

theorem complexFibreAffineSectionRingEquiv_apply (t : affineTensor C σ U) :
    complexFibreAffineSectionRingEquiv C σ U hU t =
      ((Scheme.ΓSpecIso (CommRingCat.of (affineTensor C σ U))).inv ≫
        (complexFibreAffineTensorIso C σ U hU).hom.appTop ≫
        (complexFibreι C σ ⁻¹ᵁ U).topIso.hom).hom t := rfl

theorem complexFibreAffineSectionRingEquiv_includeLeft (c : ℂ) :
    letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
    letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
    complexFibreAffineSectionRingEquiv C σ U hU (c ⊗ₜ[𝓞 K] (1 : Γ(C.X, U))) =
      affineSectionScalarMap (complexFibreMap C σ) (complexFibreι C σ ⁻¹ᵁ U) c := by
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
  have h := gammaSpec_inv_pullback'
    (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
      (R := 𝓞 K) (A := ℂ) (B := Γ(C.X, U))))
    (complexFibreAffineTensorIso C σ U hU).hom
  rw [complexFibreAffineTensorIso_hom_left, Scheme.Hom.comp_appTop] at h
  have h' := congrArg (fun g =>
    (g ≫ (complexFibreι C σ ⁻¹ᵁ U).topIso.hom).hom c) h
  simpa only [Category.assoc, open_ι_appTop_topIso',
    complexFibreAffineSectionRingEquiv_apply, affineSectionScalarMap,
    Scheme.Hom.appLE, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply] using h'

theorem complexFibreAffineSectionRingEquiv_includeRight (b : Γ(C.X, U)) :
    letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
    letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
    complexFibreAffineSectionRingEquiv C σ U hU ((1 : ℂ) ⊗ₜ[𝓞 K] b) =
      (complexFibreι C σ).app U b := by
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
  have h := gammaSpec_inv_pullback'
    (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
      (R := 𝓞 K) (A := ℂ) (B := Γ(C.X, U))).toRingHom)
    (complexFibreAffineTensorIso C σ U hU).hom
  rw [complexFibreAffineTensorIso_hom_right, Scheme.Hom.comp_appTop,
    IsAffineOpen.isoSpec_hom_appTop] at h
  have h' := congrArg (fun g =>
    (g ≫ (complexFibreι C σ ⁻¹ᵁ U).topIso.hom).hom b) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, restrict_appTop_topIso',
    complexFibreAffineSectionRingEquiv_apply,
    CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    Algebra.TensorProduct.includeRight_apply] using h'

/-! ### The pushout structure -/

/-- `Γ(C.X, U)` acts on `Γ(X_σ, ι⁻¹ U)` by pullback. -/
abbrev fibreSectionAlgebra : Algebra Γ(C.X, U) Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) :=
  ((complexFibreι C σ).app U).hom.toAlgebra

/-- `𝓞 K` acts on `Γ(X_σ, ι⁻¹ U)` through `Γ(C.X, U)`. -/
abbrev fibreArithAlgebra : Algebra (𝓞 K) Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) :=
  (((complexFibreι C σ).app U).hom.comp (affineScalar C U)).toAlgebra

include hU in
/-- The two arithmetic actions agree: the scalar square of the complex fibre on sections. -/
theorem fibreScalar_compat (a : 𝓞 K) :
    affineSectionScalarMap (complexFibreMap C σ) (complexFibreι C σ ⁻¹ᵁ U)
        (σ (algebraMap (𝓞 K) K a)) =
      (complexFibreι C σ).app U (affineScalar C U a) := by
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
  rw [← complexFibreAffineSectionRingEquiv_includeLeft C σ U hU,
    ← complexFibreAffineSectionRingEquiv_includeRight C σ U hU]
  congr 1
  change algebraMap (𝓞 K) ℂ a ⊗ₜ[𝓞 K] (1 : Γ(C.X, U)) =
    (1 : ℂ) ⊗ₜ[𝓞 K] algebraMap (𝓞 K) Γ(C.X, U) a
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem complexFibreAffine_isScalarTower_arith :
    letI := fibreSectionAlgebra C σ U
    letI := fibreArithAlgebra C σ U
    letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
    IsScalarTower (𝓞 K) Γ(C.X, U) Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) := by
  letI := fibreSectionAlgebra C σ U
  letI := fibreArithAlgebra C σ U
  letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

include hU in
theorem complexFibreAffine_isScalarTower_complex :
    letI := fibreArithAlgebra C σ U
    letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
    letI := affineSectionAlgebra (complexFibreMap C σ) (complexFibreι C σ ⁻¹ᵁ U)
    IsScalarTower (𝓞 K) ℂ Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) := by
  letI := fibreArithAlgebra C σ U
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI := affineSectionAlgebra (complexFibreMap C σ) (complexFibreι C σ ⁻¹ᵁ U)
  exact IsScalarTower.of_algebraMap_eq fun a => (fibreScalar_compat C σ U hU a).symm

/-- **`Γ(X_σ, ι⁻¹ U) = ℂ ⊗[𝓞 K] Γ(C.X, U)`** for the actual algebra structures. -/
theorem complexFibreAffine_isPushout :
    letI := fibreSectionAlgebra C σ U
    letI := fibreArithAlgebra C σ U
    letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
    letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
    letI := affineSectionAlgebra (complexFibreMap C σ) (complexFibreι C σ ⁻¹ᵁ U)
    haveI := complexFibreAffine_isScalarTower_arith C σ U
    haveI := complexFibreAffine_isScalarTower_complex C σ U hU
    Algebra.IsPushout (𝓞 K) ℂ Γ(C.X, U) Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) := by
  letI := fibreSectionAlgebra C σ U
  letI := fibreArithAlgebra C σ U
  letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI := affineSectionAlgebra (complexFibreMap C σ) (complexFibreι C σ ⁻¹ᵁ U)
  haveI := complexFibreAffine_isScalarTower_arith C σ U
  haveI := complexFibreAffine_isScalarTower_complex C σ U hU
  let e := complexFibreAffineSectionRingEquiv C σ U hU
  let eℂ : affineTensor C σ U ≃ₗ[ℂ] Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) :=
    { e.toAddEquiv with
      map_smul' := fun z t => by
        change e (z • t) = z • e t
        have ht : z • t = (z ⊗ₜ[𝓞 K] (1 : Γ(C.X, U))) * t := by
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul x y =>
            rw [TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_eq_mul]
          | add x y hx hy => rw [smul_add, hx, hy, mul_add]
        rw [ht, map_mul, complexFibreAffineSectionRingEquiv_includeLeft, Algebra.smul_def]
        rfl }
  refine ⟨IsBaseChange.of_equiv eℂ fun x => ?_⟩
  exact complexFibreAffineSectionRingEquiv_includeRight C σ U hU x

end ArithCoh.Jorgenson.OmegaAdjKaehler
