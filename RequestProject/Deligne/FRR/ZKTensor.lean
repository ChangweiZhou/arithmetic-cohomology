import RequestProject.Archimedean.AlgebraicFibres
import RequestProject.BaseLinear.SchemeActionCore

/-! # Row Z15 `hdual` (R1'): `ι⁻¹ V ⊆ X_K` is `Spec (K ⊗[𝓞 K] Γ(X, V))` (worker wF1)

FRR's `complexFibreAffineTensorIso`/`complexFibreAffineSectionRingEquiv`
(RequestProject/Jorgenson/OmegaAdjKaehler/AffineTensor.lean, AffineSections.lean on gifted-allen) for
`X_σ`, redone for the generic fibre `X_K = genericFibre C` (base map `genericBaseMap K = Spec(𝓞 K → K)`
in place of `complexArithmeticBaseMap`), under new names. For every affine open `V` of the arithmetic
surface `X`:
* `frrZKScalar` (`𝓞 K → Γ(X, V)`), `frrZKScalar_spec` (`Spec` of it is `V → X → Spec 𝓞 K`);
* `frrZK_isPullback`, `frrZK_tensor_isPullback`: the cartesian square `ι⁻¹ V → Spec Γ(X, V)` over
  `Spec K → Spec 𝓞 K`;
* **`frrZKTensorIso : ι⁻¹ V ≅ Spec (K ⊗[𝓞 K] Γ(X, V))`**, `frrZKTensorIso_hom_left/right`;
* **`frrZKSectionRingEquiv : K ⊗[𝓞 K] Γ(X, V) ≃+* Γ(X_K, ι⁻¹ V)`** with
  `frrZKSectionRingEquiv_includeLeft` (`c ⊗ 1 ↦` the constant `c` of `X_K → Spec K`, i.e. A06's
  `baseSecHom (baseHom (genericFibreMap C))`, here `frrZKBase`) and `_includeRight` (`1 ⊗ b ↦ ι^♯ b`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.Archimedean
open TensorProduct

namespace ArithCoh.Deligne.FRR

theorem frrZK_gammaSpec_inv_pullback {R S : CommRingCat} {X : Scheme}
    (f : R ⟶ S) (g : X ⟶ Spec S) :
    f ≫ (Scheme.ΓSpecIso S).inv ≫ g.appTop =
      (Scheme.ΓSpecIso R).inv ≫ (g ≫ Spec.map f).appTop := by
  simpa only [Category.assoc, Scheme.Hom.comp_appTop] using
    congrArg (fun h => h ≫ g.appTop) (Scheme.ΓSpecIso_inv_naturality f)

theorem frrZK_open_ι_appTop_topIso {X : Scheme} (U : X.Opens) :
    U.ι.appTop ≫ U.topIso.hom = X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
  rfl

theorem frrZK_restrict_appTop_topIso {X Y : Scheme} (f : X ⟶ Y) (U : Y.Opens) :
    U.topIso.inv ≫ (f ∣_ U).appTop ≫ (f ⁻¹ᵁ U).topIso.hom = f.app U := by
  have h := congrArg Scheme.Hom.appTop (Scheme.Opens.toSpecΓ_naturality f U)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    Scheme.Opens.toSpecΓ_appTop, Scheme.Opens.toSpecΓ_appTop] at h
  have h' := congrArg (fun g =>
    (Scheme.ΓSpecIso Γ(Y, U)).inv ≫ g ≫ (f ⁻¹ᵁ U).topIso.hom) h
  simpa only [Category.assoc, Scheme.ΓSpecIso_naturality_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h'.symm


variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- `𝓞 K → Γ(X, V)`. -/
def frrZKScalar (V : C.X.Opens) : 𝓞 K →+* Γ(C.X, V) := (resO (le_top : V ≤ ⊤)).comp (baseHom C.f)

/-- The arithmetic action on `Γ(X, V)`. -/
abbrev frrZKScalarAlgebra (V : C.X.Opens) : Algebra (𝓞 K) Γ(C.X, V) := (frrZKScalar C V).toAlgebra

/-- `K ⊗[𝓞 K] Γ(X, V)`. -/
abbrev frrZKTensor (V : C.X.Opens) : Type :=
  letI := frrZKScalarAlgebra C V
  K ⊗[𝓞 K] Γ(C.X, V)

theorem frrZKScalar_spec (V : C.X.Opens) (hV : IsAffineOpen V) :
    Spec.map (CommRingCat.ofHom (frrZKScalar C V)) = hV.fromSpec ≫ C.f := by
  change Spec.map ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ≫ C.f.appLE ⊤ V (by simp)) = _
  rw [Spec.map_comp]
  simpa only [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] using
    (IsAffineOpen.SpecMap_appLE_fromSpec C.f
      (isAffineOpen_top (Spec (CommRingCat.of (𝓞 K)))) hV (by simp))

theorem frrZK_isPullback (V : C.X.Opens) :
    IsPullback (genericFibreι C ∣_ V) ((genericFibreι C ⁻¹ᵁ V).ι ≫ genericFibreMap C)
      (V.ι ≫ C.f) (genericBaseMap K) :=
  (isPullback_morphismRestrict (genericFibreι C) V).paste_vert
    (IsPullback.of_hasPullback C.f (genericBaseMap K))

theorem frrZK_tensor_isPullback (V : C.X.Opens) (hV : IsAffineOpen V) :
    letI := frrZKScalarAlgebra C V
    IsPullback ((genericFibreι C ⁻¹ᵁ V).ι ≫ genericFibreMap C)
      ((genericFibreι C ∣_ V) ≫ hV.isoSpec.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) Γ(C.X, V)))) := by
  letI := frrZKScalarAlgebra C V
  refine (frrZK_isPullback C V).flip.of_iso
    (Iso.refl _) (Iso.refl _) hV.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp [genericBaseMap]
  · change (V.ι ≫ C.f) ≫ 𝟙 _ = hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (frrZKScalar C V))
    rw [frrZKScalar_spec C V hV]
    simp only [IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]

/-- `ι⁻¹ V ≅ Spec (K ⊗[𝓞 K] Γ(X, V))`. -/
def frrZKTensorIso (V : C.X.Opens) (hV : IsAffineOpen V) :
    (genericFibreι C ⁻¹ᵁ V).toScheme ≅ Spec (CommRingCat.of (frrZKTensor C V)) := by
  letI := frrZKScalarAlgebra C V
  exact (frrZK_tensor_isPullback C V hV).isoPullback ≪≫ pullbackSpecIso (𝓞 K) K Γ(C.X, V)


@[reassoc] theorem frrZKTensorIso_hom_left (V : C.X.Opens) (hV : IsAffineOpen V) :
    letI := frrZKScalarAlgebra C V
    (frrZKTensorIso C V hV).hom ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom : K →+* frrZKTensor C V)) =
      (genericFibreι C ⁻¹ᵁ V).ι ≫ genericFibreMap C := by
  letI := frrZKScalarAlgebra C V
  simp only [frrZKTensorIso, Iso.trans_hom, Category.assoc,
    pullbackSpecIso_hom_fst, IsPullback.isoPullback_hom_fst]

@[reassoc] theorem frrZKTensorIso_hom_right (V : C.X.Opens) (hV : IsAffineOpen V) :
    letI := frrZKScalarAlgebra C V
    (frrZKTensorIso C V hV).hom ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight.toRingHom : Γ(C.X, V) →+* frrZKTensor C V)) =
      (genericFibreι C ∣_ V) ≫ hV.isoSpec.hom := by
  letI := frrZKScalarAlgebra C V
  change (frrZKTensorIso C V hV).hom ≫ Spec.map (CommRingCat.ofHom
        (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight :
          Γ(C.X, V) →ₐ[𝓞 K] frrZKTensor C V))) = _
  simp only [frrZKTensorIso, Iso.trans_hom, Category.assoc,
    pullbackSpecIso_hom_snd, IsPullback.isoPullback_hom_snd]

/-- The section-ring equivalence `K ⊗[𝓞 K] Γ(X, V) ≃+* Γ(X_K, ι⁻¹ V)`. -/
def frrZKSectionRingEquiv (V : C.X.Opens) (hV : IsAffineOpen V) :
    frrZKTensor C V ≃+* Γ(genericFibre C, genericFibreι C ⁻¹ᵁ V) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (frrZKTensor C V))).symm ≪≫
    Scheme.Γ.mapIso (frrZKTensorIso C V hV).op ≪≫
    (genericFibreι C ⁻¹ᵁ V).topIso).commRingCatIsoToRingEquiv

theorem frrZKSectionRingEquiv_apply (V : C.X.Opens) (hV : IsAffineOpen V) (t : frrZKTensor C V) :
    frrZKSectionRingEquiv C V hV t =
      ((Scheme.ΓSpecIso (CommRingCat.of (frrZKTensor C V))).inv ≫
        (frrZKTensorIso C V hV).hom.appTop ≫ (genericFibreι C ⁻¹ᵁ V).topIso.hom).hom t := rfl

/-- The `K`-structure of `X_K` on sections (A06's `baseSecHom`). -/
abbrev frrZKBase (W : (genericFibre C).Opens) : K →+* Γ(genericFibre C, W) :=
  baseSecHom (baseHom (genericFibreMap C)) W

theorem frrZKSectionRingEquiv_includeLeft (V : C.X.Opens) (hV : IsAffineOpen V) (c : K) :
    letI := frrZKScalarAlgebra C V
    frrZKSectionRingEquiv C V hV (c ⊗ₜ[𝓞 K] (1 : Γ(C.X, V))) = frrZKBase C (genericFibreι C ⁻¹ᵁ V) c := by
  letI := frrZKScalarAlgebra C V
  have h := frrZK_gammaSpec_inv_pullback
    (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
      (R := 𝓞 K) (A := K) (B := Γ(C.X, V)))) (frrZKTensorIso C V hV).hom
  rw [frrZKTensorIso_hom_left, Scheme.Hom.comp_appTop] at h
  have h' := congrArg (fun g => (g ≫ (genericFibreι C ⁻¹ᵁ V).topIso.hom).hom c) h
  simpa only [Category.assoc, frrZK_open_ι_appTop_topIso, frrZKSectionRingEquiv_apply,
    baseSecHom, baseHom, resO, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply] using h'

theorem frrZKSectionRingEquiv_includeRight (V : C.X.Opens) (hV : IsAffineOpen V) (b : Γ(C.X, V)) :
    letI := frrZKScalarAlgebra C V
    frrZKSectionRingEquiv C V hV ((1 : K) ⊗ₜ[𝓞 K] b) = (genericFibreι C).app V b := by
  letI := frrZKScalarAlgebra C V
  have h := frrZK_gammaSpec_inv_pullback
    (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
      (R := 𝓞 K) (A := K) (B := Γ(C.X, V))).toRingHom) (frrZKTensorIso C V hV).hom
  rw [frrZKTensorIso_hom_right, Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_hom_appTop] at h
  have h' := congrArg (fun g => (g ≫ (genericFibreι C ⁻¹ᵁ V).topIso.hom).hom b) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, frrZK_restrict_appTop_topIso,
    frrZKSectionRingEquiv_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.comp_apply, AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.includeRight_apply] using h'

end ArithCoh.Deligne.FRR
