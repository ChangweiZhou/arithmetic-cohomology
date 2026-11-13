import RequestProject.Archimedean.RankOneTildeTensorFrameIndependence
import RequestProject.RelativeCanonical.GeometricComplexPointFibre

/-!
# The normalized affine Gamma tensor comparison for actual line factors

The sheaf counit is the canonical tilde/Gamma counit, not a chosen frame map.
The existing affine tilde tensor comparison is normalized on actual tensor
sections and independent of its scalar coordinates. No carrier is replaced
by a chosen scalar line. This file constructs only the needed line-factor
comparison, rather than postulating that global sections preserve tensors.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean.RankOneTildeTensorComparison
open scoped TensorProduct

namespace ArithCoh.RelativeCanonical

variable {R : CommRingCat.{0}} (F G : (Spec R).Modules)

/-- A genuine global frame establishes that the canonical affine counit is
an isomorphism. The frame is used only to prove this proposition. -/
theorem specGammaCounit_isIso_of_frame
    (e : F ≅ SheafOfModules.unit (Spec R).ringCatSheaf) :
    IsIso F.fromTildeΓ :=
  isIso_fromTildeΓ_iff.mpr ⟨ModuleCat.of R R, ⟨tildeSelf ≪≫ e.symm⟩⟩

section CounitIso

variable [IsIso F.fromTildeΓ] [IsIso G.fromTildeΓ]

/-- The canonical counit inverse sends an actual global section to its
actual tilde section. Its normalization is the adjunction triangle. -/
theorem specGammaCounit_inv_section (x : (moduleSpecΓFunctor (R := R)).obj F) :
    (asIso F.fromTildeΓ).inv.app ⊤ x =
      tilde.toOpen ((moduleSpecΓFunctor (R := R)).obj F) ⊤ x := by
  apply (ConcreteCategory.bijective_of_isIso (F.fromTildeΓ.app ⊤)).1
  have h := congrArg (fun q : F ⟶ F => q.app ⊤ x) (asIso F.fromTildeΓ).inv_hom_id
  change F.fromTildeΓ.app ⊤ ((asIso F.fromTildeΓ).inv.app ⊤ x) = x at h
  rw [h]
  exact (ConcreteCategory.congr_hom
    ((tilde.adjunction (R := R)).right_triangle_components F) x).symm

/-- Gamma of the actual sheaf tensor is the tensor of the actual Gamma
modules. The only coordinates used are auxiliary in the already normalized
and coordinate-independent affine tilde tensor comparison. -/
def specGammaTensorIso
    (eF : (moduleSpecΓFunctor (R := R)).obj F ≃ₗ[R] R)
    (eG : (moduleSpecΓFunctor (R := R)).obj G ≃ₗ[R] R) :
    (moduleSpecΓFunctor (R := R)).obj (sheafTensor F G) ≅
      ModuleCat.of R ((moduleSpecΓFunctor (R := R)).obj F ⊗[R]
        (moduleSpecΓFunctor (R := R)).obj G) :=
  (moduleSpecΓFunctor (R := R)).mapIso
    (sheafTensorIso (asIso F.fromTildeΓ).symm (asIso G.fromTildeΓ).symm ≪≫
      tildeTensorIso ((moduleSpecΓFunctor (R := R)).obj F)
        ((moduleSpecΓFunctor (R := R)).obj G) eF eG) ≪≫
    ((tilde.toTildeΓNatIso (R := R)).app
      (ModuleCat.of R ((moduleSpecΓFunctor (R := R)).obj F ⊗[R]
        (moduleSpecΓFunctor (R := R)).obj G))).symm

/-- Both maps are independent of the auxiliary module coordinates. -/
theorem specGammaTensorIso_independent
    (eF eF' : (moduleSpecΓFunctor (R := R)).obj F ≃ₗ[R] R)
    (eG eG' : (moduleSpecΓFunctor (R := R)).obj G ≃ₗ[R] R) :
    specGammaTensorIso F G eF eG = specGammaTensorIso F G eF' eG' := by
  unfold specGammaTensorIso
  rw [tildeTensorIso_frame_independent
    ((moduleSpecΓFunctor (R := R)).obj F) ((moduleSpecΓFunctor (R := R)).obj G)
    eF eF' eG eG']

/-- The actual sheafification section of a pure tensor maps to the literal
pure tensor of the same two actual Gamma sections, in the same factor order. -/
theorem specGammaTensorIso_section
    (eF : (moduleSpecΓFunctor (R := R)).obj F ≃ₗ[R] R)
    (eG : (moduleSpecΓFunctor (R := R)).obj G ≃ₗ[R] R)
    (x : (moduleSpecΓFunctor (R := R)).obj F)
    (y : (moduleSpecΓFunctor (R := R)).obj G) :
    (specGammaTensorIso F G eF eG).hom
      (sheafTensorSection F G ⊤ (x ⊗ₜ[Γ(Spec R, ⊤)] y)) = x ⊗ₜ[R] y := by
  let M := (moduleSpecΓFunctor (R := R)).obj F
  let N := (moduleSpecΓFunctor (R := R)).obj G
  change (tilde.toTildeΓNatIso.app (ModuleCat.of R (M ⊗[R] N))).inv
    ((tildeTensorIso M N eF eG).hom.app ⊤
      ((sheafTensorMap (asIso F.fromTildeΓ).inv (asIso G.fromTildeΓ).inv).app ⊤
        (sheafTensorSection F G ⊤ (x ⊗ₜ[Γ(Spec R, ⊤)] y)))) = _
  rw [sheafTensorSection_map, specGammaCounit_inv_section,
    specGammaCounit_inv_section]
  change (tilde.toTildeΓNatIso.app (ModuleCat.of R (M ⊗[R] N))).inv
    ((tildeTensorIso M N eF eG).hom.app ⊤
      (sheafTensorSection (tilde M) (tilde N) ⊤
        (tilde.toOpen M ⊤ x ⊗ₜ[Γ(Spec R, ⊤)] tilde.toOpen N ⊤ y))) = _
  rw [tildeTensorIso_section_toOpen M N eF eG ⊤ x y]
  exact ConcreteCategory.congr_hom
    (tilde.toTildeΓNatIso.app (ModuleCat.of R (M ⊗[R] N))).hom_inv_id (x ⊗ₜ[R] y)

/-- In the opposite direction the pure tensor is exactly the original
sheafification-unit section, not just a scalar-normalized surrogate. -/
theorem specGammaTensorIso_inv_tmul
    (eF : (moduleSpecΓFunctor (R := R)).obj F ≃ₗ[R] R)
    (eG : (moduleSpecΓFunctor (R := R)).obj G ≃ₗ[R] R)
    (x : (moduleSpecΓFunctor (R := R)).obj F)
    (y : (moduleSpecΓFunctor (R := R)).obj G) :
    (specGammaTensorIso F G eF eG).inv (x ⊗ₜ[R] y) =
      sheafTensorSection F G ⊤ (x ⊗ₜ[Γ(Spec R, ⊤)] y) := by
  exact (specGammaTensorIso F G eF eG).toLinearEquiv.symm_apply_eq.mpr
    (specGammaTensorIso_section F G eF eG x y).symm

end CounitIso

/-- A framed-factor interface constructs the counit-isomorphism proofs on
abstract sheaves, avoiding reduction of large application-specific carriers. -/
def specGammaTensorIsoOfFrames
    (fF : F ≅ SheafOfModules.unit (Spec R).ringCatSheaf)
    (fG : G ≅ SheafOfModules.unit (Spec R).ringCatSheaf)
    (eF : (moduleSpecΓFunctor (R := R)).obj F ≃ₗ[R] R)
    (eG : (moduleSpecΓFunctor (R := R)).obj G ≃ₗ[R] R) :
    (moduleSpecΓFunctor (R := R)).obj (sheafTensor F G) ≅
      ModuleCat.of R ((moduleSpecΓFunctor (R := R)).obj F ⊗[R]
        (moduleSpecΓFunctor (R := R)).obj G) := by
  letI : IsIso F.fromTildeΓ := specGammaCounit_isIso_of_frame F fF
  letI : IsIso G.fromTildeΓ := specGammaCounit_isIso_of_frame G fG
  exact specGammaTensorIso F G eF eG

/-- No sheaf-frame or module-coordinate choice survives in this comparison. -/
theorem specGammaTensorIsoOfFrames_independent
    (fF fF' : F ≅ SheafOfModules.unit (Spec R).ringCatSheaf)
    (fG fG' : G ≅ SheafOfModules.unit (Spec R).ringCatSheaf)
    (eF eF' : (moduleSpecΓFunctor (R := R)).obj F ≃ₗ[R] R)
    (eG eG' : (moduleSpecΓFunctor (R := R)).obj G ≃ₗ[R] R) :
    specGammaTensorIsoOfFrames F G fF fG eF eG =
      specGammaTensorIsoOfFrames F G fF' fG' eF' eG' := by
  letI : IsIso F.fromTildeΓ := specGammaCounit_isIso_of_frame F fF
  letI : IsIso G.fromTildeΓ := specGammaCounit_isIso_of_frame G fG
  unfold specGammaTensorIsoOfFrames
  exact specGammaTensorIso_independent F G eF eF' eG eG'

/-- The framed-factor interface retains the literal section normalization. -/
theorem specGammaTensorIsoOfFrames_section
    (fF : F ≅ SheafOfModules.unit (Spec R).ringCatSheaf)
    (fG : G ≅ SheafOfModules.unit (Spec R).ringCatSheaf)
    (eF : (moduleSpecΓFunctor (R := R)).obj F ≃ₗ[R] R)
    (eG : (moduleSpecΓFunctor (R := R)).obj G ≃ₗ[R] R)
    (x : (moduleSpecΓFunctor (R := R)).obj F)
    (y : (moduleSpecΓFunctor (R := R)).obj G) :
    (specGammaTensorIsoOfFrames F G fF fG eF eG).hom
      (sheafTensorSection F G ⊤ (x ⊗ₜ[Γ(Spec R, ⊤)] y)) = x ⊗ₜ[R] y := by
  letI : IsIso F.fromTildeΓ := specGammaCounit_isIso_of_frame F fF
  letI : IsIso G.fromTildeΓ := specGammaCounit_isIso_of_frame G fG
  exact specGammaTensorIso_section F G eF eG x y

end ArithCoh.RelativeCanonical
