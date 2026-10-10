module

public import RequestProject.Mumford.ExternalTensorAffineIso
public import RequestProject.ClosedImmersion.LineBundleCoherence

/-!
# Actual external tensor sections on affine product opens

Local factor frames give normalized pullback frames on their inverse-image
opens. A genuine common frame cover supplies coordinates of the original
tensor sheaf, including the specified product open. The affine pullback
geometry supplies the actual tensor-product section-ring coordinates.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Opposite TopologicalSpace
open scoped TensorProduct

namespace ArithCoh.Mumford.ExternalTensorOpenIso

open ExternalTensorBalanced ExternalTensorSections
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Curves

attribute [local irreducible] lineCoordinatesOfRestrictionIso

variable {R : Type} [CommRing R] {P X Y : Scheme.{0}}

/-- A natural frame on all opens is an actual structure-module isomorphism. -/
def frameIsoOfTop {Z : Scheme.{0}} {H : Z.Modules}
    (A : ModuleTrivialOn H ⊤) : H ≅ SheafOfModules.unit Z.ringCatSheaf :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk
      (fun V => (A.e V.unop le_top).toModuleIso)
      (fun {V W} k => by
        ext s
        exact A.res V.unop W.unop le_top k.unop.le s))

/-- The actual restriction frame constructed from the original natural coordinates. -/
def restrictionFrame {F : X.Modules} {U : X.Opens} (A : ModuleTrivialOn F U) :
    F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf :=
  frameIsoOfTop ((A.restrict U.ι).mono (by simp))

/-- Its original local unit generator is literally the top unit. -/
theorem restrictionFrame_generator {F : X.Modules} {U : X.Opens}
    (A : ModuleTrivialOn F U) :
    (restrictionFrame A).hom.app ⊤
      (F.presheaf.map (eqToHom U.ι_image_top).op ((A.e U le_rfl).symm 1)) =
        (1 : Γ(U.toScheme, ⊤)) := by
  change (U.ι.appIso ⊤).hom
    (A.e (U.ι ''ᵁ ⊤) _
      (F.presheaf.map (eqToHom U.ι_image_top).op ((A.e U le_rfl).symm 1))) = 1
  have hs := A.res U (U.ι ''ᵁ ⊤) le_rfl U.ι_image_top.le
    ((A.e U le_rfl).symm 1)
  have hk : eqToHom U.ι_image_top = homOfLE U.ι_image_top.le := Subsingleton.elim _ _
  rw [hk, hs, LinearEquiv.apply_symm_apply, map_one, map_one]

/-- Genuine pullback coordinates, normalized by that actual restriction frame. -/
def pullbackCoordinates (a : P ⟶ X) {F : X.Modules} {U : X.Opens}
    (A : ModuleTrivialOn F U) :
    ModuleTrivialOn ((Scheme.Modules.pullback a).obj F) (a ⁻¹ᵁ U) :=
  lineCoordinatesOfRestrictionIso (pullbackLocalFrame a F U (restrictionFrame A))

theorem pullbackCoordinates_generator (a : P ⟶ X) {F : X.Modules} {U : X.Opens}
    (A : ModuleTrivialOn F U) :
    (pullbackCoordinates a A).e (a ⁻¹ᵁ U) le_rfl
      (serrePullbackSection a F U ((A.e U le_rfl).symm 1)) = 1 :=
  serrePullbackLineCoordinates_generator_typed a F U (restrictionFrame A)
    ((A.e U le_rfl).symm 1) (restrictionFrame_generator A)

/-- On every subopen, these actual pullback coordinates preserve the original scalar. -/
theorem pullbackCoordinates_section (a : P ⟶ X) {F : X.Modules} {U : X.Opens}
    (A : ModuleTrivialOn F U) (W : P.Opens) (hW : W ≤ a ⁻¹ᵁ U) (x : Γ(F, U)) :
    (pullbackCoordinates a A).e W hW (pulledSection a F U W hW x) =
      a.appLE U W hW (A.e U le_rfl x) := by
  have hx : x = (A.e U le_rfl x) • (A.e U le_rfl).symm 1 := by
    apply (A.e U le_rfl).injective
    simp only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hgen : (pullbackCoordinates a A).e W hW
      (pulledSection a F U W hW ((A.e U le_rfl).symm 1)) = 1 := by
    change (pullbackCoordinates a A).e W hW
      (((Scheme.Modules.pullback a).obj F).presheaf.map (homOfLE hW).op
        (serrePullbackSection a F U ((A.e U le_rfl).symm 1))) = 1
    rw [(pullbackCoordinates a A).res _ _ le_rfl hW,
      pullbackCoordinates_generator, map_one]
  calc
    _ = (pullbackCoordinates a A).e W hW
        (pulledSection a F U W hW ((A.e U le_rfl x) • (A.e U le_rfl).symm 1)) :=
      congrArg _ (congrArg (pulledSection a F U W hW) hx)
    _ = _ := by rw [pulledSection_smul, map_smul, hgen, smul_eq_mul, mul_one]

def openAlgebra (f : X ⟶ Spec (.of R)) (U : X.Opens) : Algebra R Γ(X, U) :=
  (scalarHom f U).hom.toAlgebra

abbrev OpenTensorRing (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R))
    (U : X.Opens) (V : Y.Opens) :=
  letI := openAlgebra f U
  letI := openAlgebra g V
  Γ(X, U) ⊗[R] Γ(Y, V)

theorem scalarHom_spec (f : X ⟶ Spec (.of R)) (U : X.Opens) (hU : IsAffineOpen U) :
    Spec.map (scalarHom f U) = hU.isoSpec.inv ≫ U.ι ≫ f := by
  have hc := IsAffineOpen.SpecMap_appLE_fromSpec f
    (isAffineOpen_top (Spec (.of R))) hU (show U ≤ f ⁻¹ᵁ ⊤ by simp)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at hc
  simpa only [scalarHom, Spec.map_comp, IsAffineOpen.fromSpec, Category.assoc] using hc

section OpenGeometry
variable (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R))
  (a : P ⟶ X) (b : P ⟶ Y) (h : IsPullback a b f g)
  (U : X.Opens) (V : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)

abbrev productOpen : P.Opens := a ⁻¹ᵁ U ⊓ b ⁻¹ᵁ V

include h in
/-- Restriction of the actual cartesian square to the two original opens. -/
theorem openPullback :
    IsPullback (a.resLE U (productOpen a b U V) inf_le_left)
      (b.resLE V (productOpen a b U V) inf_le_right) (U.ι ≫ f) (V.ι ≫ g) := by
  let H := Scheme.Hom.isPullback_resLE h (US := ⊤) (UT := V) (UX := U)
    (by simp) (by simp) (UY := productOpen a b U V) rfl
  refine H.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (Spec (.of R)).topIso ?_ ?_ ?_ ?_
  · simp
  · simp
  · change f.resLE ⊤ U _ ≫ (⊤ : (Spec (.of R)).Opens).ι = U.ι ≫ f
    exact Scheme.Hom.resLE_comp_ι f _
  · change g.resLE ⊤ V _ ≫ (⊤ : (Spec (.of R)).Opens).ι = V.ι ≫ g
    exact Scheme.Hom.resLE_comp_ι g _

def openCoordinatePullback :
    letI := openAlgebra f U
    letI := openAlgebra g V
    IsPullback
      (a.resLE U (productOpen a b U V) inf_le_left ≫ hU.isoSpec.hom)
      (b.resLE V (productOpen a b U V) inf_le_right ≫ hV.isoSpec.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))))
      (Spec.map (CommRingCat.ofHom (algebraMap R Γ(Y, V)))) := by
  letI := openAlgebra f U
  letI := openAlgebra g V
  refine (openPullback f g a b h U V).of_iso (Iso.refl _) hU.isoSpec hV.isoSpec
    (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · change (U.ι ≫ f) ≫ 𝟙 _ = hU.isoSpec.hom ≫ Spec.map (scalarHom f U)
    rw [scalarHom_spec f U hU]
    simp only [IsAffineOpen.fromSpec, ← Category.assoc, Iso.hom_inv_id,
      Category.id_comp, Category.comp_id]
  · change (V.ι ≫ g) ≫ 𝟙 _ = hV.isoSpec.hom ≫ Spec.map (scalarHom g V)
    rw [scalarHom_spec g V hV]
    simp only [IsAffineOpen.fromSpec, ← Category.assoc, Iso.hom_inv_id,
      Category.id_comp, Category.comp_id]

def openProductSpecIso :
    letI := openAlgebra f U
    letI := openAlgebra g V
    (productOpen a b U V).toScheme ≅ Spec (.of (OpenTensorRing f g U V)) := by
  letI := openAlgebra f U
  letI := openAlgebra g V
  exact (openCoordinatePullback f g a b h U V hU hV).isoPullback ≪≫
    pullbackSpecIso R Γ(X, U) Γ(Y, V)

@[reassoc] theorem openProductSpecIso_hom_left :
    letI := openAlgebra f U
    letI := openAlgebra g V
    (openProductSpecIso f g a b h U V hU hV).hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : Γ(X, U) →+* OpenTensorRing f g U V)) =
        a.resLE U (productOpen a b U V) inf_le_left ≫ hU.isoSpec.hom := by
  letI := openAlgebra f U
  letI := openAlgebra g V
  simp only [openProductSpecIso, Iso.trans_hom, Category.assoc,
    pullbackSpecIso_hom_fst, IsPullback.isoPullback_hom_fst]

@[reassoc] theorem openProductSpecIso_hom_right :
    letI := openAlgebra f U
    letI := openAlgebra g V
    (openProductSpecIso f g a b h U V hU hV).hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight.toRingHom : Γ(Y, V) →+* OpenTensorRing f g U V)) =
        b.resLE V (productOpen a b U V) inf_le_right ≫ hV.isoSpec.hom := by
  letI := openAlgebra f U
  letI := openAlgebra g V
  change (openProductSpecIso f g a b h U V hU hV).hom ≫ Spec.map (CommRingCat.ofHom
    (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight :
      Γ(Y, V) →ₐ[R] OpenTensorRing f g U V))) = _
  simp only [openProductSpecIso, Iso.trans_hom, Category.assoc,
    pullbackSpecIso_hom_snd, IsPullback.isoPullback_hom_snd]

/-- The ring equivalence retains the sections of the original product open. -/
def openProductSectionRingEquiv :
    letI := openAlgebra f U
    letI := openAlgebra g V
    OpenTensorRing f g U V ≃+* Γ(P, productOpen a b U V) := by
  letI := openAlgebra f U
  letI := openAlgebra g V
  exact (((Scheme.ΓSpecIso (.of (OpenTensorRing f g U V))).symm ≪≫
    Scheme.Γ.mapIso (openProductSpecIso f g a b h U V hU hV).op) ≪≫
      (productOpen a b U V).topIso).commRingCatIsoToRingEquiv

omit [CommRing R] in
private theorem gammaSpec_inv_pullback {A B : CommRingCat} {Z : Scheme}
    (φ : A ⟶ B) (i : Z ⟶ Spec B) :
    φ ≫ (Scheme.ΓSpecIso B).inv ≫ i.appTop =
      (Scheme.ΓSpecIso A).inv ≫ (i ≫ Spec.map φ).appTop := by
  simpa only [Category.assoc, Scheme.Hom.comp_appTop] using
    congrArg (fun k => k ≫ i.appTop) (Scheme.ΓSpecIso_inv_naturality φ)

theorem openProductSectionRingEquiv_includeLeft (x : Γ(X, U)) :
    letI := openAlgebra f U
    letI := openAlgebra g V
    openProductSectionRingEquiv f g a b h U V hU hV (x ⊗ₜ[R] (1 : Γ(Y, V))) =
      a.appLE U (productOpen a b U V) inf_le_left x := by
  letI := openAlgebra f U
  letI := openAlgebra g V
  have hc := gammaSpec_inv_pullback (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := Γ(X, U)) (B := Γ(Y, V))))
      (openProductSpecIso f g a b h U V hU hV).hom
  rw [openProductSpecIso_hom_left, Scheme.Hom.comp_appTop,
    IsAffineOpen.isoSpec_hom_appTop] at hc
  have hx := congrArg (fun k => k.hom x) hc
  have ht := congrArg (fun r => (productOpen a b U V).topIso.hom r) hx
  have hr := ConcreteCategory.congr_hom
    (arrowResLEAppIso a U (productOpen a b U V) inf_le_left).hom.w
      (U.topIso.inv x)
  change a.appLE U (productOpen a b U V) inf_le_left (U.topIso.hom (U.topIso.inv x)) =
    (productOpen a b U V).topIso.hom
      ((a.resLE U (productOpen a b U V) inf_le_left).appTop (U.topIso.inv x)) at hr
  calc
    _ = (productOpen a b U V).topIso.hom
        ((a.resLE U (productOpen a b U V) inf_le_left).appTop (U.topIso.inv x)) := by
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, openProductSectionRingEquiv,
        CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        Algebra.TensorProduct.includeLeftRingHom_apply] using ht
    _ = _ := by simpa only [Iso.inv_hom_id_apply] using hr.symm

theorem openProductSectionRingEquiv_includeRight (y : Γ(Y, V)) :
    letI := openAlgebra f U
    letI := openAlgebra g V
    openProductSectionRingEquiv f g a b h U V hU hV ((1 : Γ(X, U)) ⊗ₜ[R] y) =
      b.appLE V (productOpen a b U V) inf_le_right y := by
  letI := openAlgebra f U
  letI := openAlgebra g V
  have hc := gammaSpec_inv_pullback (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := R) (A := Γ(X, U)) (B := Γ(Y, V))).toRingHom)
      (openProductSpecIso f g a b h U V hU hV).hom
  rw [openProductSpecIso_hom_right, Scheme.Hom.comp_appTop,
    IsAffineOpen.isoSpec_hom_appTop] at hc
  have hy := congrArg (fun k => k.hom y) hc
  have ht := congrArg (fun r => (productOpen a b U V).topIso.hom r) hy
  have hr := ConcreteCategory.congr_hom
    (arrowResLEAppIso b V (productOpen a b U V) inf_le_right).hom.w
      (V.topIso.inv y)
  change b.appLE V (productOpen a b U V) inf_le_right (V.topIso.hom (V.topIso.inv y)) =
    (productOpen a b U V).topIso.hom
      ((b.resLE V (productOpen a b U V) inf_le_right).appTop (V.topIso.inv y)) at hr
  calc
    _ = (productOpen a b U V).topIso.hom
        ((b.resLE V (productOpen a b U V) inf_le_right).appTop (V.topIso.inv y)) := by
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, openProductSectionRingEquiv,
        CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.includeRight_apply] using ht
    _ = _ := by simpa only [Iso.inv_hom_id_apply] using hr.symm

theorem openProductSectionRingEquiv_tmul (x : Γ(X, U)) (y : Γ(Y, V)) :
    letI := openAlgebra f U
    letI := openAlgebra g V
    openProductSectionRingEquiv f g a b h U V hU hV (x ⊗ₜ[R] y) =
      a.appLE U (productOpen a b U V) inf_le_left x *
        b.appLE V (productOpen a b U V) inf_le_right y := by
  letI := openAlgebra f U
  letI := openAlgebra g V
  have ht : x ⊗ₜ[R] y = (x ⊗ₜ[R] (1 : Γ(Y, V))) * ((1 : Γ(X, U)) ⊗ₜ[R] y) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [ht, map_mul, openProductSectionRingEquiv_includeLeft,
    openProductSectionRingEquiv_includeRight]

end OpenGeometry

/-- A genuine covering family of natural frames supplies local rank one. -/
theorem locallyRankOne_of_frames {Z : Scheme.{0}} {H : Z.Modules}
    {ι : Type} (O : ι → Z.Opens) (A : ∀ i, ModuleTrivialOn H (O i))
    (hO : (⨆ i, O i) = ⊤) : LocallyRankOne H := by
  intro z
  have hz : z ∈ ⨆ i, O i := by rw [hO]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hz
  exact ⟨O i, hi, ⟨restrictionFrame (A i)⟩⟩

/-- Actual tensor coordinates together with their literal unit normalization. -/
structure NormalizedTensorCoordinates {Z : Scheme.{0}} (H J : Z.Modules)
    (W : Z.Opens) (A : ModuleTrivialOn H W) (B : ModuleTrivialOn J W) where
  coordinate : Γ(sheafTensor H J, W) ≃ₗ[Γ(Z, W)] Γ(Z, W)
  tmul : ∀ x : Γ(H, W), ∀ y : Γ(J, W),
    coordinate (sheafTensorSection H J W (x ⊗ₜ[Γ(Z, W)] y)) =
      A.e W le_rfl x * B.e W le_rfl y

/-- Add the specified frame open to a genuine common frame cover; the tensor
comparison is the existing sheafified chart multiplication on that cover. -/
def normalizedTensorCoordinates {Z : Scheme.{0}} {H J : Z.Modules}
    (hH : LocallyRankOne H) (hJ : LocallyRankOne J) (W : Z.Opens)
    (A : ModuleTrivialOn H W) (B : ModuleTrivialOn J W) :
    NormalizedTensorCoordinates H J W A B := by
  choose OH hxH tH using hH
  choose OJ hxJ tJ using hJ
  let O : Option Z → Z.Opens := fun i => match i with
    | none => W
    | some z => OH z ⊓ OJ z
  let C : ∀ i, ModuleTrivialOn H (O i) := fun i => match i with
    | none => A
    | some z => (lineCoordinatesOfRestrictionIso (tH z).some).mono inf_le_left
  let D : ∀ i, ModuleTrivialOn J (O i) := fun i => match i with
    | none => B
    | some z => (lineCoordinatesOfRestrictionIso (tJ z).some).mono inf_le_right
  have hO : (⨆ i, O i) = ⊤ := by
    apply top_unique
    intro z hz
    exact Opens.mem_iSup.mpr ⟨some z, hxH z, hxJ z⟩
  exact {
    coordinate := tensorLineCoordinate O C D hO none W le_rfl
    tmul := fun x y => tensorLineCoordinate_tmul O C D hO none W le_rfl x y }

section LocalFrames
variable (a : P ⟶ X) (b : P ⟶ Y) (F : X.Modules) (G : Y.Modules)
  (U : X.Opens) (V : Y.Opens) (A : ModuleTrivialOn F U) (B : ModuleTrivialOn G V)
  (hF : LocallyRankOne F) (hG : LocallyRankOne G)

/-- Coordinates of the original external tensor sheaf on the original product open. -/
def externalOpenCoordinate :
    Γ(externalSheaf a b F G, productOpen a b U V) ≃ₗ[Γ(P, productOpen a b U V)]
      Γ(P, productOpen a b U V) :=
  (normalizedTensorCoordinates (pullback_locallyRankOne a F hF)
    (pullback_locallyRankOne b G hG) (productOpen a b U V)
    ((pullbackCoordinates a A).mono inf_le_left)
    ((pullbackCoordinates b B).mono inf_le_right)).coordinate

theorem externalOpenCoordinate_section (x : Γ(F, U)) (y : Γ(G, V)) :
    externalOpenCoordinate a b F G U V A B hF hG
      (externalSection a b F G U V (productOpen a b U V) inf_le_left inf_le_right x y) =
      a.appLE U (productOpen a b U V) inf_le_left (A.e U le_rfl x) *
        b.appLE V (productOpen a b U V) inf_le_right (B.e V le_rfl y) := by
  have hc := (normalizedTensorCoordinates (pullback_locallyRankOne a F hF)
    (pullback_locallyRankOne b G hG) (productOpen a b U V)
    ((pullbackCoordinates a A).mono inf_le_left)
    ((pullbackCoordinates b B).mono inf_le_right)).tmul
      (pulledSection a F U (productOpen a b U V) inf_le_left x)
      (pulledSection b G V (productOpen a b U V) inf_le_right y)
  change externalOpenCoordinate a b F G U V A B hF hG
      (externalSection a b F G U V (productOpen a b U V) inf_le_left inf_le_right x y) =
    (pullbackCoordinates a A).e _ inf_le_left _ *
      (pullbackCoordinates b B).e _ inf_le_right _ at hc
  rw [pullbackCoordinates_section, pullbackCoordinates_section] at hc
  exact hc

end LocalFrames

/-- Original local coordinates, with precisely the original base-ring action. -/
def baseOpenFrameCoordinate (f : X ⟶ Spec (.of R)) (F : X.Modules) (U : X.Opens)
    (A : ModuleTrivialOn F U) :
    letI := sectionModule f F U
    letI := openAlgebra f U
    Γ(F, U) ≃ₗ[R] Γ(X, U) := by
  letI := sectionModule f F U
  letI := openAlgebra f U
  exact {
    toFun := A.e U le_rfl
    invFun := (A.e U le_rfl).symm
    left_inv := (A.e U le_rfl).left_inv
    right_inv := (A.e U le_rfl).right_inv
    map_add' := (A.e U le_rfl).map_add
    map_smul' := fun r x => by
      change A.e U le_rfl (scalarMap f U r • x) =
        scalarMap f U r * A.e U le_rfl x
      rw [map_smul]; rfl }

def tensorOpenFrameCoordinate (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R))
    (F : X.Modules) (G : Y.Modules) (U : X.Opens) (V : Y.Opens)
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn G V) :
    letI := sectionModule f F U
    letI := sectionModule g G V
    letI := openAlgebra f U
    letI := openAlgebra g V
    Γ(F, U) ⊗[R] Γ(G, V) ≃ₗ[R] OpenTensorRing f g U V := by
  letI := sectionModule f F U
  letI := sectionModule g G V
  letI := openAlgebra f U
  letI := openAlgebra g V
  exact TensorProduct.congr (baseOpenFrameCoordinate f F U A) (baseOpenFrameCoordinate g G V B)

section OpenInverse
variable (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R))
  (a : P ⟶ X) (b : P ⟶ Y) (h : IsPullback a b f g)
  (F : X.Modules) (G : Y.Modules) (U : X.Opens) (V : Y.Opens)
  (hU : IsAffineOpen U) (hV : IsAffineOpen V)
  (A : ModuleTrivialOn F U) (B : ModuleTrivialOn G V)
  (hF : LocallyRankOne F) (hG : LocallyRankOne G)

/-- The actual map is literal affine-ring multiplication in its constructed coordinates. -/
theorem externalTensorMap_coordinate :
    letI := sectionModule f F U
    letI := sectionModule g G V
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) (productOpen a b U V)
    letI := openAlgebra f U
    letI := openAlgebra g V
    ∀ z : Γ(F, U) ⊗[R] Γ(G, V),
      externalOpenCoordinate a b F G U V A B hF hG
        (externalTensorMap f g a b h.w F G U V (productOpen a b U V)
          inf_le_left inf_le_right z) =
      openProductSectionRingEquiv f g a b h U V hU hV
        (tensorOpenFrameCoordinate f g F G U V A B z) := by
  letI := sectionModule f F U
  letI := sectionModule g G V
  letI := sectionModule (a ≫ f) (externalSheaf a b F G) (productOpen a b U V)
  letI := openAlgebra f U
  letI := openAlgebra g V
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
      rw [externalTensorMap_tmul, externalOpenCoordinate_section]
      change _ = openProductSectionRingEquiv f g a b h U V hU hV
        (A.e U le_rfl x ⊗ₜ[R] B.e V le_rfl y)
      rw [openProductSectionRingEquiv_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

include hU hV A B hF hG in
/-- Bijectivity is derived from actual affine geometry and genuine local frames. -/
theorem externalTensorMap_bijective :
    letI := sectionModule f F U
    letI := sectionModule g G V
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) (productOpen a b U V)
    Function.Bijective (externalTensorMap f g a b h.w F G U V (productOpen a b U V)
      inf_le_left inf_le_right) := by
  letI := sectionModule f F U
  letI := sectionModule g G V
  letI := sectionModule (a ≫ f) (externalSheaf a b F G) (productOpen a b U V)
  letI := openAlgebra f U
  letI := openAlgebra g V
  constructor
  · intro x y he
    apply (tensorOpenFrameCoordinate f g F G U V A B).injective
    apply (openProductSectionRingEquiv f g a b h U V hU hV).injective
    rw [← externalTensorMap_coordinate f g a b h F G U V hU hV A B hF hG x,
      ← externalTensorMap_coordinate f g a b h F G U V hU hV A B hF hG y, he]
  · intro y
    refine ⟨(tensorOpenFrameCoordinate f g F G U V A B).symm
      ((openProductSectionRingEquiv f g a b h U V hU hV).symm
        (externalOpenCoordinate a b F G U V A B hF hG y)), ?_⟩
    apply (externalOpenCoordinate a b F G U V A B hF hG).injective
    rw [externalTensorMap_coordinate f g a b h F G U V hU hV A B hF hG,
      LinearEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-- The original external tensor map on the original product open, with proved inverse. -/
def openExternalTensorIso :
    letI := sectionModule f F U
    letI := sectionModule g G V
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) (productOpen a b U V)
    Γ(F, U) ⊗[R] Γ(G, V) ≃ₗ[R] Γ(externalSheaf a b F G, productOpen a b U V) := by
  letI := sectionModule f F U
  letI := sectionModule g G V
  letI := sectionModule (a ≫ f) (externalSheaf a b F G) (productOpen a b U V)
  exact LinearEquiv.ofBijective (externalTensorMap f g a b h.w F G U V
    (productOpen a b U V) inf_le_left inf_le_right)
    (externalTensorMap_bijective f g a b h F G U V hU hV A B hF hG)

@[simp] theorem openExternalTensorIso_apply :
    letI := sectionModule f F U
    letI := sectionModule g G V
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) (productOpen a b U V)
    ∀ z : Γ(F, U) ⊗[R] Γ(G, V),
      openExternalTensorIso f g a b h F G U V hU hV A B hF hG z =
        externalTensorMap f g a b h.w F G U V (productOpen a b U V)
          inf_le_left inf_le_right z := by
  intro z
  rfl

/-- Its inverse reverses the actual normalized sheaf and affine ring coordinates. -/
theorem openExternalTensorIso_symm :
    letI := sectionModule f F U
    letI := sectionModule g G V
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) (productOpen a b U V)
    letI := openAlgebra f U
    letI := openAlgebra g V
    ∀ y : Γ(externalSheaf a b F G, productOpen a b U V),
      (openExternalTensorIso f g a b h F G U V hU hV A B hF hG).symm y =
        (tensorOpenFrameCoordinate f g F G U V A B).symm
          ((openProductSectionRingEquiv f g a b h U V hU hV).symm
            (externalOpenCoordinate a b F G U V A B hF hG y)) := by
  letI := sectionModule f F U
  letI := sectionModule g G V
  letI := sectionModule (a ≫ f) (externalSheaf a b F G) (productOpen a b U V)
  letI := openAlgebra f U
  letI := openAlgebra g V
  intro y
  apply (openExternalTensorIso f g a b h F G U V hU hV A B hF hG).injective
  rw [LinearEquiv.apply_symm_apply, openExternalTensorIso_apply]
  apply (externalOpenCoordinate a b F G U V A B hF hG).injective
  rw [externalTensorMap_coordinate f g a b h F G U V hU hV A B hF hG,
    LinearEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-- Changing the local frame changes the coordinate construction while the
proved equivalence remains the original actual external tensor map. -/
theorem openExternalTensorIso_frame_independent
    (A' : ModuleTrivialOn F U) (B' : ModuleTrivialOn G V) :
    letI := sectionModule f F U
    letI := sectionModule g G V
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) (productOpen a b U V)
    openExternalTensorIso f g a b h F G U V hU hV A B hF hG =
      openExternalTensorIso f g a b h F G U V hU hV A' B' hF hG := by
  apply LinearEquiv.ext
  intro z
  rfl

end OpenInverse

end ArithCoh.Mumford.ExternalTensorOpenIso
