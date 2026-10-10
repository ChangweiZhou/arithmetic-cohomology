module

public import RequestProject.Mumford.ExternalTensorBalanced
public import RequestProject.Mumford.ProductAffineCharts

/-!
# Genuine affine product coordinates for external tensor sections

The affine fibre-product presentation gives an actual section-ring equivalence.
The pullback and tensor units preserve the coefficients of genuine sheaf frames.
These coordinates compare the previously constructed external section map with
literal multiplication in the actual tensor-product section ring.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Opposite TopologicalSpace
open scoped TensorProduct

namespace ArithCoh.Mumford.ExternalTensorAffineIso

open ExternalTensorBalanced ExternalTensorSections
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda

variable {R : Type} [CommRing R] {P X Y : Scheme.{0}}

theorem scalarHom_top (f : X ⟶ Spec (.of R)) :
    scalarHom f ⊤ = ProductAffineCharts.structureScalar R f := by
  simp [scalarHom, ProductAffineCharts.structureScalar, Scheme.Hom.appLE]

def leftAlgebra (f : X ⟶ Spec (.of R)) : Algebra R Γ(X, ⊤) :=
  (ProductAffineCharts.structureScalar R f).hom.toAlgebra

def rightAlgebra (g : Y ⟶ Spec (.of R)) : Algebra R Γ(Y, ⊤) :=
  (ProductAffineCharts.structureScalar R g).hom.toAlgebra

abbrev TensorRing (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R)) :=
  letI := leftAlgebra f
  letI := rightAlgebra g
  Γ(X, ⊤) ⊗[R] Γ(Y, ⊤)

section ProductCoordinates

variable [IsAffine X] [IsAffine Y]
  (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R)) (a : P ⟶ X) (b : P ⟶ Y)
  (h : IsPullback a b f g)

def productCoordinatePullback :
    letI := leftAlgebra f
    letI := rightAlgebra g
    IsPullback (a ≫ X.isoSpec.hom) (b ≫ Y.isoSpec.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, ⊤))))
      (Spec.map (CommRingCat.ofHom (algebraMap R Γ(Y, ⊤)))) := by
  letI := leftAlgebra f
  letI := rightAlgebra g
  refine h.of_iso (Iso.refl _) X.isoSpec Y.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · change f ≫ 𝟙 _ = X.isoSpec.hom ≫ Spec.map (ProductAffineCharts.structureScalar R f)
    rw [ProductAffineCharts.structureScalar_spec]
    simp
  · change g ≫ 𝟙 _ = Y.isoSpec.hom ≫ Spec.map (ProductAffineCharts.structureScalar R g)
    rw [ProductAffineCharts.structureScalar_spec]
    simp

/-- The actual affine fibre product has its genuine tensor spectrum presentation. -/
def productSpecIso :
    letI := leftAlgebra f
    letI := rightAlgebra g
    P ≅ Spec (.of (TensorRing f g)) := by
  letI := leftAlgebra f
  letI := rightAlgebra g
  exact (productCoordinatePullback f g a b h).isoPullback ≪≫
    pullbackSpecIso R Γ(X, ⊤) Γ(Y, ⊤)

@[reassoc] theorem productSpecIso_hom_left :
    letI := leftAlgebra f
    letI := rightAlgebra g
    (productSpecIso f g a b h).hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : Γ(X, ⊤) →+* TensorRing f g)) =
        a ≫ X.isoSpec.hom := by
  letI := leftAlgebra f
  letI := rightAlgebra g
  simp only [productSpecIso, Iso.trans_hom, Category.assoc,
    pullbackSpecIso_hom_fst, IsPullback.isoPullback_hom_fst]

@[reassoc] theorem productSpecIso_hom_right :
    letI := leftAlgebra f
    letI := rightAlgebra g
    (productSpecIso f g a b h).hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight.toRingHom : Γ(Y, ⊤) →+* TensorRing f g)) =
        b ≫ Y.isoSpec.hom := by
  letI := leftAlgebra f
  letI := rightAlgebra g
  change (productSpecIso f g a b h).hom ≫ Spec.map (CommRingCat.ofHom
    (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight :
      Γ(Y, ⊤) →ₐ[R] TensorRing f g))) = _
  simp only [productSpecIso, Iso.trans_hom, Category.assoc,
    pullbackSpecIso_hom_snd, IsPullback.isoPullback_hom_snd]

/-- Global sections of the actual affine presentation, with its genuine inverse. -/
def productSectionRingEquiv :
    letI := leftAlgebra f
    letI := rightAlgebra g
    TensorRing f g ≃+* Γ(P, ⊤) := by
  letI := leftAlgebra f
  letI := rightAlgebra g
  exact ((Scheme.ΓSpecIso (.of (TensorRing f g))).symm ≪≫
    Scheme.Γ.mapIso (productSpecIso f g a b h).op).commRingCatIsoToRingEquiv

private theorem gammaSpec_inv_pullback {A B : CommRingCat} {Z : Scheme}
    (φ : A ⟶ B) (i : Z ⟶ Spec B) :
    φ ≫ (Scheme.ΓSpecIso B).inv ≫ i.appTop =
      (Scheme.ΓSpecIso A).inv ≫ (i ≫ Spec.map φ).appTop := by
  simpa only [Category.assoc, Scheme.Hom.comp_appTop] using
    congrArg (fun k => k ≫ i.appTop) (Scheme.ΓSpecIso_inv_naturality φ)

theorem productSectionRingEquiv_includeLeft (x : Γ(X, ⊤)) :
    letI := leftAlgebra f
    letI := rightAlgebra g
    productSectionRingEquiv f g a b h (x ⊗ₜ[R] (1 : Γ(Y, ⊤))) = a.appTop x := by
  letI := leftAlgebra f
  letI := rightAlgebra g
  have hc := gammaSpec_inv_pullback (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := Γ(X, ⊤)) (B := Γ(Y, ⊤))))
    (productSpecIso f g a b h).hom
  rw [productSpecIso_hom_left, Scheme.Hom.comp_appTop,
    Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop] at hc
  have hx := congrArg (fun k => k.hom x) hc
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, productSectionRingEquiv,
    CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    Algebra.TensorProduct.includeLeftRingHom_apply] using hx

theorem productSectionRingEquiv_includeRight (y : Γ(Y, ⊤)) :
    letI := leftAlgebra f
    letI := rightAlgebra g
    productSectionRingEquiv f g a b h ((1 : Γ(X, ⊤)) ⊗ₜ[R] y) = b.appTop y := by
  letI := leftAlgebra f
  letI := rightAlgebra g
  have hc := gammaSpec_inv_pullback (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := R) (A := Γ(X, ⊤)) (B := Γ(Y, ⊤))).toRingHom)
    (productSpecIso f g a b h).hom
  rw [productSpecIso_hom_right, Scheme.Hom.comp_appTop,
    Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop] at hc
  have hy := congrArg (fun k => k.hom y) hc
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, productSectionRingEquiv,
    CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.includeRight_apply] using hy

theorem productSectionRingEquiv_tmul (x : Γ(X, ⊤)) (y : Γ(Y, ⊤)) :
    letI := leftAlgebra f
    letI := rightAlgebra g
    productSectionRingEquiv f g a b h (x ⊗ₜ[R] y) = a.appTop x * b.appTop y := by
  letI := leftAlgebra f
  letI := rightAlgebra g
  have ht : x ⊗ₜ[R] y = (x ⊗ₜ[R] (1 : Γ(Y, ⊤))) * ((1 : Γ(X, ⊤)) ⊗ₜ[R] y) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [ht, map_mul, productSectionRingEquiv_includeLeft, productSectionRingEquiv_includeRight]

end ProductCoordinates

section Frames

variable (a : P ⟶ X) (b : P ⟶ Y) (F : X.Modules) (G : Y.Modules)
  (t : F ≅ SheafOfModules.unit X.ringCatSheaf)
  (u : G ≅ SheafOfModules.unit Y.ringCatSheaf)

def frameSectionsEquiv {Z : Scheme.{0}} {H : Z.Modules}
    (e : H ≅ SheafOfModules.unit Z.ringCatSheaf) : Γ(H, ⊤) ≃ₗ[Γ(Z, ⊤)] Γ(Z, ⊤) :=
  ((SheafOfModules.evaluation Z.ringCatSheaf (op ⊤)).mapIso e).toLinearEquiv

def pullbackFrameIso :
    (Scheme.Modules.pullback a).obj F ≅ SheafOfModules.unit P.ringCatSheaf :=
  (Scheme.Modules.pullback a).mapIso t ≪≫ pullbackUnitIso a

theorem pullbackFrame_section (x : Γ(F, ⊤)) :
    (pullbackFrameIso a F t).hom.app ⊤
      (pulledSection a F ⊤ ⊤ (by simp) x) = a.appTop (t.hom.app ⊤ x) := by
  have hsec : pulledSection a F ⊤ ⊤ (by simp) x = serrePullbackSection a F ⊤ x := by
    change ((Scheme.Modules.pullback a).obj F).val.map (𝟙 (op ⊤))
      (serrePullbackSection a F ⊤ x) = serrePullbackSection a F ⊤ x
    rw [PresheafOfModules.map_id]
    rfl
  rw [hsec]
  have hn := congrArg (fun k => k.app ⊤ x)
    ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.naturality t.hom)
  have hn' : ((Scheme.Modules.pullback a).map t.hom).app ⊤
      (serrePullbackSection a F ⊤ x) =
        serrePullbackSection a (SheafOfModules.unit X.ringCatSheaf) ⊤ (t.hom.app ⊤ x) := by
    simpa only [Scheme.Modules.Hom.comp_app, Functor.id_map, ConcreteCategory.comp_apply]
      using hn.symm
  change (pullbackUnitIso a).hom.app ⊤
    (((Scheme.Modules.pullback a).map t.hom).app ⊤ (serrePullbackSection a F ⊤ x)) = _
  rw [hn']
  exact pullbackUnitIso_unit_top a _

theorem tensorUnit_section {Z : Scheme.{0}} (H : Z.Modules) (W : Z.Opens)
    (r : Γ(Z, W)) (s : Γ(H, W)) :
    (sheafTensorLeftUnitIso H).hom.app W
      (sheafTensorSection (SheafOfModules.unit Z.ringCatSheaf) H W
        (r ⊗ₜ[Γ(Z, W)] s)) = r • s := by
  letI : CategoryTheory.MonoidalCategory (PresheafOfModules.{0} Z.ringCatSheaf.val) :=
    PresheafOfModules.monoidalCategory (R := Z.presheaf)
  rw [sheafTensorSection_post]
  have hc : sheafTensorHomEquiv (SheafOfModules.unit Z.ringCatSheaf) H H
      (sheafTensorLeftUnitIso H).hom = (CategoryTheory.MonoidalCategory.leftUnitor H.val).hom := by
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Z.ringCatSheaf.val)
    change adj.homEquiv _ _ ((PresheafOfModules.sheafification (𝟙 Z.ringCatSheaf.val)).map _ ≫
      adj.counit.app H) = _
    exact (adj.homEquiv _ H).apply_symm_apply (CategoryTheory.MonoidalCategory.leftUnitor H.val).hom
  rw [hc]
  rfl

def externalFrameIso : externalSheaf a b F G ≅ SheafOfModules.unit P.ringCatSheaf :=
  sheafTensorIso (pullbackFrameIso a F t) (pullbackFrameIso b G u) ≪≫
    sheafTensorLeftUnitIso (SheafOfModules.unit P.ringCatSheaf)

def externalFrameCoordinate :
    Γ(externalSheaf a b F G, ⊤) ≃ₗ[Γ(P, ⊤)] Γ(P, ⊤) :=
  frameSectionsEquiv (externalFrameIso a b F G t u)

theorem externalFrameCoordinate_section (x : Γ(F, ⊤)) (y : Γ(G, ⊤)) :
    externalFrameCoordinate a b F G t u
      (externalSection a b F G ⊤ ⊤ ⊤ (by simp) (by simp) x y) =
        a.appTop (t.hom.app ⊤ x) * b.appTop (u.hom.app ⊤ y) := by
  change (sheafTensorLeftUnitIso (SheafOfModules.unit P.ringCatSheaf)).hom.app ⊤
    ((sheafTensorMap (pullbackFrameIso a F t).hom (pullbackFrameIso b G u).hom).app ⊤
      (sheafTensorSection ((Scheme.Modules.pullback a).obj F) ((Scheme.Modules.pullback b).obj G) ⊤
        (pulledSection a F ⊤ ⊤ (by simp) x ⊗ₜ[Γ(P, ⊤)]
          pulledSection b G ⊤ ⊤ (by simp) y))) = _
  rw [sheafTensorSection_map, tensorUnit_section, pullbackFrame_section, pullbackFrame_section]
  rfl

end Frames

/-- A genuine sheaf frame, restricted to the original base scalars. -/
def baseFrameCoordinate {Z : Scheme.{0}} (f : Z ⟶ Spec (.of R)) (H : Z.Modules)
    (e : H ≅ SheafOfModules.unit Z.ringCatSheaf) :
    letI := sectionModule f H ⊤
    letI := leftAlgebra f
    Γ(H, ⊤) ≃ₗ[R] Γ(Z, ⊤) := by
  letI := sectionModule f H ⊤
  letI := leftAlgebra f
  exact
    { toFun := frameSectionsEquiv e
      invFun := (frameSectionsEquiv e).symm
      left_inv := (frameSectionsEquiv e).left_inv
      right_inv := (frameSectionsEquiv e).right_inv
      map_add' := (frameSectionsEquiv e).map_add
      map_smul' := fun r x => by
        change frameSectionsEquiv e (scalarMap f ⊤ r • x) =
          (ProductAffineCharts.structureScalar R f).hom r * frameSectionsEquiv e x
        rw [(frameSectionsEquiv e).map_smul]
        change scalarMap f ⊤ r * frameSectionsEquiv e x = _
        rw [scalarMap, scalarHom_top] }

@[simp] theorem baseFrameCoordinate_apply {Z : Scheme.{0}} (f : Z ⟶ Spec (.of R))
    (H : Z.Modules) (e : H ≅ SheafOfModules.unit Z.ringCatSheaf) (x : Γ(H, ⊤)) :
    baseFrameCoordinate f H e x = e.hom.app ⊤ x := rfl

section AffineInverse

variable [IsAffine X] [IsAffine Y]
  (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R)) (a : P ⟶ X) (b : P ⟶ Y)
  (h : IsPullback a b f g) (F : X.Modules) (G : Y.Modules)
  (t : F ≅ SheafOfModules.unit X.ringCatSheaf)
  (u : G ≅ SheafOfModules.unit Y.ringCatSheaf)

/-- Tensoring the actual frame coordinates gives the genuine source coordinates. -/
def tensorFrameCoordinate :
    letI := sectionModule f F ⊤
    letI := sectionModule g G ⊤
    letI := leftAlgebra f
    letI := rightAlgebra g
    Γ(F, ⊤) ⊗[R] Γ(G, ⊤) ≃ₗ[R] TensorRing f g := by
  letI := sectionModule f F ⊤
  letI := sectionModule g G ⊤
  letI := leftAlgebra f
  letI := rightAlgebra g
  exact TensorProduct.congr (baseFrameCoordinate f F t) (baseFrameCoordinate g G u)

@[simp] theorem tensorFrameCoordinate_tmul (x : Γ(F, ⊤)) (y : Γ(G, ⊤)) :
    letI := sectionModule f F ⊤
    letI := sectionModule g G ⊤
    letI := leftAlgebra f
    letI := rightAlgebra g
    tensorFrameCoordinate f g F G t u (x ⊗ₜ[R] y) =
      TensorProduct.tmul R (M := Γ(X, ⊤)) (N := Γ(Y, ⊤))
        (t.hom.app ⊤ x) (u.hom.app ⊤ y) := rfl

/-- The genuine external section map is precisely the actual affine ring
coordinate map after genuine sheaf frame coordinates. -/
theorem externalTensorMap_coordinate :
    letI := sectionModule f F ⊤
    letI := sectionModule g G ⊤
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) ⊤
    letI := leftAlgebra f
    letI := rightAlgebra g
    ∀ z : Γ(F, ⊤) ⊗[R] Γ(G, ⊤),
      externalFrameCoordinate a b F G t u
        (externalTensorMap f g a b h.w F G ⊤ ⊤ ⊤ (by simp) (by simp) z) =
      productSectionRingEquiv f g a b h (tensorFrameCoordinate f g F G t u z) := by
  letI := sectionModule f F ⊤
  letI := sectionModule g G ⊤
  letI := sectionModule (a ≫ f) (externalSheaf a b F G) ⊤
  letI := leftAlgebra f
  letI := rightAlgebra g
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
      rw [externalTensorMap_tmul, externalFrameCoordinate_section,
        tensorFrameCoordinate_tmul, productSectionRingEquiv_tmul f g a b h]
  | add x y hx hy => simp only [map_add, hx, hy]

include t u in
/-- Bijectivity follows from two constructed coordinate equivalences.  The only
geometric hypotheses are the actual affine pullback square and actual frames. -/
theorem externalTensorMap_bijective :
    letI := sectionModule f F ⊤
    letI := sectionModule g G ⊤
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) ⊤
    Function.Bijective (externalTensorMap f g a b h.w F G ⊤ ⊤ ⊤ (by simp) (by simp)) := by
  letI := sectionModule f F ⊤
  letI := sectionModule g G ⊤
  letI := sectionModule (a ≫ f) (externalSheaf a b F G) ⊤
  letI := leftAlgebra f
  letI := rightAlgebra g
  constructor
  · intro x y he
    apply (tensorFrameCoordinate f g F G t u).injective
    apply (productSectionRingEquiv f g a b h).injective
    rw [← externalTensorMap_coordinate f g a b h F G t u x,
      ← externalTensorMap_coordinate f g a b h F G t u y, he]
  · intro y
    refine ⟨(tensorFrameCoordinate f g F G t u).symm
      ((productSectionRingEquiv f g a b h).symm (externalFrameCoordinate a b F G t u y)), ?_⟩
    apply (externalFrameCoordinate a b F G t u).injective
    rw [externalTensorMap_coordinate f g a b h F G t u,
      LinearEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-- The actual affine external tensor map, with its proved inverse. -/
def affineExternalTensorIso :
    letI := sectionModule f F ⊤
    letI := sectionModule g G ⊤
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) ⊤
    Γ(F, ⊤) ⊗[R] Γ(G, ⊤) ≃ₗ[R] Γ(externalSheaf a b F G, ⊤) := by
  letI := sectionModule f F ⊤
  letI := sectionModule g G ⊤
  letI := sectionModule (a ≫ f) (externalSheaf a b F G) ⊤
  exact LinearEquiv.ofBijective (externalTensorMap f g a b h.w F G ⊤ ⊤ ⊤ (by simp) (by simp))
    (externalTensorMap_bijective f g a b h F G t u)

@[simp] theorem affineExternalTensorIso_apply :
    letI := sectionModule f F ⊤
    letI := sectionModule g G ⊤
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) ⊤
    ∀ z : Γ(F, ⊤) ⊗[R] Γ(G, ⊤),
      affineExternalTensorIso f g a b h F G t u z =
        externalTensorMap f g a b h.w F G ⊤ ⊤ ⊤ (by simp) (by simp) z := by
  intro z
  rfl

/-- The inverse has explicit geometric coordinates, rather than an unspecified
preimage chosen from a final comparison premise. -/
theorem affineExternalTensorIso_symm (y : Γ(externalSheaf a b F G, ⊤)) :
    letI := sectionModule f F ⊤
    letI := sectionModule g G ⊤
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) ⊤
    letI := leftAlgebra f
    letI := rightAlgebra g
    (affineExternalTensorIso f g a b h F G t u).symm y =
      (tensorFrameCoordinate f g F G t u).symm
        ((productSectionRingEquiv f g a b h).symm (externalFrameCoordinate a b F G t u y)) := by
  letI := sectionModule f F ⊤
  letI := sectionModule g G ⊤
  letI := sectionModule (a ≫ f) (externalSheaf a b F G) ⊤
  letI := leftAlgebra f
  letI := rightAlgebra g
  apply (affineExternalTensorIso f g a b h F G t u).injective
  rw [LinearEquiv.apply_symm_apply, affineExternalTensorIso_apply]
  apply (externalFrameCoordinate a b F G t u).injective
  rw [externalTensorMap_coordinate f g a b h F G t u,
      LinearEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-- The resulting comparison is intrinsic: changing the actual frames used to
prove invertibility does not change its map or inverse. -/
theorem affineExternalTensorIso_frame_independent
    (t' : F ≅ SheafOfModules.unit X.ringCatSheaf)
    (u' : G ≅ SheafOfModules.unit Y.ringCatSheaf) :
    letI := sectionModule f F ⊤
    letI := sectionModule g G ⊤
    letI := sectionModule (a ≫ f) (externalSheaf a b F G) ⊤
    affineExternalTensorIso f g a b h F G t u =
      affineExternalTensorIso f g a b h F G t' u' := by
  letI := sectionModule f F ⊤
  letI := sectionModule g G ⊤
  letI := sectionModule (a ≫ f) (externalSheaf a b F G) ⊤
  apply LinearEquiv.ext
  intro z
  rfl

end AffineInverse

end ArithCoh.Mumford.ExternalTensorAffineIso
