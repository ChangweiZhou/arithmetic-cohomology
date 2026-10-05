module

public import RequestProject.SerreLambda.AffineResolutionExt
public import RequestProject.SerreLambda.FramedEquationExtCoordinates

/-! The two degree-zero normalizations needed to compare the actual P¹ S3B
cycle map with evaluation: augmentation followed by an actual Hom morphism
represents its `Ext.mk₀` class, and empty-equation coordinates evaluate that
morphism on the original source-frame unit. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CochainComplex HomComplex
open ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

section Augmentation

variable {B : Type} [CommRing B] {M W : ModuleCat B}
  (P : ProjectiveResolution M) (β : M ⟶ W)

private theorem degreeZeroCocycle_shiftedHom
    {F G : CochainComplex (ModuleCat B) ℤ} (g : F ⟶ G) :
    Cocycle.equivHomShift.symm (Cocycle.ofHom g) = ShiftedHom.mk₀ (0 : ℤ) rfl g := by
  ext i
  simp [Cocycle.equivHomShift_symm_apply, ShiftedHom.mk₀,
    Cochain.rightShift_v, CategoryTheory.shiftFunctorZero',
    CochainComplex.shiftFunctorZero_inv_app_f, HomologicalComplex.XIsoOfEq]

/-- The original augmentation representative with every cochain index fixed
before its closedness proof is elaborated. -/
def degreeZeroAugmentationCycle
    (h : P.complex.d 1 0 ≫ (P.π.f 0 ≫ β) = 0) :
    Cocycle P.cochainComplex ((CochainComplex.singleFunctor (ModuleCat B) 0).obj W) 0 :=
  Cocycle.toSingleMk (K := P.cochainComplex) (p := 0) (q := 0) (n := 0)
    ((P.cochainComplexXIso 0 0 rfl).hom ≫ (P.π.f 0 ≫ β))
    rfl (-1) (by decide)
    (by
      rw [P.cochainComplex_d (-1) 0 1 0 rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [h, comp_zero])

/-- The actual degree-zero cocycle uses precisely the augmentation component
of the original resolution, without an unspecified identification. -/
theorem degreeZeroAugmentationCocycle
    (h : P.complex.d 1 0 ≫ (P.π.f 0 ≫ β) = 0) :
    degreeZeroAugmentationCycle P β h =
      Cocycle.ofHom (P.π' ≫ (CochainComplex.singleFunctor (ModuleCat B) 0).map β) := by
  apply Cocycle.ext
  apply (Cochain.toSingleEquiv (show (0 : ℤ) + 0 = 0 from rfl)).injective
  simp [degreeZeroAugmentationCycle, Cochain.toSingleEquiv, P.π'_f_zero, CochainComplex.singleFunctor,
    CochainComplex.singleFunctors, HomologicalComplex.single_map_f_self]

/-- Augmentation followed by an actual morphism represents its original
degree-zero Ext class. This pins the S3B codimension-zero normalization. -/
theorem extMk_augmentation_zero
    (h : P.complex.d 1 0 ≫ (P.π.f 0 ≫ β) = 0) :
    P.extMk (P.π.f 0 ≫ β) 1 rfl h = Ext.mk₀ β := by
  letI := HasDerivedCategory.standard (ModuleCat B)
  apply Ext.ext
  rw [P.extMk_hom]
  change (ShiftedHom.mk₀ (0 : ℤ) rfl
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat B) 0).hom.app M ≫
        inv (DerivedCategory.Q.map P.π'))).comp
    ((ShiftedHom.map (Cocycle.equivHomShift.symm (degreeZeroAugmentationCycle P β h))
      DerivedCategory.Q).comp
      (ShiftedHom.mk₀ (0 : ℤ) rfl
        ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat B) 0).inv.app W)) (zero_add 0))
    (add_zero 0) = (Ext.mk₀ β).hom
  rw [degreeZeroAugmentationCocycle P β h,
    degreeZeroCocycle_shiftedHom, ShiftedHom.map_mk₀]
  simp only [ShiftedHom.mk₀_comp_mk₀, Functor.map_comp,
    Category.assoc, IsIso.inv_hom_id_assoc, Ext.mk₀_hom]
  congr 1

end Augmentation

section EmptyFrame

variable {B : Type} [CommRing B] {M W : ModuleCat B}

/-- In the empty-equation branch the actual framed top-Ext coordinate is
the original morphism evaluated on the original source-frame unit, then
read in the original coefficient frame. All signs and scalars are fixed. -/
theorem framedEquationExtCoordinate_zero_mk
    (f : Fin 0 → B) (hf : RegularEquationFamily 0 f)
    (I : Ideal B) (hfI : familyIdeal f = I)
    (eM : M ≅ ModuleCat.of B (B ⧸ I)) (eW : W ≅ ModuleCat.of B B)
    (β : M ⟶ W) :
    framedEquationExtCoordinate f hf I hfI eM eW (Ext.mk₀ β) =
      Ideal.Quotient.mk I (eW.hom (β (eM.inv 1))) := by
  subst I
  rw [framedEquationExtCoordinate, equationExtModuleFrameAtIdeal_apply]
  simp only [Nat.zero_mul, Nat.zero_sub, Nat.zero_div, pow_zero, one_mul,
    framedExtEquiv_apply, Ext.mk₀_comp_mk₀]
  apply (zeroEquationQuotientEquiv f).injective
  change zeroEquationQuotientEquiv f
      (equationZeroExtQuotientEquiv f (Ext.mk₀ (eM.inv ≫ β ≫ eW.hom))) = _
  rw [equationZeroExtQuotientEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, equationZeroExtScalarEquiv_mk,
    zeroEquationQuotientEquiv_symm_one, zeroEquationQuotientEquiv_mk]
  rfl

/-- The same normalization applies to the actual augmentation representative,
which is the representative used by the degree-zero S3B cycle map. -/
theorem framedEquationExtCoordinate_zero_augmentation
    (f : Fin 0 → B) (hf : RegularEquationFamily 0 f)
    (I : Ideal B) (hfI : familyIdeal f = I)
    (eM : M ≅ ModuleCat.of B (B ⧸ I)) (eW : W ≅ ModuleCat.of B B)
    (P : ProjectiveResolution M) (β : M ⟶ W)
    (h : P.complex.d 1 0 ≫ (P.π.f 0 ≫ β) = 0) :
    framedEquationExtCoordinate f hf I hfI eM eW
      (P.extMk (P.π.f 0 ≫ β) 1 rfl h) =
      Ideal.Quotient.mk I (eW.hom (β (eM.inv 1))) := by
  rw [extMk_augmentation_zero P β h]
  exact framedEquationExtCoordinate_zero_mk f hf I hfI eM eW β

end EmptyFrame

end ArithCoh.SerreLambda
