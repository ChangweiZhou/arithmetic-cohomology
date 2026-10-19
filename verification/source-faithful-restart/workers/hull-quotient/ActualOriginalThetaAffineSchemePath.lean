import ActualOriginalThetaFiberFunctorPath
import Pi1.FundamentalGroup.Point
import Mathlib.RingTheory.Etale.Finite

/-!
# Restricting actual connected-scheme paths to literal affine algebra fibers

The functor below is only the forward Spec functor on the actual finite-etale
algebras. The fiber comparison uses Spec fully faithfulness and the actual
scheme fiber/Hom equivalence. No affine anti-equivalence or Galois-category
instance for an orbifold replacement is asserted.

The ordinary path theorem is applied to the SAME actual connected scheme
Spec R, then restricted along this forward functor. ConnectedSpace(Spec R)
and the genuine separably closed target fields remain explicit mathematical
conditions. They must be proved on the actual original geometric ring and
fiber maps in the subsequent application. No path/beta, relative pointing,
theta identity or arithmetic section square is an input to this module.

All rings and target fields in this affine scheme bridge are in Type u.
Canonical ULift for a smaller target field is an application step, not an
unidentified scalar change. Source draft until fresh scoped checking.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaAffineSchemePath
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical

variable (R : Type u) [CommRing R]

/-- The literal finite-etale affine scheme of an actual finite-etale R-algebra. -/
def specObject (B : CommAlgCat.FiniteEtale.{u} R) :
    AlgebraicGeometry.FiniteEtale (Spec (.of R)) := by
  letI : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
    rw [IsFiniteEtale.SpecMap_iff, CommRingCat.hom_ofHom,
      RingHom.finiteEtale_algebraMap_iff]
    constructor
  exact AlgebraicGeometry.FiniteEtale.mk
    (Spec.map (CommRingCat.ofHom (algebraMap R B)))

/-- Only the forward Spec functor is required to restrict a real scheme path. -/
def affineSpec : (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ ⥤
    AlgebraicGeometry.FiniteEtale (Spec (.of R)) where
  obj B := specObject R B.unop
  map {B C} f := MorphismProperty.Over.homMk
    (Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom)) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 1
      ext r
      exact f.unop.hom.hom.commutes r)
  map_id B := by
    apply MorphismProperty.Over.Hom.ext
    change Spec.map (𝟙 (CommRingCat.of B.unop)) = 𝟙 _
    exact Spec.map_id _
  map_comp f g := by
    apply MorphismProperty.Over.Hom.ext
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    rfl

variable (T : Type u) [Field T] [Algebra R T]

/-- The original R-scalar map defines the actual geometric point. -/
abbrev basePoint : Spec (.of T) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R T))

/-- Literal R-algebra maps define actual scheme morphisms over Spec R. -/
def algHomToOverHom (B : CommAlgCat.FiniteEtale.{u} R) (f : B →ₐ[R] T) :
    Over.mk (basePoint R T) ⟶ (specObject R B).toComma :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext r
    exact f.commutes r)

/-- The inverse uses the ACTUAL Spec fully faithful preimage; its algebra
commutation is forced by the over-Spec-R square, not chosen independently. -/
def overHomToAlgHom (B : CommAlgCat.FiniteEtale.{u} R)
    (f : Over.mk (basePoint R T) ⟶ (specObject R B).toComma) : B →ₐ[R] T where
  toRingHom := (Spec.preimage f.left).hom
  commutes' r := by
    have h : CommRingCat.ofHom (algebraMap R B) ≫ Spec.preimage f.left =
        CommRingCat.ofHom (algebraMap R T) := by
      apply Spec.map_injective
      have hf := Over.w f
      change f.left ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
        Spec.map (CommRingCat.ofHom (algebraMap R T)) at hf
      simpa only [Spec.map_comp, Spec.map_preimage] using hf
    exact congrArg (fun q : CommRingCat.of R ⟶ CommRingCat.of T => q.hom r) h

/-- Algebra fibers and actual affine-over-scheme morphisms are exactly equivalent. -/
def algHomEquivOverHom (B : CommAlgCat.FiniteEtale.{u} R) :
    (B →ₐ[R] T) ≃ (Over.mk (basePoint R T) ⟶ (specObject R B).toComma) where
  toFun := algHomToOverHom R T B
  invFun := overHomToAlgHom R T B
  left_inv f := by
    apply AlgHom.ext
    intro b
    change (Spec.preimage (Spec.map (CommRingCat.ofHom f.toRingHom))).hom b = f b
    rw [Spec.preimage_map]
    rfl
  right_inv f := by
    ext1
    exact Spec.map_preimage f.left

/-- The actual affine Spec map intertwines composition of the original algebra maps. -/
theorem algHomToOverHom_naturality
    {B C : (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ} (f : B ⟶ C) (b : B.unop →ₐ[R] T) :
    algHomToOverHom R T C.unop (b.comp f.unop.hom.hom) =
      algHomToOverHom R T B.unop b ≫ ((affineSpec R).map f).hom := by
  ext1
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  rfl

variable [IsSepClosed T]

/-- The literal algebra fiber functor is naturally isomorphic to the real
scheme fiber functor restricted along the SAME forward affine Spec functor. -/
def algebraFiberIsoSchemeFiber :
    CommAlgCat.FiniteEtale.fiber.{u} R T ≅
      affineSpec R ⋙ AlgebraicGeometry.FiniteEtale.fiber (basePoint R T) :=
  NatIso.ofComponents
    (fun B => FintypeCat.equivEquivIso
      ((algHomEquivOverHom R T B.unop).trans
        (AlgebraicGeometry.FiniteEtale.fiberObjEquivHom
          (basePoint R T) (specObject R B.unop)).symm))
    (fun {B C} f => by
      ext b
      change (AlgebraicGeometry.FiniteEtale.fiberObjEquivHom (basePoint R T)
          (specObject R C.unop)).symm
            (algHomToOverHom R T C.unop (b.comp f.unop.hom.hom)) =
        (AlgebraicGeometry.FiniteEtale.fiber (basePoint R T)).map
          ((affineSpec R).map f)
            ((AlgebraicGeometry.FiniteEtale.fiberObjEquivHom (basePoint R T)
              (specObject R B.unop)).symm (algHomToOverHom R T B.unop b))
      rw [algHomToOverHom_naturality]
      exact (AlgebraicGeometry.FiniteEtale.fiberObjEquivHom_symm_naturality
        (basePoint R T) ((affineSpec R).map f) _).symm)

variable (U : Type u) [Field U] [Algebra R U] [IsSepClosed U]

/-- A path is CONSTRUCTED on the actual connected scheme Spec R and restricted
to actual finite-etale algebra fibers. No path or relative marking is assumed. -/
theorem nonempty_algebraFiberIso [ConnectedSpace (Spec (.of R))] :
    Nonempty (CommAlgCat.FiniteEtale.fiber.{u} R T ≅
      CommAlgCat.FiniteEtale.fiber.{u} R U) := by
  obtain ⟨e⟩ := ActualOriginalThetaFiberFunctorPath.nonempty_iso
    (AlgebraicGeometry.FiniteEtale.fiber (basePoint R T))
    (AlgebraicGeometry.FiniteEtale.fiber (basePoint R U))
  exact ⟨algebraFiberIsoSchemeFiber R T ≪≫
    Functor.isoWhiskerLeft (affineSpec R) e ≪≫
      (algebraFiberIsoSchemeFiber R U).symm⟩

/-- Type-valued form for the literal original geometric fiber application. -/
theorem nonempty_typeFiberIso [ConnectedSpace (Spec (.of R))] :
    Nonempty (CommAlgCat.FiniteEtale.fiber.{u} R T ⋙ FintypeCat.incl ≅
      CommAlgCat.FiniteEtale.fiber.{u} R U ⋙ FintypeCat.incl) := by
  obtain ⟨e⟩ := nonempty_algebraFiberIso R T U
  exact ⟨Functor.isoWhiskerRight e FintypeCat.incl⟩

end Iut.SourceFaithful.ActualOriginalThetaAffineSchemePath

-- Fresh exhaustive audit is pending the coordinated compiler slot.
set_option linter.style.longLine false
#print axioms Iut.SourceFaithful.ActualOriginalThetaAffineSchemePath.specObject
#print axioms Iut.SourceFaithful.ActualOriginalThetaAffineSchemePath.affineSpec
#print axioms Iut.SourceFaithful.ActualOriginalThetaAffineSchemePath.basePoint
#print axioms Iut.SourceFaithful.ActualOriginalThetaAffineSchemePath.algHomToOverHom
#print axioms Iut.SourceFaithful.ActualOriginalThetaAffineSchemePath.overHomToAlgHom
#print axioms Iut.SourceFaithful.ActualOriginalThetaAffineSchemePath.algHomEquivOverHom
#print axioms Iut.SourceFaithful.ActualOriginalThetaAffineSchemePath.algHomToOverHom_naturality
#print axioms Iut.SourceFaithful.ActualOriginalThetaAffineSchemePath.algebraFiberIsoSchemeFiber
#print axioms Iut.SourceFaithful.ActualOriginalThetaAffineSchemePath.nonempty_algebraFiberIso
#print axioms Iut.SourceFaithful.ActualOriginalThetaAffineSchemePath.nonempty_typeFiberIso
