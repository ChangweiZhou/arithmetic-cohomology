module

public import RequestProject.RelativeCanonical.ArithmeticExtAdjunctionBridge
public import RequestProject.SerreLambda.ArithmeticSerreTargetNaturality
public import RequestProject.SerreLambda.SheafTensorFrameCoordinates

/-!
# Genuine arithmetic Serre coefficient target built from original Yoneda top Ext

The original arithmetic Serre construction has a fixed geometric target
  omegaAdj(C) ⊗ inverse(L),
whose duality/residue trace is independently constructed in S6.
A different genuine geometric presentation of the FIRST factor was
constructed from the actual source regular equations:
  originalTopExtDescent(C) ⊗ pullback(O(-N-1)) ≅ omegaAdj(C).

This module puts the two together on the ORIGINAL arithmetic curve for
EVERY invertible coefficient sheaf L. In particular, the new target is
an actual tensor SHEAF, not a Picard class, a fraction-field line or an
abstract Serre comparison structure with a free scalar.

We construct:
* the exact original sheaf target and its normalized canonical isomorphism;
* the actual contravariant target maps and their identity/composition laws;
* naturality of the target isomorphism for all original sheaf maps;
* the literal pure-section formula, fixing the original top-Ext generator
  and the original inverse-L evaluation with no new normalization unit.

The trace-induced determinant transport is in the next small file.
This is fixed-embedding geometry: it does NOT supply a new canonical
general-genus Mumford section, independent Grothendieck trace, or Quillen
normalization.

SOURCE CANDIDATE ONLY. No Lean compilation or axiom audit was performed.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  {L L' L'' : C.X.Modules}
  (hL : LocallyRankOne L)
  (hL' : LocallyRankOne L')
  (hL'' : LocallyRankOne L'')

/-- The true original Yoneda top-Ext descent, tensored with the actual
original ambient projective-canonical sheaf and the evaluation-normalized
inverse of the original coefficient line L. -/
def arithmeticOriginalTopExtSerreTarget :
    C.X.Modules :=
  sheafTensor (arithmeticOriginalTopExtAdjunction C) (lineInverse L hL)

/-- Actual global SHEAF isomorphism from the old normalized Serre target to
the original top-Ext model. The source's omegaAdj is identified with the
original Ext-based adjunction by a previously built, fixed geometric map. -/
def arithmeticOriginalTopExtSerreTargetIso :
    arithmeticSerreTarget C L hL ≅
      arithmeticOriginalTopExtSerreTarget C hL :=
  sheafTensorIso (arithmeticOriginalTopExtAdjunctionIso C).symm
    (Iso.refl (lineInverse L hL))

/-- This new target is an actual invertible line sheaf, deriving rank one
from the original Ext/normal/ambient adjunction and inverse evaluation. -/
theorem arithmeticOriginalTopExtSerreTarget_locallyRankOne :
    LocallyRankOne (arithmeticOriginalTopExtSerreTarget C hL) :=
  sheafTensor_locallyRankOne _ _
    (arithmeticOriginalTopExtAdjunction_locallyRankOne C)
    (lineInverse_locallyRankOne L hL)

/-- Actual contravariant map induced by the ORIGINAL source morphism on L,
with identity on the same original Ext-based adjunction factor. -/
def arithmeticOriginalTopExtSerreTargetMap (f : L ⟶ L') :
    arithmeticOriginalTopExtSerreTarget C hL' ⟶
      arithmeticOriginalTopExtSerreTarget C hL :=
  sheafTensorMap (𝟙 (arithmeticOriginalTopExtAdjunction C))
    (lineInverseMap hL hL' f)

/-- Functorial identity on the actual original top-Ext coefficient sheaf. -/
theorem arithmeticOriginalTopExtSerreTargetMap_id :
    arithmeticOriginalTopExtSerreTargetMap C hL hL (𝟙 L) =
      𝟙 (arithmeticOriginalTopExtSerreTarget C hL) := by
  simp only [arithmeticOriginalTopExtSerreTargetMap, lineInverseMap_id,
    sheafTensorMap_id]
  rfl

/-- Contravariant composition of the actual source sheaf maps,
not merely of their determinant classes. -/
theorem arithmeticOriginalTopExtSerreTargetMap_comp
    (f : L ⟶ L') (g : L' ⟶ L'') :
    arithmeticOriginalTopExtSerreTargetMap C hL hL'' (f ≫ g) =
      arithmeticOriginalTopExtSerreTargetMap C hL' hL'' g ≫
        arithmeticOriginalTopExtSerreTargetMap C hL hL' f := by
  unfold arithmeticOriginalTopExtSerreTargetMap
  rw [lineInverseMap_comp, ← sheafTensorMap_comp, Category.id_comp]

/-- The ORIGINAL omega-based and Yoneda-Ext-based coefficient targets
are naturally isomorphic on EVERY actual source morphism L → L'.
Both sides are the same sheaf tensor morphism
  (omegaAdj → originalTopExtAdjunction) ⊗ inverseMap(f).
No new scalar map or presumed square is passed to the proof. -/
theorem arithmeticOriginalTopExtSerreTargetIso_naturality (f : L ⟶ L') :
    (arithmeticOriginalTopExtSerreTargetIso C hL').hom ≫
      arithmeticOriginalTopExtSerreTargetMap C hL hL' f =
    arithmeticSerreTargetMap C hL hL' f ≫
      (arithmeticOriginalTopExtSerreTargetIso C hL).hom := by
  dsimp only [arithmeticOriginalTopExtSerreTargetIso,
    arithmeticOriginalTopExtSerreTargetMap,
    arithmeticSerreTargetMap, sheafTensorIso, Iso.symm_hom]
  rw [← sheafTensorMap_comp, ← sheafTensorMap_comp]
  simp only [Category.id_comp, Category.comp_id, Iso.refl_hom]

/-- The actual original source maps transport the first-factor
Ext isomorphism on all pure sections. Thus even before determinant
transport the comparison has the fixed Yoneda geometric normalization:
NO `u : O_X^×` can be inserted. -/
theorem arithmeticOriginalTopExtSerreTargetIso_pureSection
    (W : C.X.Opens)
    (a : Γ(omegaAdj C, W))
    (b : Γ(lineInverse L hL, W)) :
    (arithmeticOriginalTopExtSerreTargetIso C hL).hom.app W
      (sheafTensorSection (omegaAdj C) (lineInverse L hL) W
        (a ⊗ₜ[Γ(C.X, W)] b)) =
    sheafTensorSection (arithmeticOriginalTopExtAdjunction C)
        (lineInverse L hL) W
        (((arithmeticOriginalTopExtAdjunctionIso C).inv.app W a)
          ⊗ₜ[Γ(C.X, W)] b) := by
  change (sheafTensorMap (arithmeticOriginalTopExtAdjunctionIso C).inv
    (𝟙 (lineInverse L hL))).app W
      (sheafTensorSection (omegaAdj C) (lineInverse L hL) W
        (a ⊗ₜ[Γ(C.X, W)] b)) = _
  rw [sheafTensorSection_map]
  rfl


/-- The ORIGINAL three-factor geometric section, using the actually
glued Yoneda top-Ext line, original projective canonical bundle, and
inverse of the original coefficient line L. The parentheses are
exactly those of the Ext-based Serre target; no new tensor model
or set of basis vectors is introduced. -/
def arithmeticOriginalTopExtSerreTripleSection
    (W : C.X.Opens)
    (x : Γ(arithmeticOriginalTopExtDescent C, W))
    (y : Γ(arithmeticAmbientCanonical C, W))
    (z : Γ(lineInverse L hL, W)) :
    Γ(arithmeticOriginalTopExtSerreTarget C hL, W) :=
  sheafTensorSection (arithmeticOriginalTopExtAdjunction C)
    (lineInverse L hL) W
    ((sheafTensorSection (arithmeticOriginalTopExtDescent C)
      (arithmeticAmbientCanonical C) W
        (x ⊗ₜ[Γ(C.X, W)] y)) ⊗ₜ[Γ(C.X, W)] z)

/-- The normalized comparison sends the ACTUAL original Yoneda Ext
generator (as identified with the original normal determinant) and
its projective/line coefficient factors to the very same element of
the newly constructed target. The two genuine sheaf-tensor
functoriality formulas and the original Ext-normal inverse law
determine the answer, leaving NO independent unit or sign. -/
theorem arithmeticOriginalTopExtSerreTripleSection_normalization
    (W : C.X.Opens)
    (x : Γ(arithmeticOriginalTopExtDescent C, W))
    (y : Γ(arithmeticAmbientCanonical C, W))
    (z : Γ(lineInverse L hL, W)) :
    (arithmeticOriginalTopExtSerreTargetIso C hL).hom.app W
      (sheafTensorSection (omegaAdj C) (lineInverse L hL) W
        ((sheafTensorSection (arithmeticNormalDeterminant C)
          (arithmeticAmbientCanonical C) W
            (((arithmeticOriginalTopExtNormalIso C).hom.app W x)
              ⊗ₜ[Γ(C.X, W)] y)) ⊗ₜ[Γ(C.X, W)] z)) =
      arithmeticOriginalTopExtSerreTripleSection C hL W x y z := by
  rw [arithmeticOriginalTopExtSerreTargetIso_pureSection]
  change sheafTensorSection (arithmeticOriginalTopExtAdjunction C)
    (lineInverse L hL) W
    (((sheafTensorMap (arithmeticOriginalTopExtNormalIso C).inv
      (𝟙 (arithmeticAmbientCanonical C))).app W
      (sheafTensorSection (arithmeticNormalDeterminant C)
        (arithmeticAmbientCanonical C) W
          (((arithmeticOriginalTopExtNormalIso C).hom.app W x)
            ⊗ₜ[Γ(C.X, W)] y))) ⊗ₜ[Γ(C.X, W)] z) = _
  rw [sheafTensorSection_map]
  have hx : (arithmeticOriginalTopExtNormalIso C).inv.app W
      ((arithmeticOriginalTopExtNormalIso C).hom.app W x) = x := by
    have h := (arithmeticOriginalTopExtNormalIso C).hom_inv_id
    have hc := congrArg (fun f : arithmeticOriginalTopExtDescent C ⟶
      arithmeticOriginalTopExtDescent C => f.app W x) h
    simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
      ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using hc
  rw [hx]
  rfl


end ArithCoh.SerreLambda
