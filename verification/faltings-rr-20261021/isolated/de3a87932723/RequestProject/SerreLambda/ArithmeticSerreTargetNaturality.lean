/- Private accepted-source import compatibility cut; declaration bodies unchanged. Source-only pending a source-bound receipt. -/
module

public import RequestProject.SerreLambda.LineInverseCoherence

/-! The independent geometric Serre target is contravariantly functorial in
the original line sheaf. These maps are tensor products of the actual omega
identity and the evaluation-normalized inverse-line maps. No trace map is
used to construct them. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  {L L' L'' : C.X.Modules}
  (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (hL'' : LocallyRankOne L'')

/-- The actual independently defined geometric target map. -/
def arithmeticSerreTargetMap (f : L ⟶ L') :
    arithmeticSerreTarget C L' hL' ⟶ arithmeticSerreTarget C L hL :=
  sheafTensorMap (𝟙 (omegaAdj C)) (lineInverseMap hL hL' f)

theorem arithmeticSerreTargetMap_id :
    arithmeticSerreTargetMap C hL hL (𝟙 L) = 𝟙 (arithmeticSerreTarget C L hL) := by
  simp only [arithmeticSerreTargetMap, lineInverseMap_id, sheafTensorMap_id]
  rfl

theorem arithmeticSerreTargetMap_comp (f : L ⟶ L') (g : L' ⟶ L'') :
    arithmeticSerreTargetMap C hL hL'' (f ≫ g) =
      arithmeticSerreTargetMap C hL' hL'' g ≫ arithmeticSerreTargetMap C hL hL' f := by
  unfold arithmeticSerreTargetMap
  rw [lineInverseMap_comp, ← sheafTensorMap_comp, Category.id_comp]

/-- Contravariant geometric target isomorphism, before forming any Ext,
Čech, finite-projective, or determinant comparison. -/
def arithmeticSerreTargetIso (e : L ≅ L') :
    arithmeticSerreTarget C L' hL' ≅ arithmeticSerreTarget C L hL :=
  sheafTensorIso (Iso.refl (omegaAdj C)) (lineInverseIso hL hL' e)

@[simp] theorem arithmeticSerreTargetIso_hom (e : L ≅ L') :
    (arithmeticSerreTargetIso C hL hL' e).hom = arithmeticSerreTargetMap C hL hL' e.hom := rfl

@[simp] theorem arithmeticSerreTargetIso_inv (e : L ≅ L') :
    (arithmeticSerreTargetIso C hL hL' e).inv = arithmeticSerreTargetMap C hL' hL e.inv := rfl

end ArithCoh.SerreLambda
