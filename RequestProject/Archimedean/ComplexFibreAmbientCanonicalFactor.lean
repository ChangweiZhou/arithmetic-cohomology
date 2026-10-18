import RequestProject.Archimedean.RefinedOriginalAmbientFrame
import RequestProject.Archimedean.ComplexFibreAmbientDifferentialFrame
import RequestProject.Archimedean.ProjectiveCanonicalSheafNormalization

/-!
# The normalized ambient canonical factor on an actual refined complex chart

The source is the original arithmetic ambient canonical pullback. The target
is the ordered top exterior of the actual coordinate-presentation ambient
differentials, extended along the actual affine refinement. The source frame
is the original projective twist frame. The target frame has exactly its
checked projective sign, and its vectors are the literal `dX` generators.
The separate actual differential-transport square is not assumed here.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame

namespace ArithCoh.Archimedean.ComplexFibreAmbientCanonicalFactor

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1)) {T : CommRingCat}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ T)
variable [IsOpenImmersion (Spec.map f)]

/-- The fixed original ambient canonical line, with its actual projective
frame, identified with the signed ordered differential determinant. -/
def ambientFactorIso :
    (complexLine C.toProjectiveFlatRelativeCurve σ
      (arithmeticAmbientCanonical C)).restrict
        (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) ≅
      tilde (ModuleCat.of T
        (⋀[T]^C.dimension (extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i f))) :=
  refinedOriginalAmbientFrame C σ i f ≪≫
    (tildeSelf (R := T)).symm ≪≫
    (tilde.functor T).mapIso
      ((signedAmbientDeterminantFrame C.toProjectiveFlatRelativeCurve σ i f).symm.toModuleIso)

/-- The constructed map preserves the actual projective coordinate and the
signed actual differential coordinate, with the canonical structure unit. -/
theorem ambientFactorIso_coordinate :
    (refinedOriginalAmbientFrame C σ i f).inv ≫
      (ambientFactorIso C σ i f).hom ≫
        (tilde.functor T).map
          (signedAmbientDeterminantFrame C.toProjectiveFlatRelativeCurve σ i f).toModuleIso.hom =
      (tildeSelf (R := T)).inv := by
  simp only [ambientFactorIso, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp]
  have he :
      (signedAmbientDeterminantFrame C.toProjectiveFlatRelativeCurve σ i f).symm.toModuleIso.hom ≫
        (signedAmbientDeterminantFrame C.toProjectiveFlatRelativeCurve σ i f).toModuleIso.hom =
      𝟙 _ :=
    (signedAmbientDeterminantFrame C.toProjectiveFlatRelativeCurve σ i f).toModuleIso.inv_hom_id
  rw [he]
  rw [(tilde.functor T).map_id]
  exact Category.comp_id (tildeSelf (R := T)).inv

/-- The actual source chart generator has the signed ordered differential
wedge as its literal target module coordinate. -/
theorem ambientFactor_generator_coordinate :
    (signedAmbientDeterminantFrame C.toProjectiveFlatRelativeCurve σ i f).symm 1 =
      (-1 : T) ^ i.val • exteriorPower.ιMulti T C.dimension
        (extendedAmbientBasis C.toProjectiveFlatRelativeCurve σ i f) :=
  signedAmbientDeterminantFrame_symm_one C.toProjectiveFlatRelativeCurve σ i f

/-- On actual top sections, the constructed source unit maps to the tilde
section of the same signed ordered differential wedge. -/
theorem ambientFactorIso_generator_top :
    (ambientFactorIso C σ i f).hom.app ⊤
      ((refinedOriginalAmbientFrame C σ i f).inv.app ⊤ (1 : Γ(Spec T, ⊤))) =
      tilde.toOpen
        (ModuleCat.of T
          (⋀[T]^C.dimension (extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i f))) ⊤
        ((-1 : T) ^ i.val • exteriorPower.ιMulti T C.dimension
          (extendedAmbientBasis C.toProjectiveFlatRelativeCurve σ i f)) := by
  let q := (signedAmbientDeterminantFrame C.toProjectiveFlatRelativeCurve σ i f).symm.toModuleIso.hom
  have hq := congrArg (fun z => z (1 : T)) (tilde.toOpen_map_app q ⊤)
  change ((tilde.functor T).map q).app ⊤
      ((Scheme.ΓSpecIso T).inv (1 : T)) =
    tilde.toOpen _ ⊤ (q (1 : T)) at hq
  rw [map_one] at hq
  have he := congrArg (fun z => z.app ⊤ (1 : Γ(Spec T, ⊤)))
    (show (refinedOriginalAmbientFrame C σ i f).inv ≫
      (ambientFactorIso C σ i f).hom =
        (tildeSelf (R := T)).inv ≫ (tilde.functor T).map q by
      simp only [ambientFactorIso, Iso.trans_hom, Functor.mapIso_hom,
        Category.assoc, Iso.inv_hom_id_assoc]
      rfl)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at he
  change (ambientFactorIso C σ i f).hom.app ⊤
      ((refinedOriginalAmbientFrame C σ i f).inv.app ⊤ (1 : Γ(Spec T, ⊤))) =
    ((tilde.functor T).map q).app ⊤ (1 : Γ(Spec T, ⊤)) at he
  rw [he, hq]
  exact congrArg (tilde.toOpen _ ⊤) (ambientFactor_generator_coordinate C σ i f)

end ArithCoh.Archimedean.ComplexFibreAmbientCanonicalFactor
