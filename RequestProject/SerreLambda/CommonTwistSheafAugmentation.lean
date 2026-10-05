module

public import RequestProject.SerreLambda.CommonTwistTotalEvaluation
public import RequestProject.SerreLambda.S3BSerreCechSingle

/-! The genuine common sheaf resolution augments to the original source
sheaf. Its actual affine evaluation is the constructed projective-resolution
augmentation, hence its finite-cover sheaf Čech total is a quasi-isomorphism. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.PNCoh
namespace ArithCoh.SerreLambda
variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G)

/-- The integer augmentation has its actual source term in degree zero,
using the original extension/single-object coordinates. -/
def commonTwistTotalSheafAugmentation :
    commonTwistTotalSheafComplex R N F G f ⟶ serreCechSingleSheaf R N F 0 :=
  HomologicalComplex.extendMap (commonTwistTotalSheafAugmentationNat R N F G f)
    ComplexShape.embeddingDownNat ≫
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat F 0 0 (by simp)).hom

section Evaluation
variable (V : (space R N).Opens)
local instance commonTwistSheafAugmentation_evaluationAdditiveExplicit : Functor.Additive (C := (space R N).Modules)
    (SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op V)) where
  map_add := rfl
local instance commonTwistSheafAugmentation_evaluationAdditive :
    (SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op V)).Additive where
  map_add := rfl

/-- The evaluated natural-degree augmentation is the actual section
augmentation, with its original component in degree zero. -/
theorem commonTwistTotalSectionIso_augmentation :
    (((SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op V)).mapHomologicalComplex
      (ComplexShape.down ℕ)).map (commonTwistTotalSheafAugmentationNat R N F G f)) ≫
        ((HomologicalComplex.singleMapHomologicalComplex
          (SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op V))
          (ComplexShape.down ℕ) 0).app F).hom =
      (commonTwistTotalSectionIso R N F G f V).hom ≫
        commonTwistSectionAugmentation R N F G f V := by
  apply HomologicalComplex.to_single_hom_ext
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    commonTwistTotalSectionIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    Iso.refl_hom, Category.id_comp, Category.comp_id]
  rfl

/-- Exact affine evaluation, including all negative extension degrees. -/
theorem commonTwistTotalSheafAugmentation_evaluation_quasiIso
    (hV : IsAffineOpen V) :
    QuasiIso (((SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op V)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (commonTwistTotalSheafAugmentation R N F G f)) := by
  let E := SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op V)
  let ψ := (E.mapHomologicalComplex (ComplexShape.down ℕ)).map
    (commonTwistTotalSheafAugmentationNat R N F G f)
  let e := (HomologicalComplex.singleMapHomologicalComplex E (ComplexShape.down ℕ) 0).app F
  haveI : QuasiIso (commonTwistSectionAugmentation R N F G f V) :=
    commonTwistSectionAugmentation_quasiIso R N F G f V hV
  haveI : QuasiIso (ψ ≫ e.hom) := by
    change QuasiIso (((E.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (commonTwistTotalSheafAugmentationNat R N F G f)) ≫ _)
    rw [commonTwistTotalSectionIso_augmentation]
    infer_instance
  have hψ : QuasiIso ψ := quasiIso_of_comp_right ψ e.hom
  haveI := commonTwistTotalMapExtended_quasiIso E
    (commonTwistTotalSheafAugmentationNat R N F G f) hψ
  unfold commonTwistTotalSheafAugmentation
  rw [Functor.map_comp]
  infer_instance

end Evaluation

/-- The standard-intersection specialization retains the actual affine
augmentation; no evaluation-preserves-homology premise is supplied. -/
theorem commonTwistTotalSheafAugmentation_stdInter_quasiIso
    (I : Finset (Fin (N + 1))) (hI : I.Nonempty) :
    QuasiIso (((SheafOfModules.evaluation.{0} (space R N).ringCatSheaf
      (op (stdInter R N I))).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (commonTwistTotalSheafAugmentation R N F G f)) :=
  commonTwistTotalSheafAugmentation_evaluation_quasiIso R N F G f
    (stdInter R N I) (isAffineOpen_stdInter (R := R) hI)

/-- The original finite-cover sheaf total augmentation. -/
def commonTwistSheafAugmentationTotal :
    serreCechTotal R N (commonTwistTotalSheafComplex R N F G f) ⟶
      serreCechTotal R N (serreCechSingleSheaf R N F 0) :=
  serreCechTotalMap R N (commonTwistTotalSheafAugmentation R N F G f)

/-- Actual affine exactness proves the total augmentation quasi-isomorphism. -/
theorem commonTwistSheafAugmentationTotal_quasiIso :
    QuasiIso (commonTwistSheafAugmentationTotal R N F G f) :=
  serreCechTotalMap_quasiIso_of_evaluation R N
    (commonTwistTotalSheafAugmentation R N F G f)
    (commonTwistTotalSheafAugmentation_stdInter_quasiIso R N F G f)

end ArithCoh.SerreLambda
