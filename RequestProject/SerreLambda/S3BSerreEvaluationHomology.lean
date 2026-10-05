module

public import RequestProject.SerreLambda.S3BSerreGlobalHomologyProjection
public import RequestProject.SerreLambda.S3BSerreAffineExtNormalization

/-! The one-way evaluation/homology comparison of the original S3B dual
complex agrees with the actual affine Serre homology isomorphism. This uses
the prescribed cycle projection, so no unspecified normalization is added. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite NumberField
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
section Presented
variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]
include hL
variable (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V)
local instance s3bSerreEvaluationHomology_evaluationAdditiveExplicit : Functor.Additive (C := (space (𝓞 K) C.dimension).Modules)
    (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)) where
  map_add := rfl
local instance s3bSerreEvaluationHomology_evaluationAdditive :
    (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)).Additive where
  map_add := rfl

/-- Normalization against the original cycle map identifies the canonical
evaluation comparison with the already constructed affine Serre map. -/
theorem s3bSerreEvaluationHomologyComparison_normalization :
    serreEvaluationHomologyComparison
      (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V))
      ((s3bDualSheafComplex (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L)).sc C.codimension) ≫
      (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)).map
        (s3bSerreHomologyIso C L hL).hom =
      (s3bSerreAffineHomologyIso C L hL V hV).hom := by
  let E := SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)
  let J := s3bDualSheafComplex (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L)
  let d := s3bDualSheafDifferential (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension
  have hd : kernel.ι d ≫ J.d C.codimension (C.codimension + 1) = 0 := by
    rw [s3bDualSheafComplex_d]
    exact kernel.condition d
  let π := s3bDualCycleSectionHomologyMap (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L) V C.codimension
  haveI : Epi π := (ModuleCat.epi_iff_surjective _).mpr
    (s3bSerreAffineHomology_cycle_surjective C L hL V hV)
  apply (cancel_epi π).1
  change π ≫ serreEvaluationHomologyComparison E (J.sc C.codimension) ≫
    E.map (s3bSerreHomologyIso C L hL).hom = π ≫ (s3bSerreAffineHomologyIso C L hL V hV).hom
  rw [← Category.assoc]
  have H := serreEvaluationHomologyComparison_cycle E J C.codimension (kernel.ι d) hd
  change π ≫ serreEvaluationHomologyComparison E (J.sc C.codimension) =
    E.map (serreCochainCycleProjection J C.codimension (kernel.ι d) hd) at H
  rw [H, ← E.map_comp, s3bSerreHomologyIso_cycle_projection,
    s3bSerreAffineHomologyIso_projection]

include hV in
/-- This particular affine evaluation comparison is epi, proved from the
original affine Serre isomorphism, without a general exactness assertion. -/
theorem s3bSerreEvaluationHomologyComparison_epi :
    Epi (serreEvaluationHomologyComparison
      (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V))
      ((s3bDualSheafComplex (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L)).sc C.codimension)) := by
  let E := SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)
  let ψ := serreEvaluationHomologyComparison E
    ((s3bDualSheafComplex (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L)).sc C.codimension)
  haveI : Epi (ψ ≫ E.map (s3bSerreHomologyIso C L hL).hom) := by
    change Epi (serreEvaluationHomologyComparison E _ ≫ _)
    rw [s3bSerreEvaluationHomologyComparison_normalization C L hL V hV]
    infer_instance
  exact (epi_comp_iff_of_isIso ψ (E.map (s3bSerreHomologyIso C L hL).hom)).mp inferInstance

end Presented
end ArithCoh.SerreLambda
