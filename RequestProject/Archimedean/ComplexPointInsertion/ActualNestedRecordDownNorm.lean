import RequestProject.Archimedean.ComplexPointInsertion.ActualNormalizedRecordDownNorm
import RequestProject.Archimedean.ComplexPointInsertion.RawPointImageNormCompatibility
import RequestProject.Archimedean.ComplexPointInsertion.ActualOriginalNormSuccessive
import RequestProject.Archimedean.ComplexPointInsertion.ActualOffSupportTensorMetric
import RequestProject.Archimedean.ComplexPointInsertion.ActualCrossExteriorFibreCompatibility
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion.ActualNestedRecordDownNorm

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)


open PointPair RawPointImageNormCompatibility
open ActualOriginalDiagram

def first_double_downNorm
    (hN : LocallyRankOne N) (hMq : LocallyRankOne (middle C σ q N))
    [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]
    (ν : pointLambda C σ N → ℝ)
    (κq : GeometricComplexPointFibre N q.val → ℝ)
    (κpq : GeometricComplexPointFibre (middle C σ q N) p.val → ℝ)
    (hν : ∀ (c : ℂ) w, ν (c • w) = ‖c‖ * ν w)
    (hκpq : ∀ (c : ℂ) w, κpq (c • w) = ‖c‖ * κpq w)
    (hpq : ∀ w, w ≠ 0 → 0 < κpq w)
    (z : pointLambda C σ (source C σ p q N))
    (u : TopExterior (pointH C σ (Q1 C σ p q N) 0)) :=
  letI := middle_H0_finite C σ q N hN
  letI := middle_H1_finite C σ q N hN
  ActualNormalizedRecordDownNorm.first_downNorm C σ p q N hN hMq
    (pointDownNorm C σ q N hN ν κq) κpq
    (pointDownNorm_smul C σ q N hN ν κq hν) hκpq hpq z u

end ArithCoh.Archimedean.ComplexPointInsertion.ActualNestedRecordDownNorm
