import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTotalSwapInstances
import RequestProject.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionMapEquations
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointSwapTransport

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion.ComplexPointTotalSwapNaturality

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)

open SequenceInsertionNaturality
variable (hN : LocallyRankOne N) (hMq : LocallyRankOne (PointPair.middle C σ q N))
  [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]
  [FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ p q N).X₁ 0)]
  [FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ p q N).X₁ 1)]
  [FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ p q N).X₂ 0)]
  [FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ p q N).X₂ 1)]
  [FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ p q N).X₃ 0)]
  [Subsingleton (HR (PointPair.pairBase C σ) (PointPair.ST C σ p q N).X₃ 1)]

theorem totalInsertion_eq_sequence :
    PointPair.totalInsertion C σ p q N hN hMq =
      sequenceImageInsertion (PointPair.pairBase C σ) (PointPair.ST C σ p q N)
        (PointPair.total_shortExact C σ p q N) := by
  trace "BRIDGE_PROOF_STARTED"
  letI : FiniteDimensional ℂ (pointH C σ (PointPair.source C σ p q N) 0) :=
    PointPair.source_H0_finite C σ p q N hN hMq
  letI : FiniteDimensional ℂ (pointH C σ (PointPair.source C σ p q N) 1) :=
    PointPair.source_H1_finite C σ p q N hN hMq
  letI : FiniteDimensional ℂ (pointH C σ (PointPair.QT C σ p q N) 0) :=
    PointPair.QT_H0_finite C σ p q N hN hMq
  trace "INSTANCES_READY"
  have H := PointPair.totalInsertion_eq_formula C σ p q N hN hMq
  trace "FORMULA_BOUND"
  simpa only [sequenceImageInsertion, ← PointPair.totalInclusion_eq_comp C σ p q N 0,
    ← PointPair.totalInclusion_eq_comp C σ p q N 1] using H


end ArithCoh.Archimedean.ComplexPointInsertion.ComplexPointTotalSwapNaturality
