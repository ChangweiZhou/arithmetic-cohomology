import RequestProject.Archimedean.ComplexPointInsertion.ActualNormalizedRecordDownNorm
import RequestProject.Archimedean.ComplexPointInsertion.ActualNestedRecordDownNorm
import RequestProject.Archimedean.ComplexPointInsertion.RawPointImageNormCompatibility
import RequestProject.Archimedean.ComplexPointInsertion.ActualOriginalNormSuccessive
import RequestProject.Archimedean.ComplexPointInsertion.ActualOffSupportTensorMetric
import RequestProject.Archimedean.ComplexPointInsertion.ActualCrossExteriorFibreCompatibility
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion.ActualRecordDoubleDownNorm

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)


open PointPair RawPointImageNormCompatibility
def successive_downNormStatement
    (hN : LocallyRankOne N) (hMq : LocallyRankOne (middle C σ q N))
    [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]
    (ν : pointLambda C σ N → ℝ)
    (κq : GeometricComplexPointFibre N q.val → ℝ)
    (κp : GeometricComplexPointFibre (middle C σ q N) p.val → ℝ)
    (hν : ∀ (c : ℂ) w, ν (c • w) = ‖c‖ * ν w)
    (hκq : ∀ (c : ℂ) w, κq (c • w) = ‖c‖ * κq w)
    (hκp : ∀ (c : ℂ) w, κp (c • w) = ‖c‖ * κp w)
    (hκqpos : ∀ w, w ≠ 0 → 0 < κq w)
    (hκppos : ∀ w, w ≠ 0 → 0 < κp w)
    (z : pointLambda C σ (source C σ p q N))
    (u : TopExterior (pointH C σ (Q1 C σ p q N) 0))
    (v : TopExterior (pointH C σ (Q2 C σ q N) 0)) : Prop :=
  letI := middle_H0_finite C σ q N hN
  letI := middle_H1_finite C σ q N hN
  letI := source_H0_finite C σ p q N hN hMq
  letI := source_H1_finite C σ p q N hN hMq
  letI := Q1_H0_finite C σ p q N hMq
  letI := Q2_H0_finite C σ q N hN
  let D := ActualOriginalDiagram.actualDiagram C σ p q N hN hMq
  let w := imageFiveTermInsertion
    (A₀ := pointH C σ (source C σ p q N) 0)
    (B₀ := pointH C σ (middle C σ q N) 0)
    (Q := pointH C σ (Q1 C σ p q N) 0)
    (A₁ := pointH C σ (source C σ p q N) 1)
    (B₁ := pointH C σ (middle C σ q N) 1)
    D.f D.q1 D.δ1 D.h D.hf D.hfq1 D.hex1 D.hexH D.hh (z ⊗ₜ[ℂ] u)
  ν (imageFiveTermInsertion
    (A₀ := pointH C σ (middle C σ q N) 0) (B₀ := pointH C σ N 0)
    (Q := pointH C σ (Q2 C σ q N) 0)
    (A₁ := pointH C σ (middle C σ q N) 1) (B₁ := pointH C σ N 1)
    D.i D.q2 D.δ2 D.g D.hi D.hiq2 D.hex2 D.hexG D.hg (w ⊗ₜ[ℂ] v)) =
  (pointDownNorm C σ p (middle C σ q N) hMq (pointDownNorm C σ q N hN ν κq) κp z *
    κp (pointQuotientDetFibreEquiv C σ p (middle C σ q N) hMq u)) *
    κq (pointQuotientDetFibreEquiv C σ q N hN v)

def successive_downNorm
    (hN : LocallyRankOne N) (hMq : LocallyRankOne (middle C σ q N))
    [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]
    (ν : pointLambda C σ N → ℝ)
    (κq : GeometricComplexPointFibre N q.val → ℝ)
    (κp : GeometricComplexPointFibre (middle C σ q N) p.val → ℝ)
    (hν : ∀ (c : ℂ) w, ν (c • w) = ‖c‖ * ν w)
    (hκq : ∀ (c : ℂ) w, κq (c • w) = ‖c‖ * κq w)
    (hκp : ∀ (c : ℂ) w, κp (c • w) = ‖c‖ * κp w)
    (hκqpos : ∀ w, w ≠ 0 → 0 < κq w)
    (hκppos : ∀ w, w ≠ 0 → 0 < κp w)
    (z : pointLambda C σ (source C σ p q N))
    (u : TopExterior (pointH C σ (Q1 C σ p q N) 0))
    (v : TopExterior (pointH C σ (Q2 C σ q N) 0)) := by
  letI := middle_H0_finite C σ q N hN
  letI := middle_H1_finite C σ q N hN
  letI := source_H0_finite C σ p q N hN hMq
  letI := source_H1_finite C σ p q N hN hMq
  letI := Q1_H0_finite C σ p q N hMq
  letI := Q2_H0_finite C σ q N hN
  let D := ActualOriginalDiagram.actualDiagram C σ p q N hN hMq
  let w := imageFiveTermInsertion
    (A₀ := pointH C σ (source C σ p q N) 0)
    (B₀ := pointH C σ (middle C σ q N) 0)
    (Q := pointH C σ (Q1 C σ p q N) 0)
    (A₁ := pointH C σ (source C σ p q N) 1)
    (B₁ := pointH C σ (middle C σ q N) 1)
    D.f D.q1 D.δ1 D.h D.hf D.hfq1 D.hex1 D.hexH D.hh (z ⊗ₜ[ℂ] u)
  have H1 := ActualNormalizedRecordDownNorm.second_downNorm C σ p q N hN hMq
    ν κq hν hκq hκqpos w v
  have H2 := congrArg (fun t : ℝ => t * κq (pointQuotientDetFibreEquiv C σ q N hN v))
    (ActualNestedRecordDownNorm.first_double_downNorm C σ p q N hN hMq
      ν κq κp hν hκp hκppos z u)
  set_option backward.dsimp.proofs true in
    dsimp only [w, D, ActualOriginalDiagram.actualDiagram,
      OriginalInsertionDiagram.hf, OriginalInsertionDiagram.hfq1,
      OriginalInsertionDiagram.hex1, OriginalInsertionDiagram.hexH, OriginalInsertionDiagram.hh,
      OriginalInsertionDiagram.hi, OriginalInsertionDiagram.hiq2, OriginalInsertionDiagram.hex2,
      OriginalInsertionDiagram.hexG, OriginalInsertionDiagram.hg] at H1 H2
  dsimp (config := { proj := false }) only [source, Q1, Q2, middle] at H1 H2
  have H := H1.trans H2
  exact H

end ArithCoh.Archimedean.ComplexPointInsertion.ActualRecordDoubleDownNorm
