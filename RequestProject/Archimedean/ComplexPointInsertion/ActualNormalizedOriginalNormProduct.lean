import RequestProject.Archimedean.ComplexPointInsertion.ActualRecordDoubleDownNorm
import RequestProject.Archimedean.ComplexPointInsertion.ActualNestedRecordDownNorm
import RequestProject.Archimedean.ComplexPointInsertion.OriginalDiagramNormProduct
import RequestProject.Archimedean.ComplexPointInsertion.ActualDoubleDownNorm
import RequestProject.Archimedean.ComplexPointInsertion.ActualNormalizedRecordDownNorm
import RequestProject.Archimedean.ComplexPointInsertion.ActualAmbientIdentity
import RequestProject.Archimedean.ComplexPointInsertion.ActualTotalArrowSquares
import RequestProject.Archimedean.ComplexPointInsertion.ActualOriginalInsertionDiagram
import RequestProject.Archimedean.ComplexPointInsertion.SignedInsertionComposition
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointCanonicalNaturality
import RequestProject.Archimedean.ComplexPointInsertion.CanonicalPointTransitivityRaw
import RequestProject.Archimedean.ComplexPointInsertion.ActualQuotientExteriorSwap

/-! Actual two-order signed insertion comparison, expressed entirely in the
original imageFiveTermInsertion and rowExterior maps. No alias conversion. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion
namespace ActualOriginalDiagram
open PointPair ActualSwapCohomology ActualQuotientExteriorSwap
open ArithCoh.TwistGeneration
open ComplexPointTotalSwapNaturality
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (hne : p ≠ q) (N : (complexFibre C σ).Modules)

def actualNormalizedDoubleNormProductStatement
    (hN : LocallyRankOne N) (hMq : LocallyRankOne (middle C σ q N))
    (hMp : LocallyRankOne (middle C σ p N))
    [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]
    (ν : pointLambda C σ N → ℝ)
    (hν : ∀ (c : ℂ) w, ν (c • w) = ‖c‖ * ν w)
    (κp : GeometricComplexPointFibre N p.val → ℝ)
    (κq : GeometricComplexPointFibre N q.val → ℝ)
    (κpq : GeometricComplexPointFibre (middle C σ q N) p.val → ℝ)
    (κqp : GeometricComplexPointFibre (middle C σ p N) q.val → ℝ)
    (hκp : ∀ (c : ℂ) w, κp (c • w) = ‖c‖ * κp w)
    (hκq : ∀ (c : ℂ) w, κq (c • w) = ‖c‖ * κq w)
    (hκpq : ∀ (c : ℂ) w, κpq (c • w) = ‖c‖ * κpq w)
    (hκqp : ∀ (c : ℂ) w, κqp (c • w) = ‖c‖ * κqp w)
    (hp : ∀ w, w ≠ 0 → 0 < κp w)
    (hq : ∀ w, w ≠ 0 → 0 < κq w)
    (hpq : ∀ w, w ≠ 0 → 0 < κpq w)
    (hqp : ∀ w, w ≠ 0 → 0 < κqp w)
    (z : pointLambda C σ (source C σ p q N))
    (u : TopExterior (pointH C σ (Q1 C σ p q N) 0))
    (v : TopExterior (pointH C σ (Q2 C σ q N) 0)) : Prop :=
  letI := middle_H0_finite C σ q N hN
  letI := middle_H1_finite C σ q N hN
  letI := middle_H0_finite C σ p N hN
  letI := middle_H1_finite C σ p N hN
  let s := originalSequenceSwap C σ p q N hne
  (pointDownNorm C σ p (middle C σ q N) hMq (pointDownNorm C σ q N hN ν κq) κpq z *
    κpq (pointQuotientDetFibreEquiv C σ p (middle C σ q N) hMq u)) *
    κq (pointQuotientDetFibreEquiv C σ q N hN v) =
  (pointDownNorm C σ q (middle C σ p N) hMp (pointDownNorm C σ p N hN ν κp) κqp
    (cohomologyExteriorTransport
        (A0 := pointH C σ (source C σ p q N) 0)
        (A1 := pointH C σ (source C σ p q N) 1)
        (A0' := pointH C σ (source C σ q p N) 0)
        (A1' := pointH C σ (source C σ q p N) 1)
        (cohomologyEquiv (pairBase C σ) (A := source C σ p q N)
          (B := source C σ q p N) (ShortComplex.π₁.mapIso s) 0)
        (cohomologyEquiv (pairBase C σ) (A := source C σ p q N)
          (B := source C σ q p N) (ShortComplex.π₁.mapIso s) 1) z) *
    κqp (pointQuotientDetFibreEquiv C σ q (middle C σ p N) hMp
      (topExteriorTransport
        (V := pointH C σ (Q2 C σ q N) 0)
        (W := pointH C σ (Q1 C σ q p N) 0)
        (crossH0 C σ q p hne.symm N).symm v))) *
    κp (pointQuotientDetFibreEquiv C σ p N hN
      (topExteriorTransport
        (V := pointH C σ (Q1 C σ p q N) 0)
        (W := pointH C σ (Q2 C σ p N) 0)
        (crossH0 C σ p q hne N) u))

def actualNormalizedDoubleNormProduct
    (hN : LocallyRankOne N) (hMq : LocallyRankOne (middle C σ q N))
    (hMp : LocallyRankOne (middle C σ p N))
    [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]
    (ν : pointLambda C σ N → ℝ)
    (hν : ∀ (c : ℂ) w, ν (c • w) = ‖c‖ * ν w)
    (κp : GeometricComplexPointFibre N p.val → ℝ)
    (κq : GeometricComplexPointFibre N q.val → ℝ)
    (κpq : GeometricComplexPointFibre (middle C σ q N) p.val → ℝ)
    (κqp : GeometricComplexPointFibre (middle C σ p N) q.val → ℝ)
    (hκp : ∀ (c : ℂ) w, κp (c • w) = ‖c‖ * κp w)
    (hκq : ∀ (c : ℂ) w, κq (c • w) = ‖c‖ * κq w)
    (hκpq : ∀ (c : ℂ) w, κpq (c • w) = ‖c‖ * κpq w)
    (hκqp : ∀ (c : ℂ) w, κqp (c • w) = ‖c‖ * κqp w)
    (hp : ∀ w, w ≠ 0 → 0 < κp w)
    (hq : ∀ w, w ≠ 0 → 0 < κq w)
    (hpq : ∀ w, w ≠ 0 → 0 < κpq w)
    (hqp : ∀ w, w ≠ 0 → 0 < κqp w)
    (z : pointLambda C σ (source C σ p q N))
    (u : TopExterior (pointH C σ (Q1 C σ p q N) 0))
    (v : TopExterior (pointH C σ (Q2 C σ q N) 0)) := by
  trace "START_FACTS"
  letI := middle_H0_finite C σ q N hN
  letI := middle_H1_finite C σ q N hN
  letI := middle_H0_finite C σ p N hN
  letI := middle_H1_finite C σ p N hN
  let s := originalSequenceSwap C σ p q N hne
  have H1 := ActualRecordDoubleDownNorm.successive_downNorm C σ p q N hN hMq
    ν κq κpq hν hκq hκpq hq hpq z u v
  trace "FORWARD_READY"
  have H2 := ActualRecordDoubleDownNorm.successive_downNorm C σ q p N hN hMp
    ν κp κqp hν hκp hκqp hp hqp
    (cohomologyExteriorTransport
        (A0 := pointH C σ (source C σ p q N) 0)
        (A1 := pointH C σ (source C σ p q N) 1)
        (A0' := pointH C σ (source C σ q p N) 0)
        (A1' := pointH C σ (source C σ q p N) 1)
        (cohomologyEquiv (pairBase C σ) (A := source C σ p q N)
          (B := source C σ q p N) (ShortComplex.π₁.mapIso s) 0)
        (cohomologyEquiv (pairBase C σ) (A := source C σ p q N)
          (B := source C σ q p N) (ShortComplex.π₁.mapIso s) 1) z)
    (topExteriorTransport (V := pointH C σ (Q2 C σ q N) 0)
      (W := pointH C σ (Q1 C σ q p N) 0) (crossH0 C σ q p hne.symm N).symm v)
    (topExteriorTransport (V := pointH C σ (Q1 C σ p q N) 0)
      (W := pointH C σ (Q2 C σ p N) 0) (crossH0 C σ p q hne N) u)
  trace "REVERSE_READY"
  have H := actualNormSuccessive C σ p q hne N hN hMq hMp ν hν z u v
  trace "COMPARISON_READY"
  set_option backward.dsimp.proofs true in
    dsimp only [actualDiagram,
      OriginalInsertionDiagram.hf, OriginalInsertionDiagram.hfq1,
      OriginalInsertionDiagram.hex1, OriginalInsertionDiagram.hexH, OriginalInsertionDiagram.hh,
      OriginalInsertionDiagram.hi, OriginalInsertionDiagram.hiq2, OriginalInsertionDiagram.hex2,
      OriginalInsertionDiagram.hexG, OriginalInsertionDiagram.hg] at H
  dsimp (config := { proj := false }) only [source, Q1, Q2, middle] at H1 H2 H
  have R := H1.symm.trans (H.trans H2)
  exact R

end ActualOriginalDiagram
end ArithCoh.Archimedean.ComplexPointInsertion
