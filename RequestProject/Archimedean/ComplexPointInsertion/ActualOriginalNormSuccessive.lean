import RequestProject.Archimedean.ComplexPointInsertion.OriginalDiagramNormComparison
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

def actualNormSuccessive
    (hN : LocallyRankOne N) (hMq : LocallyRankOne (middle C σ q N))
    (hMp : LocallyRankOne (middle C σ p N))
    [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]
    (ν : pointLambda C σ N → ℝ)
    (hν : ∀ (c : ℂ) w, ν (c • w) = ‖c‖ * ν w)
    (z : pointLambda C σ (source C σ p q N))
    (u : TopExterior (pointH C σ (Q1 C σ p q N) 0))
    (v : TopExterior (pointH C σ (Q2 C σ q N) 0)) :=
  letI := middle_H0_finite C σ q N hN;
  letI := middle_H1_finite C σ q N hN;
  letI := source_H0_finite C σ p q N hN hMq;
  letI := source_H1_finite C σ p q N hN hMq;
  letI := Q1_H0_finite C σ p q N hMq;
  letI := Q2_H0_finite C σ q N hN;
  letI := QT_H0_finite C σ p q N hN hMq;
  letI := middle_H0_finite C σ p N hN;
  letI := middle_H1_finite C σ p N hN;
  letI := source_H0_finite C σ q p N hN hMp;
  letI := source_H1_finite C σ q p N hN hMp;
  letI := Q1_H0_finite C σ q p N hMp;
  letI := Q2_H0_finite C σ p N hN;
  letI := QT_H0_finite C σ q p N hN hMp;
  let s := originalSequenceSwap C σ p q N hne;
  normOriginalInsertionComparison
    (A0 := pointH C σ (source C σ p q N) 0)
    (B0 := pointH C σ (middle C σ q N) 0) (N0 := pointH C σ N 0)
    (Q1 := pointH C σ (Q1 C σ p q N) 0) (Q2 := pointH C σ (Q2 C σ q N) 0)
    (QT := pointH C σ (QT C σ p q N) 0)
    (A1 := pointH C σ (source C σ p q N) 1)
    (B1 := pointH C σ (middle C σ q N) 1) (N1 := pointH C σ N 1)
    (A0p := pointH C σ (source C σ q p N) 0)
    (B0p := pointH C σ (middle C σ p N) 0)
    (Q1p := pointH C σ (Q1 C σ q p N) 0) (Q2p := pointH C σ (Q2 C σ p N) 0)
    (QTp := pointH C σ (QT C σ q p N) 0)
    (A1p := pointH C σ (source C σ q p N) 1)
    (B1p := pointH C σ (middle C σ p N) 1)
    (actualDiagram C σ p q N hN hMq) (actualDiagram C σ q p N hN hMp)
    (cohomologyEquiv (pairBase C σ) (A := source C σ p q N)
      (B := source C σ q p N) (ShortComplex.π₁.mapIso s) 0)
    (cohomologyEquiv (pairBase C σ) (A := N) (B := N) (ShortComplex.π₂.mapIso s) 0)
    (cohomologyEquiv (pairBase C σ) (A := QT C σ p q N)
      (B := QT C σ q p N) (ShortComplex.π₃.mapIso s) 0)
    (cohomologyEquiv (pairBase C σ) (A := source C σ p q N)
      (B := source C σ q p N) (ShortComplex.π₁.mapIso s) 1)
    (cohomologyEquiv (pairBase C σ) (A := N) (B := N) (ShortComplex.π₂.mapIso s) 1)
    (crossH0 C σ p q hne N) (crossH0 C σ q p hne.symm N)
    (ActualTotalArrowSquares.inclusion_square C σ p q hne N 0)
    (ActualTotalArrowSquares.projection_square C σ p q hne N 0)
    (ActualSwapConnecting.connecting_natural (pairBase C σ)
      (total_shortExact C σ p q N) (total_shortExact C σ q p N) s.hom)
    (ActualTotalArrowSquares.inclusion_square C σ p q hne N 1)
    (crossH0_square C σ p q hne N hN hMq hMp)
    (crossH0_inv_square C σ p q hne N hN hMq hMp)
    ν hν (ActualAmbientIdentity.ambientExterior_identity C σ p q N hne) z u v

end ActualOriginalDiagram
end ArithCoh.Archimedean.ComplexPointInsertion
