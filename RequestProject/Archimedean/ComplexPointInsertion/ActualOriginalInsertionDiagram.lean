import RequestProject.Archimedean.ComplexPointInsertion.OriginalDiagramSignedComparison
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionSetup
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
namespace ArithCoh.Archimedean.ComplexPointInsertion
namespace ActualOriginalDiagram
open PointPair
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)

/-- The actual original two-insertion diagram; every field is an existing
cohomology arrow or its already proved exactness/naturality property. -/
def actualDiagram (hN : LocallyRankOne N) (hMq : LocallyRankOne (middle C σ q N)) :
    OriginalInsertionDiagram
      (pointH C σ (source C σ p q N) 0) (pointH C σ (middle C σ q N) 0)
      (pointH C σ N 0) (pointH C σ (Q1 C σ p q N) 0)
      (pointH C σ (Q2 C σ q N) 0) (pointH C σ (QT C σ p q N) 0)
      (pointH C σ (source C σ p q N) 1) (pointH C σ (middle C σ q N) 1)
      (pointH C σ N 1) where
  E := quotientH0Row C σ p q N hN hMq
  f := pointInclusion C σ p (middle C σ q N) 0
  i := pointInclusion C σ q N 0
  q1 := pointRestriction C σ p (middle C σ q N) 0
  q2 := pointRestriction C σ q N 0
  qT := totalProjection C σ p q N 0
  δ1 := pointConnecting C σ p (middle C σ q N) hMq
  δ2 := pointConnecting C σ q N hN
  δT := PointPair.δT C σ p q N
  h := pointInclusion C σ p (middle C σ q N) 1
  g := pointInclusion C σ q N 1
  fT := totalInclusion C σ p q N 0
  hT := totalInclusion C σ p q N 1
  hf := pointInclusion_zero_injective C σ p (middle C σ q N) hMq
  hi := pointInclusion_zero_injective C σ q N hN
  hfq1 := pointInclusion_restriction_exact C σ p (middle C σ q N) hMq 0
  hiq2 := pointInclusion_restriction_exact C σ q N hN 0
  hfiqT := total_FG_exact C σ p q N 0
  hex1 := pointRestriction_connecting_exact C σ p (middle C σ q N) hMq
  hex2 := pointRestriction_connecting_exact C σ q N hN
  hexT := total_Gδ_exact C σ p q N
  hexH := pointConnecting_inclusion_exact C σ p (middle C σ q N) hMq
  hexG := pointConnecting_inclusion_exact C σ q N hN
  hexHT := total_δF_exact C σ p q N
  hh := pointInclusion_one_surjective C σ p (middle C σ q N) hMq
  hg := pointInclusion_one_surjective C σ q N hN
  hmid := row_quotient_first_square C σ p q N hN hMq
  hquot := row_quotient_second_square C σ p q N hN hMq
  hfirst := row_connecting_first_square C σ p q N hN hMq
  hsecond := row_connecting_second_square C σ p q N hN hMq
  efT := totalInclusion_eq_comp C σ p q N 0
  ehT := totalInclusion_eq_comp C σ p q N 1
  hfT := total_zero_injective C σ p q N
  hhT := total_one_surjective C σ p q N hN hMq

end ActualOriginalDiagram
end ArithCoh.Archimedean.ComplexPointInsertion
