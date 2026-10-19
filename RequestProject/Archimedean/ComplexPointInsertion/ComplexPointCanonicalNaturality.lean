import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTotalSwapData
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointSwapTransport

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion.ComplexPointTotalSwapNaturality
open ActualSwapCohomology SequenceInsertionNaturality ArithCoh.TwistGeneration
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)

variable (hne : p ≠ q)

def canonicalNaturalityRaw
    (hN : LocallyRankOne N) (hMq : LocallyRankOne (PointPair.middle C σ q N))
    (hMp : LocallyRankOne (PointPair.middle C σ p N))
    [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)] :=
  letI : FiniteDimensional ℂ (pointH C σ (PointPair.source C σ p q N) 0) := PointPair.source_H0_finite C σ p q N hN hMq;
  letI : FiniteDimensional ℂ (pointH C σ (PointPair.source C σ p q N) 1) := PointPair.source_H1_finite C σ p q N hN hMq;
  letI : FiniteDimensional ℂ (pointH C σ (PointPair.QT C σ p q N) 0) := PointPair.QT_H0_finite C σ p q N hN hMq;
  letI : FiniteDimensional ℂ (pointH C σ (PointPair.source C σ q p N) 0) := PointPair.source_H0_finite C σ q p N hN hMp;
  letI : FiniteDimensional ℂ (pointH C σ (PointPair.source C σ q p N) 1) := PointPair.source_H1_finite C σ q p N hN hMp;
  letI : FiniteDimensional ℂ (pointH C σ (PointPair.QT C σ q p N) 0) := PointPair.QT_H0_finite C σ q p N hN hMp;
  let s := originalSequenceSwap C σ p q N hne;
  imageFiveTermInsertion_naturality
    (A0 := pointH C σ (PointPair.source C σ p q N) 0)
    (B0 := pointH C σ N 0)
    (Q := pointH C σ (PointPair.QT C σ p q N) 0)
    (A1 := pointH C σ (PointPair.source C σ p q N) 1)
    (B1 := pointH C σ N 1)
    (A0' := pointH C σ (PointPair.source C σ q p N) 0)
    (B0' := pointH C σ N 0)
    (Q' := pointH C σ (PointPair.QT C σ q p N) 0)
    (A1' := pointH C σ (PointPair.source C σ q p N) 1)
    (B1' := pointH C σ N 1)
    (PointPair.totalInclusion C σ p q N 0) (PointPair.totalProjection C σ p q N 0)
    (PointPair.δT C σ p q N) (PointPair.totalInclusion C σ p q N 1)
    (PointPair.totalInclusion C σ q p N 0) (PointPair.totalProjection C σ q p N 0)
    (PointPair.δT C σ q p N) (PointPair.totalInclusion C σ q p N 1)
    (PointPair.total_zero_injective C σ p q N) (PointPair.total_FG_exact C σ p q N 0)
    (PointPair.total_Gδ_exact C σ p q N) (PointPair.total_δF_exact C σ p q N)
    (PointPair.total_one_surjective C σ p q N hN hMq)
    (PointPair.total_zero_injective C σ q p N) (PointPair.total_FG_exact C σ q p N 0)
    (PointPair.total_Gδ_exact C σ q p N) (PointPair.total_δF_exact C σ q p N)
    (PointPair.total_one_surjective C σ q p N hN hMp)
    (cohomologyEquiv (PointPair.pairBase C σ) (A := (PointPair.source C σ p q N)) (B := (PointPair.source C σ q p N)) (ShortComplex.π₁.mapIso s) 0)
    (cohomologyEquiv (PointPair.pairBase C σ) (A := N) (B := N) (ShortComplex.π₂.mapIso s) 0)
    (cohomologyEquiv (PointPair.pairBase C σ) (A := (PointPair.QT C σ p q N)) (B := (PointPair.QT C σ q p N)) (ShortComplex.π₃.mapIso s) 0)
    (cohomologyEquiv (PointPair.pairBase C σ) (A := (PointPair.source C σ p q N)) (B := (PointPair.source C σ q p N)) (ShortComplex.π₁.mapIso s) 1)
    (cohomologyEquiv (PointPair.pairBase C σ) (A := N) (B := N) (ShortComplex.π₂.mapIso s) 1)
    (by change (cohomologyLinearMap (PointPair.pairBase C σ) s.hom.τ₂ 0).comp
          (cohomologyLinearMap (PointPair.pairBase C σ) (PointPair.ST C σ p q N).f 0) =
        (cohomologyLinearMap (PointPair.pairBase C σ) (PointPair.ST C σ q p N).f 0).comp
          (cohomologyLinearMap (PointPair.pairBase C σ) s.hom.τ₁ 0)
        rw [← map_comp, ← map_comp, s.hom.comm₁₂])
    (by change (cohomologyLinearMap (PointPair.pairBase C σ) s.hom.τ₃ 0).comp
          (cohomologyLinearMap (PointPair.pairBase C σ) (PointPair.ST C σ p q N).g 0) =
        (cohomologyLinearMap (PointPair.pairBase C σ) (PointPair.ST C σ q p N).g 0).comp
          (cohomologyLinearMap (PointPair.pairBase C σ) s.hom.τ₂ 0)
        rw [← map_comp, ← map_comp, s.hom.comm₂₃])
    (ActualSwapConnecting.connecting_natural (PointPair.pairBase C σ)
      (PointPair.total_shortExact C σ p q N) (PointPair.total_shortExact C σ q p N) s.hom)
    (by change (cohomologyLinearMap (PointPair.pairBase C σ) s.hom.τ₂ 1).comp
          (cohomologyLinearMap (PointPair.pairBase C σ) (PointPair.ST C σ p q N).f 1) =
        (cohomologyLinearMap (PointPair.pairBase C σ) (PointPair.ST C σ q p N).f 1).comp
          (cohomologyLinearMap (PointPair.pairBase C σ) s.hom.τ₁ 1)
        rw [← map_comp, ← map_comp, s.hom.comm₁₂])

end ArithCoh.Archimedean.ComplexPointInsertion.ComplexPointTotalSwapNaturality
