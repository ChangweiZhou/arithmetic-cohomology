import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionSetup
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

theorem sourceH0Finite (hN : LocallyRankOne N)
    (hMq : LocallyRankOne (PointPair.middle C σ q N))
    [FiniteDimensional ℂ (pointH C σ N 0)] :
    FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ p q N).X₁ 0) :=
  PointPair.source_H0_finite C σ p q N hN hMq

theorem sourceH1Finite (hN : LocallyRankOne N)
    (hMq : LocallyRankOne (PointPair.middle C σ q N))
    [FiniteDimensional ℂ (pointH C σ N 1)] :
    FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ p q N).X₁ 1) :=
  PointPair.source_H1_finite C σ p q N hN hMq

theorem quotientH0Finite (hN : LocallyRankOne N)
    (hMq : LocallyRankOne (PointPair.middle C σ q N)) :
    FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ p q N).X₃ 0) :=
  PointPair.QT_H0_finite C σ p q N hN hMq

theorem quotientH1Subsingleton (hN : LocallyRankOne N)
    (hMq : LocallyRankOne (PointPair.middle C σ q N)) :
    Subsingleton (HR (PointPair.pairBase C σ) (PointPair.ST C σ p q N).X₃ 1) :=
  PointPair.QT_H1_subsingleton C σ p q N hN hMq

theorem ambientH0Finite [FiniteDimensional ℂ (pointH C σ N 0)] :
    FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ p q N).X₂ 0) :=
  inferInstanceAs (FiniteDimensional ℂ (pointH C σ N 0))

theorem ambientH1Finite [FiniteDimensional ℂ (pointH C σ N 1)] :
    FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ p q N).X₂ 1) :=
  inferInstanceAs (FiniteDimensional ℂ (pointH C σ N 1))

end ArithCoh.Archimedean.ComplexPointInsertion.ComplexPointTotalSwapNaturality
