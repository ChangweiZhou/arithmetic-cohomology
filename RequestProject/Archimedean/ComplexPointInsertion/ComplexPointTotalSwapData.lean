import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTotalInsertionSequence
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointSwapTransport

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion.ComplexPointTotalSwapNaturality
open ActualSwapCohomology SequenceInsertionNaturality
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)

abbrev totalImageInsertion (hN : LocallyRankOne N)
    (hMq : LocallyRankOne (PointPair.middle C σ q N))
    [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)] :=
  PointPair.totalInsertion C σ p q N hN hMq

variable (hne : p ≠ q)

def originalSequenceSwap : PointPair.ST C σ p q N ≅ PointPair.ST C σ q p N :=
  ActualSwapTotalSequence.sequenceSwap (complexFibreMap C σ) p.val q.val p.property q.property
    (fun h => hne (Subtype.ext h)) N

def ambientTransport : pointLambda C σ N ≃ₗ[ℂ] pointLambda C σ N :=
  determinantEquiv (PointPair.pairBase C σ) (A := N) (B := N)
    (ShortComplex.π₂.mapIso (originalSequenceSwap C σ p q N hne))

def sourceTransport : pointLambda C σ (PointPair.source C σ p q N) ≃ₗ[ℂ]
    pointLambda C σ (PointPair.source C σ q p N) :=
  determinantEquiv (PointPair.pairBase C σ)
    (A := PointPair.source C σ p q N) (B := PointPair.source C σ q p N)
    (ShortComplex.π₁.mapIso (originalSequenceSwap C σ p q N hne))

def quotientTransport : TopExterior (pointH C σ (PointPair.QT C σ p q N) 0) ≃ₗ[ℂ]
    TopExterior (pointH C σ (PointPair.QT C σ q p N) 0) :=
  topExteriorTransport (cohomologyEquiv (PointPair.pairBase C σ)
    (A := PointPair.QT C σ p q N) (B := PointPair.QT C σ q p N)
    (ShortComplex.π₃.mapIso (originalSequenceSwap C σ p q N hne)) 0)

theorem ambientTransport_eq : ambientTransport C σ p q N hne =
    middleDeterminantTransport (PointPair.pairBase C σ) (PointPair.ST C σ p q N)
      (PointPair.ST C σ q p N) (originalSequenceSwap C σ p q N hne) := rfl

theorem sourceTransport_eq : sourceTransport C σ p q N hne =
    firstDeterminantTransport (PointPair.pairBase C σ) (PointPair.ST C σ p q N)
      (PointPair.ST C σ q p N) (originalSequenceSwap C σ p q N hne) := rfl

theorem quotientTransport_eq : quotientTransport C σ p q N hne =
    quotientExteriorTransport (PointPair.pairBase C σ) (PointPair.ST C σ p q N)
      (PointPair.ST C σ q p N) (originalSequenceSwap C σ p q N hne) := rfl

def actualNaturalityRaw
    (hN : LocallyRankOne N) (hMq : LocallyRankOne (PointPair.middle C σ q N))
    (hMp : LocallyRankOne (PointPair.middle C σ p N))
    [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)] :=
  letI : FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ p q N).X₁ 0) :=
    sourceH0Finite C σ p q N hN hMq;
  letI : FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ p q N).X₁ 1) :=
    sourceH1Finite C σ p q N hN hMq;
  letI : FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ p q N).X₃ 0) :=
    quotientH0Finite C σ p q N hN hMq;
  letI : Subsingleton (HR (PointPair.pairBase C σ) (PointPair.ST C σ p q N).X₃ 1) :=
    quotientH1Subsingleton C σ p q N hN hMq;
  letI : FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ p q N).X₂ 0) :=
    inferInstanceAs (FiniteDimensional ℂ (pointH C σ N 0));
  letI : FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ p q N).X₂ 1) :=
    inferInstanceAs (FiniteDimensional ℂ (pointH C σ N 1));
  letI : FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ q p N).X₁ 0) :=
    sourceH0Finite C σ q p N hN hMp;
  letI : FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ q p N).X₁ 1) :=
    sourceH1Finite C σ q p N hN hMp;
  letI : FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ q p N).X₃ 0) :=
    quotientH0Finite C σ q p N hN hMp;
  letI : Subsingleton (HR (PointPair.pairBase C σ) (PointPair.ST C σ q p N).X₃ 1) :=
    quotientH1Subsingleton C σ q p N hN hMp;
  letI : FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ q p N).X₂ 0) :=
    inferInstanceAs (FiniteDimensional ℂ (pointH C σ N 0));
  letI : FiniteDimensional ℂ (HR (PointPair.pairBase C σ) (PointPair.ST C σ q p N).X₂ 1) :=
    inferInstanceAs (FiniteDimensional ℂ (pointH C σ N 1));
  sequenceImageInsertion_naturality (PointPair.pairBase C σ)
    (PointPair.ST C σ p q N) (PointPair.total_shortExact C σ p q N)
    (PointPair.ST C σ q p N) (PointPair.total_shortExact C σ q p N)
    (originalSequenceSwap C σ p q N hne)

end ArithCoh.Archimedean.ComplexPointInsertion.ComplexPointTotalSwapNaturality
