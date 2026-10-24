import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapCohomology
import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapTotalSequence
import RequestProject.Archimedean.ComplexPointInsertion.ConnectingNaturality

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.TwistGeneration
namespace ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapConnecting

variable {X : Scheme.{0}}
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
  (φ : ℂ →+* Γ(X, ⊤))

open ArithCoh.DRR.Divisor ActualSwapTotalSequence
variable (f : X ⟶ Spec (CommRingCat.of ℂ))
  (p q : Spec (CommRingCat.of ℂ) ⟶ X)
  (hp : p ≫ f = 𝟙 _) (hq : q ≫ f = 𝟙 _) (hne : p ≠ q) (N : X.Modules)

theorem total_shortExact : (ShortComplex.cokernelSequence (totalInclusion p q N)).ShortExact :=
  OriginalCokernel.cokernelSequence_shortExact (totalInclusion p q N)

/-- The source H1 and total-quotient H0 maps in the actual swapped diagram
commute with the original connecting arrows. -/
theorem swap_connecting :
    (cohomologyLinearMap φ (DistinctPointKernelSwap.swap f p q hp hq hne N).hom 1).comp
      (PointPair.seqδ φ (ShortComplex.cokernelSequence (totalInclusion p q N)) (total_shortExact p q N)) =
    (PointPair.seqδ φ (ShortComplex.cokernelSequence (totalInclusion q p N)) (total_shortExact q p N)).comp
      (cohomologyLinearMap φ (quotientSwap f p q hp hq hne N).hom 0) :=
  connecting_natural φ (total_shortExact p q N) (total_shortExact q p N)
    (sequenceSwap f p q hp hq hne N).hom

end ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapConnecting
