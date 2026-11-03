import FaltingsPrimeHorizontalOrderedKernel
import FaltingsOrderedCohomologicalDeterminantFibre
import RequestProject.Archimedean.ComplexPointInsertion.GenericTotalMapTransitivity
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointNormTransport

/-! Exact original finite-prime suffix application. The only norm input is
homogeneity. The original supported quotient filtration, its connecting maps
and the existing transitivity sign are retained; the sign has proved norm one.
This is the suffix step, not yet the full norm telescope or arithmetic square. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality
open scoped TensorProduct Classical
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)

local instance primeNormHasExt : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ))
      AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))
local instance primeNormPointHasExt : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ)))
      AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (Spec (CommRingCat.of ℂ)))
local instance primeNormPointInjectives : EnoughInjectives
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ)))
      AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_enoughInjectives (TopCat.of (Spec (CommRingCat.of ℂ)))

/-- One literal suffix in the actual finite-prime ordering. This applies the
existing original-image transitivity, not a replacement determinant map. -/
def primeHorizontalSuffixQuotientSheafSquare
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (k : Fin (primeHorizontalOrderedPoints C E σ).length) :=
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  let φ := baseHom (complexFibreMap C σ)
  let ss := primeHorizontalOrderedPoints C E σ
  let p := ss[k.val]
  let tail := ss.drop (k.val + 1)
  let M := iteratedKernel (complexFibreMap C σ) N tail
  let hM : LocallyRankOne M :=
    iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN tail
  let S1 := insertionSequence p.val M
  let S2 := ShortComplex.cokernelSequence (iteratedInclusion (complexFibreMap C σ) N tail)
  let ST := ShortComplex.cokernelSequence (S1.f ≫ S2.f)
  let h1 : S1.ShortExact := by
    letI := closedImmersion_unit_epi p.val M hM
    exact kernelSequence_shortExact _
  let h2 : S2.ShortExact := OriginalCokernel.cokernelSequence_shortExact _
  let hT : ST.ShortExact := OriginalCokernel.supportedTotal_shortExact h1 h2
  let SQ := OriginalCokernel.supportedFiltration h1 h2
  let hQ : SQ.ShortExact := OriginalCokernel.supportedFiltration_shortExact h1 h2
  show ST.g ≫ SQ.g = S2.g from by
    have hc := (OriginalCokernel.totalToSecondOriginal h1 h2).comm₂₃
    simpa only [Category.id_comp] using hc.symm

#print axioms primeHorizontalSuffixQuotientSheafSquare
end ArithCoh.Faltings.RiemannRochConstruction
