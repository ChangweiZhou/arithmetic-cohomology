import FaltingsRRActualFiniteSignedSuffixPointCore
import FaltingsRRActualFiniteSignedNormCore
import FaltingsRRActualFiniteSignedPointGreenNorm
import FaltingsOriginalKappaLambdaAssembly
import FaltingsRRActualPrimePositiveCancellation
import FaltingsRRActualVerticalFoldHead
import FaltingsPrimeHorizontalOrderedKernelIso
import RequestProject.Faltings.OriginalPrimeOrderedNormFamily
import OriginalPointUpPositivity
import RequestProject.Archimedean.ComplexPointInsertion.ActualOffSupportTensorMetric
import RequestProject.Archimedean.ComplexPointInsertion.ActualDoubleDownNorm
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorFiveTermNaturality
import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapCohomology

/-! The original H0/H1 bridge is imported from its complete original-row owner
FaltingsOriginalKappaLambdaAssembly. No arbitrary norm on O(D), insertion isometry, or compatibility
square is an input, and no unproved local replacement is declared here.

Point-fibre metrics are the original Green tensor/inverse construction in
FaltingsRRActualFiniteSignedPointGreenNorm. Determinant norms below start with
one norm on lambda(O_X), and use the existing pointUpNorm/pointDownNorm and
original sheaf-induced determinant maps on the fixed signed tensor fold.
No Green order/cancellation theorem is reproved here. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.TwistGeneration
open scoped Classical TensorProduct
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalHead%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalFoldHead
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "orderedIso%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "orderedNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalPrimeOrderedNormFamily
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local instance : HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))
local instance : HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (Spec (CommRingCat.of ℂ)))
local instance : EnoughInjectives (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_enoughInjectives (TopCat.of (Spec (CommRingCat.of ℂ)))
local notation "PB" => Scheme.Modules.pullback (complexFibreι C σ)
local notation "φ" => baseHom (complexFibreMap C σ)

/- Original-module private interfaces retained for all existing consumers.
The imported core keeps the same data and proof expressions. Its pull norm is
reducible so explicit simp-unfolds through this original private name retain
the same literal function. -/
private abbrev actualRRNormPacket (N : (complexFibre C σ).Modules) :=
  FiniteSignedNormCore.actualRRNormPacket C σ N

private abbrev actualRRPullNorm {M N : (complexFibre C σ).Modules}
    (e : pointLambda C σ M ≃ₗ[ℂ] pointLambda C σ N)
    (η : actualRRNormPacket C σ N) : actualRRNormPacket C σ M :=
  FiniteSignedNormCore.actualRRPullNorm C σ e η

private theorem actualRRPointDownNorm_pos
    (p : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)
    (hN : LocallyRankOne N)
    [FiniteDimensional ℂ (pointH C σ N 0)]
    [FiniteDimensional ℂ (pointH C σ N 1)]
    (ν : pointLambda C σ N → ℝ)
    (hν : ∀ x, x ≠ 0 → 0 < ν x)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hκ : ∀ x, x ≠ 0 → 0 < κ x) :
    ∀ x, x ≠ 0 → 0 < pointDownNorm C σ p N hN ν κ x :=
  FiniteSignedNormCore.actualRRPointDownNorm_pos C σ p N hN ν hν κ hκ

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
local instance : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
  complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- Apply the existing off-support tensor Green core to the literal suffix.
The requested point is excluded from the suffix, so no pole is discarded. -/
private abbrev actualRRDistinctSuffixPointCore
    (N : (complexFibre C σ).Modules)
    (cN : ∀ q : ComplexRationalPoint C σ,
      InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val)) :
    (ss : List (ComplexRationalPoint C σ)) →
    (q : ComplexRationalPoint C σ) → (q ∉ ss) →
      InnerProductSpace.Core ℂ
        (GeometricComplexPointFibre (iteratedKernel (complexFibreMap C σ) N ss) q.val) :=
  FiniteSignedSuffixPointCore.actualRRDistinctSuffixPointCore
    C σ hSmooth P A hConnected N cN

namespace FiniteSignedOrderedDownNorm

/-- Negative horizontal insertion: the existing downward norm, applied
recursively in the actual ordered kernel, with the existing suffix Green core. -/
@[reducible] def actualRROrderedDownNorm
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (cN : ∀ q : ComplexRationalPoint C σ,
      InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val))
    (η : actualRRNormPacket C σ N) :
    (ss : List (ComplexRationalPoint C σ)) → ss.Nodup →
      actualRRNormPacket C σ (iteratedKernel (complexFibreMap C σ) N ss)
  | [], _ => η
  | p :: ps, hs =>
      letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
        complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
      let M := iteratedKernel (complexFibreMap C σ) N ps
      let hM := iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN ps
      letI : FiniteDimensional ℂ (pointH C σ M 0) :=
        complexFibre_line_cohomology_finite C σ M hM 0
      letI : FiniteDimensional ℂ (pointH C σ M 1) :=
        complexFibre_line_cohomology_finite C σ M hM 1
      let ηM := actualRROrderedDownNorm N hN cN η ps (List.nodup_cons.mp hs).2
      let c := actualRRDistinctSuffixPointCore C σ hSmooth P A hConnected N cN
        ps p (List.nodup_cons.mp hs).1
      ⟨pointDownNorm C σ p M hM ηM.val (coreNorm c),
        pointDownNorm_smul C σ p M hM ηM.val (coreNorm c) ηM.property.1,
        actualRRPointDownNorm_pos C σ p M hM ηM.val ηM.property.2 (coreNorm c)
          (ActualDoubleDownNorm.coreNorm_pos c)⟩

#print axioms actualRROrderedDownNorm
end FiniteSignedOrderedDownNorm
end ArithCoh.Faltings.RiemannRochConstruction
