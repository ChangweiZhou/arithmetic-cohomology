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

namespace FiniteSignedSuffixPointCore

/-- Apply the existing off-support tensor Green core to the literal suffix.
The requested point is excluded from the suffix, so no pole is discarded. -/
@[reducible] def actualRRDistinctSuffixPointCore
    (N : (complexFibre C σ).Modules)
    (cN : ∀ q : ComplexRationalPoint C σ,
      InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val)) :
    (ss : List (ComplexRationalPoint C σ)) →
    (q : ComplexRationalPoint C σ) → (q ∉ ss) →
      InnerProductSpace.Core ℂ
        (GeometricComplexPointFibre (iteratedKernel (complexFibreMap C σ) N ss) q.val)
  | [], q, _ => cN q
  | p :: ps, q, hq =>
      letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
        complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
      ActualOffSupportFibreTensor.twistGreenCore C σ q p
        (fun heq => hq (List.mem_cons.mpr (Or.inl heq)))
        (iteratedKernel (complexFibreMap C σ) N ps)
        (actualRRDistinctSuffixPointCore N cN ps q
          (fun h => hq (List.mem_cons_of_mem p h)))
        (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q)
        (complexFibreMultiplicativeGreen_pos C σ hSmooth P A hConnected p q
          (fun heq => hq (List.mem_cons.mpr (Or.inl heq))))

#print axioms actualRRDistinctSuffixPointCore
end FiniteSignedSuffixPointCore
end ArithCoh.Faltings.RiemannRochConstruction
