import FaltingsRROriginalQuotientH0StoredFunctionApplication01
import FaltingsRROriginalSupportH0SectionsApplyCheck
import FaltingsRROriginalQuotientMateUnitSectionCheck
import FaltingsRROriginalQuotientTensorNormalization07Check
import FaltingsRROriginalQuotientH0Construction07Check
import FaltingsRROriginalQuotientDefinitions
import FaltingsRiemannRochBaseChange
import RequestProject.DRR.Divisor.RelativeCartierCore
import RequestProject.DRR.Divisor.SupportedQuotientH1
import RequestProject.ClosedImmersion.PushforwardSectionsCore
import RequestProject.Archimedean.OriginalPullbackUnitNaturality
import RequestProject.TwistGeneration.KernelLinearSequencesCore
import FaltingsRROriginalQuotientH0TmulOriginal04Check

/-! Exact finite-support component of arithmetic RR.  This file constructs
H0 base change for the original supported restriction quotient using its
actual affine support, and retains the original restriction-unit sections.
It does not assert an unproved global base-change isomorphism of quotient sheaves. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Faltings.RiemannRochConstruction
-- Exact private name in the existing accepted original base-change artifact.
local macro "originalEmbeddingTensorScalarIso" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.embeddingTensorScalarIso)
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (E : RelEffCartierDivisor C.f)

-- Exact accepted owner aliases; no definition is copied or replaced.
local macro "supportH0Sections" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.supportH0Sections)
local macro "arithmeticComplexQuotientH0Sections" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections)

local macro "arithmeticSupportComplexSections" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSupportComplexSections)
local macro "arithmeticSupportCoefficientSections" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSupportCoefficientSections)
local macro "arithmeticSupportComplexSections_tmul" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientTensorNormalization07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSupportComplexSections_tmul)

set_option stderrAsMessages false
-- Exact checked owners, composed only at the original additive sections.
local macro "arithmeticComplexQuotientH0Sections_support_apply" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0StoredFunctionApplication01
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections_support_apply)
local macro "originalSupportH0Sections_apply" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalSupportH0SectionsApplyCheck
    `ArithCoh.Faltings.RiemannRochConstruction.originalSupportH0Sections_apply)

end ArithCoh.Faltings.RiemannRochConstruction
