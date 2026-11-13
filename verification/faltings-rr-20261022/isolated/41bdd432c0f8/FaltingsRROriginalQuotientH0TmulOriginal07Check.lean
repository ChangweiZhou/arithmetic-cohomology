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

/-- The already constructed supported H0 comparison on actual pure tensors. -/
theorem arithmeticOriginalQuotientH0_tmul
    (N : C.X.Modules) (hN : LocallyRankOne N) (z : ℂ)
    (x : HR (baseHom C.f) (restrictQuot E.ι N) 0) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    H0AddEquiv (modAb (restrictQuot (arithmeticComplexSupportInclusion C σ E)
      (complexLine C σ N))) ⊤ (arithmeticOriginalQuotientH0 C σ E N hN (z ⊗ₜ[𝓞 K] x)) =
    (arithmeticComplexSupportCoefficientIso C σ E N).hom.app ⊤
      (baseHom (arithmeticComplexSupportMap C σ E) z •
        (show Γ((Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E)).obj
          ((Scheme.Modules.pullback E.ι).obj N), ⊤) from
          ((Scheme.Modules.pullbackPushforwardAdjunction
            (arithmeticComplexSupportFirst C σ E)).unit.app
              ((Scheme.Modules.pullback E.ι).obj N)).app ⊤
            (H0AddEquiv (modAb (restrictQuot E.ι N)) ⊤ x))) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  rw [← originalSupportH0Sections_apply
    (arithmeticComplexSupportInclusion C σ E) (complexFibreMap C σ) (complexLine C σ N),
    ← arithmeticComplexQuotientH0Sections_support_apply C σ E N]
  simp only [arithmeticOriginalQuotientH0, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.baseChange_tmul]
  rw [arithmeticSupportComplexSections_tmul]
  rfl

/-- The same QH0 comparison is normalized by its actual original sheaf-map unit. -/
theorem arithmeticOriginalQuotientH0_tmul_original
    (N : C.X.Modules) (hN : LocallyRankOne N) (z : ℂ)
    (x : HR (baseHom C.f) (restrictQuot E.ι N) 0) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    H0AddEquiv (modAb (restrictQuot (arithmeticComplexSupportInclusion C σ E)
      (complexLine C σ N))) ⊤ (arithmeticOriginalQuotientH0 C σ E N hN (z ⊗ₜ[𝓞 K] x)) =
      baseHom (complexFibreMap C σ) z •
        (arithmeticOriginalQuotientSheafMap C σ E N).app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction (complexFibreι C σ)).unit.app
            (restrictQuot E.ι N)).app ⊤ (H0AddEquiv (modAb (restrictQuot E.ι N)) ⊤ x)) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  rw [arithmeticOriginalQuotientH0_tmul, Scheme.Modules.Hom.app_smul,
    ← arithmeticOriginalQuotientSheafMap_unit_section]
  change baseHom (arithmeticComplexSupportMap C σ E) z •
      (_ : Γ((Scheme.Modules.pullback (arithmeticComplexSupportInclusion C σ E)).obj
        (complexLine C σ N), ⊤)) =
    (arithmeticComplexSupportInclusion C σ E).appTop
      (baseHom (complexFibreMap C σ) z) •
      (_ : Γ((Scheme.Modules.pullback (arithmeticComplexSupportInclusion C σ E)).obj
        (complexLine C σ N), ⊤))
  rw [← arithmeticComplexSupportInclusion_map C σ E, baseHom_comp]
  rfl

end ArithCoh.Faltings.RiemannRochConstruction
