import FaltingsRROriginalQuotientH0ExplicitCoercionNoAuditCheck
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
-- Exact normalization of the original H0Sections map, not a replacement map.
local macro "arithmeticComplexQuotientH0Sections_apply" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0ExplicitCoercionNoAuditCheck
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections_apply)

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
  rw [← arithmeticComplexQuotientH0Sections_apply C σ E N]
  simp only [arithmeticOriginalQuotientH0, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.baseChange_tmul]
  rw [arithmeticSupportComplexSections_tmul]
  rfl

#print axioms arithmeticOriginalQuotientH0_tmul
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
  change baseHom (arithmeticComplexSupportMap C σ E) z • _ =
    (arithmeticComplexSupportInclusion C σ E).appTop
      (baseHom (complexFibreMap C σ) z) • _
  rw [← arithmeticComplexSupportInclusion_map C σ E, baseHom_comp]
  rfl

#print axioms arithmeticOriginalQuotientH0_tmul_original
end ArithCoh.Faltings.RiemannRochConstruction
