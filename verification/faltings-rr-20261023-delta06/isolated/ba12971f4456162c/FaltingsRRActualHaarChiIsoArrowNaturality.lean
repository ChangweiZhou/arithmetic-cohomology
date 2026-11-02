import FaltingsRRActualHaarChiIsoArrowCohomology
import RequestProject.Archimedean.ComplexLineCohomologyFinite
import FaltingsRRActualHaarChiIsoArrowPrefix
import FaltingsRRActualInsertionArithmeticCech
import FaltingsRRActualInsertionEmbeddingCech
import FaltingsRRActualInsertionRectangleCech
import FaltingsDirectSingleApply
import FaltingsOriginalCoefficientHomNaturality
import FaltingsRROriginalQuotientRowMorphism
import RequestProject.Faltings.OriginalHaarPointFrames
import RequestProject.Faltings.OriginalInsertionHaarChiReadback
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorTransportNormalization
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The shared arithmetic-sheaf-isomorphism
application for the fixed signed RR fold. The two original HR coordinate
lattices, actual torsion modules and original pointLambda norm are unchanged.
The only norm is pulled through the actual PB.mapIso determinant map. No
isometry, Jacobian, index, determinant-degree comparison or recurrence is
supplied. All volume and frame identities below are literal applications of
existing coordinate/Jacobian/exterior producers. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField Module MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped TensorProduct Classical BigOperators Matrix nonZeroDivisors
local elab "arithmeticStandardOpens" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "embeddingBase" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.embeddingBase
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "embeddingScalarRing" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.embeddingScalarRing
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticCechH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticCechH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticEmbeddingH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticEmbeddingH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticEmbeddingCechHomologyIso" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "complexFibreCechH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "complexFibreCechH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticComplexH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticComplexH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticPointH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPointH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticPointH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPointH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "directToOriginalComplexH" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.directToOriginalComplexH
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local macro "originalSysMap%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalTensorCechNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalSystemMap)
local macro "rectangleSysMap%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalTensorCechNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticRectangleSystemMap)
local macro "arithmeticCech0%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionArithmeticCech
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH0_naturality)
local macro "arithmeticCech1%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionArithmeticCech
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH1_naturality)
local macro "embeddingCech%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionEmbeddingCech
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso_naturality)
local macro "rectangleCech0%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionRectangleCech
    `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH0_naturality)
local macro "rectangleCech1%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionRectangleCech
    `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH1_naturality)
local macro "isoCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "isoDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "isoReadback%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionHaarChiReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "isoSingleApply%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsDirectSingleApply
    `ArithCoh.Faltings.RiemannRochConstruction.originalDirectH_single_apply)
local macro "isoChain%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsDirectOriginalChain
    `ArithCoh.Faltings.RiemannRochConstruction.originalRestrictionClosedChain)
local macro "isoCoefficientSquare%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCoefficientHomNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.originalCoefficientMap_naturality)
local macro "isoFrameChange%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsImageRowBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.imageDensity_topDetVector_change)
namespace ArithCoh.Faltings.RiemannRochConstruction
section ArrowNaturality
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)
  (N M : C.X.Modules) (hN : LocallyRankOne N) (hM : LocallyRankOne M)
  (u : N ⟶ M) (σ : K →+* ℂ)
local notation "A" => N
local notation "hA" => hN
local notation "L" => N
local notation "fA" q:arg => cohomologyLinearMap (baseHom C.f) u q
local notation "uσ" => (Scheme.Modules.pullback
  (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ))).map u
local notation "φσ" => baseHom (complexFibreMap C σ)
local instance : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))

local macro "actualIsoEmbeddingH0_naturality" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHaarChiIsoArrowPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualIsoEmbeddingH0_naturality)

local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
local instance (q : ℕ) : FiniteDimensional ℂ (pointH C σ (complexLine C σ N) q) :=
  complexFibre_line_cohomology_finite C σ (complexLine C σ N)
    (pullback_locallyRankOne (complexFibreι C σ) N hN) q
local instance (q : ℕ) : FiniteDimensional ℂ (pointH C σ (complexLine C σ M) q) :=
  complexFibre_line_cohomology_finite C σ (complexLine C σ M)
    (pullback_locallyRankOne (complexFibreι C σ) M hM) q

/-- The actual double scalar extension used by the Haar frame, not a newly
chosen base-change comparison. -/
private theorem actualIsoScalarExtension_naturality (q : Fin 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ x,
    originalHaarPointScalarExtension C M hM σ q
      (((fA q).baseChange K).baseChange ℂ x) =
      cohomologyLinearMap φσ ((Scheme.Modules.pullback (complexFibreι C σ)).map u) q
        (originalHaarPointScalarExtension C N hN σ q x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro x
  fin_cases q
  · change arithmeticPointH0 C σ M hM
        (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
          (HR (baseHom C.f) M 0) (((fA 0).baseChange K).baseChange ℂ x)) =
      cohomologyLinearMap φσ ((Scheme.Modules.pullback (complexFibreι C σ)).map u) 0
        (arithmeticPointH0 C σ N hN
          (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
            (HR (baseHom C.f) N 0) x))
    rw [LinearMap.baseChange_baseChange]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact congrArg (fun f => f
      (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
        (HR (baseHom C.f) N 0) x))
      (actualIsoPointH0_naturality C N M hN hM u σ)
  · change arithmeticPointH1 C σ M hM
        (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
          (HR (baseHom C.f) M 1) (((fA 1).baseChange K).baseChange ℂ x)) =
      cohomologyLinearMap φσ ((Scheme.Modules.pullback (complexFibreι C σ)).map u) 1
        (arithmeticPointH1 C σ N hN
          (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
            (HR (baseHom C.f) N 1) x))
    rw [LinearMap.baseChange_baseChange]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact congrArg (fun f => f
      (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
        (HR (baseHom C.f) N 1) x))
      (actualIsoPointH1_naturality C N M hN hM u σ)

end ArrowNaturality

end ArithCoh.Faltings.RiemannRochConstruction
