import FaltingsRRActualRestrictionPointEvaluationGluingCore
import FaltingsRRActualRestrictionPointEvaluationInverseCore
import FaltingsRRActualRestrictionSectionsPointEvaluation
import FaltingsRRActualRestrictionPointEvaluationPrefix
import FaltingsRRActualRestrictionGreenFrame
import RequestProject.ClosedImmersion.PushforwardSectionsCore
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Lean.Elab.Term

set_option Elab.async false
set_option stderrAsMessages false

run_elab do
  let err ← IO.getStderr
  err.putStrLn "RR_TOTAL_SINGLE imports complete; before local context"
  err.flush

/-! The inverse of the already fixed original support evaluation.
The gluing body is the existing original disjoint-support gluing construction,
now applied to the actual arbitrary coefficient N instead of the Serre target.
No new split, fibre coordinate, metric, or comparison map is chosen. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.Archimedean ArithCoh.SerreLambda
open scoped Classical
local macro "restrictionSections%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ) (N : C.X.Modules)
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_separable C E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra;
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local notation "Dσ" => arithmeticComplexSupport C σ E
local notation "iσ" => arithmeticComplexSupportInclusion C σ E
local notation "pσ" => primeHorizontalOriginalPoint C E σ
local notation "eσ" => primeHorizontalOriginalSupportSplit C E σ ≪≫
  primeHorizontalActualSupportIso C E σ
local notation "Wσ" => complexLine C σ N
local notation "Fσ" => (Scheme.Modules.pullback iσ).obj Wσ
local instance : Algebra ℂ Γ(Dσ, ⊤) := (arithmeticComplexSupportMap C σ E).sectionsAlgebra ⊤
local instance : Module ℂ Γ(Fσ, ⊤) := Module.compHom _ (algebraMap ℂ Γ(Dσ, ⊤))

local macro "actualRRRestrictionSupportOpen" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportOpen)
local macro "actualRRRestrictionSupportPoint_base" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportPoint_base)
local macro "actualRRRestrictionSupportFibreIso" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportFibreIso)
local macro "actualRRRestrictionSupportLocalSection" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportLocalSection)
local macro "actualRRRestrictionSupportLocalSection_injective" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportLocalSection_injective)

local macro "actualRRRestrictionSectionsPointEvaluation" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionSectionsPointEvaluation
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSectionsPointEvaluation)

local macro "actualRRRestrictionSupportLocalSection_evaluation" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationInverseCore
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportLocalSection_evaluation)

local macro "actualRRRestrictionSupportSections_glue" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationGluingCore
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportSections_glue)

run_elab do
  let err ← IO.getStderr
  err.putStrLn "RR_TOTAL_SINGLE before total evaluation"
  err.flush

/-- Total ORIGINAL evaluation on H0, not a replacement evaluation. -/
def actualRRRestrictionTotalEvaluation :
    HR (baseHom (complexFibreMap C σ)) (restrictQuot iσ Wσ) 0 →ₗ[ℂ]
      (∀ j : J, GeometricComplexPointFibre Wσ (pσ j).val) :=
  (LinearMap.pi (actualRRRestrictionSectionsPointEvaluation C E σ N)).comp
    ((restrictionSections%) C σ E N).toLinearMap


run_elab do
  let err ← IO.getStderr
  err.putStrLn "RR_TOTAL_SINGLE after total evaluation"
  err.flush

end ArithCoh.Faltings.RiemannRochConstruction
