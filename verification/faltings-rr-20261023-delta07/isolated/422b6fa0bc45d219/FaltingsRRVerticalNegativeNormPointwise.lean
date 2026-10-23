import FaltingsRRVerticalPositivePacketIncrement

noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped Classical TensorProduct
local macro "signedStepLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedStepDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedStepIndex%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFiniteIndex
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedStepDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (signedStepLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  (ν : ∀ w : InfinitePlace K, pointLambda C w.embedding (complexLine C w.embedding N) → ℝ)
  (hν : ∀ w (c : ℂ) x, ν w (c • x) = ‖c‖ * ν w x)
  (hνpos : ∀ w x, x ≠ 0 → 0 < ν w x)
local notation "Pₚ" => (signedStepLines% actualRRPrimePositive) C hregular hdim p
local notation "Iₚ" => (signedStepLines% actualRRPrimeNegative) C p
local notation "hPₚ" => (signedStepLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
local notation "hIₚ" => (signedStepLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
local notation "v" => (signedStepLines% actualRRVerticalPlace) C p hp
local notation "hx" => (signedStepLines% actualRRVerticalPlace_image) C p hp
local notation "V" => originalVerticalComponentScheme C p v hx
local notation "χO" => originalVerticalComponent_anyLine_eulerDimension C p v hx
  (SheafOfModules.unit (Scheme.ringCatSheaf (originalVerticalComponentScheme C p v hx))) (originalUnit_locallyRankOne _)
local notation "logNv" => Real.log (Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal (v)) : ℝ)
local notation "Native" => originalRegularModel_verticalPositiveTwist C hregular hdim p v hx N hN
local notation "hNative" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim p v hx N hN

local macro "signedStepPaste%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeIdealHomReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

#eval IO.eprintln "BEGIN INFERRED ORIGINAL CANCELLATION POINTWISE APPLICATION"

/- The same original442 application, inferred before any explicit norm target
or function extensionality. No new norm, square, or metric premise is supplied. -/
private def verticalNegativePacketNorm_pointwise (w : InfinitePlace K)
    (x : pointLambda C w.embedding
      (complexLine C w.embedding (sheafTensor Pₚ (sheafTensor Iₚ N)))) :=
  let M := sheafTensor Iₚ N
  let hM := sheafTensor_locallyRankOne Iₚ N hIₚ hN
  let Q := sheafTensor Pₚ M
  let hQ := sheafTensor_locallyRankOne Pₚ M hPₚ hM
  let E := actualRRVerticalPositiveNegativeCancellation C hregular hdim p N hN
  letI : FiniteDimensional ℂ (HR (baseHom (complexFibreMap C w.embedding))
      ((Scheme.Modules.pullback (complexFibreι C w.embedding)).obj Q) 0) :=
    complexFibre_line_cohomology_finite C w.embedding (complexLine C w.embedding Q)
      (pullback_locallyRankOne (complexFibreι C w.embedding) Q hQ) 0
  letI : FiniteDimensional ℂ (HR (baseHom (complexFibreMap C w.embedding))
      ((Scheme.Modules.pullback (complexFibreι C w.embedding)).obj Q) 1) :=
    complexFibre_line_cohomology_finite C w.embedding (complexLine C w.embedding Q)
      (pullback_locallyRankOne (complexFibreι C w.embedding) Q hQ) 1
  fixedPositiveNormEvaluation_of_factorization
    (X := complexFibre C w.embedding)
    (L := (Scheme.Modules.pullback (complexFibreι C w.embedding)).obj Q)
    (M := (Scheme.Modules.pullback (complexFibreι C w.embedding)).obj M)
    (N := (Scheme.Modules.pullback (complexFibreι C w.embedding)).obj N)
    (baseHom (complexFibreMap C w.embedding))
    ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso E)
    (actualRRVerticalSignedFactorTailIso C hregular hdim p hp w.embedding M hM true)
    (actualRRVerticalSignedFactorTailIso C hregular hdim p hp w.embedding N hN false)
    (actualRRVerticalPositiveNegativeCancellation_complex C hregular hdim p hp w.embedding N hN)
    (ν w) x

#eval IO.eprintln "INFERRED ORIGINAL CANCELLATION POINTWISE DECLARATION RETURNED"

end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  let name := Lean.mkPrivateNameCore `FaltingsRRVerticalNegativeNormPointwise
    `ArithCoh.Faltings.RiemannRochConstruction.verticalNegativePacketNorm_pointwise
  let id := Lean.mkIdent name
  Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
