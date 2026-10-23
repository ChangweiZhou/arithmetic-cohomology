import FaltingsRRVerticalSignedStepCore
import FaltingsRRVerticalFixedPositiveNormEvaluation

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

local macro "signedStepCore%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalSignedStepCore
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedStepFactorization%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFixedPositiveHeadCore
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedStepPaste%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeIdealHomReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalSignedStep.actualRRVerticalPositivePacket_increment"
  err.flush : IO Unit)

include hν hνpos in
/-- Positive one-factor Haar increment on the exact fixed arithmetic tensor
carrier, with independent native degree of that same upper line. -/
theorem actualRRVerticalPositivePacket_increment :
    (signedStepDensity% originalPointNormHaarChi) C (sheafTensor Pₚ N)
      (sheafTensor_locallyRankOne Pₚ N hPₚ hN)
      (actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν true) -
    (signedStepDensity% originalPointNormHaarChi) C N hN ν =
      ((actualRRNativeRestrictionDegree C p hp (sheafTensor Pₚ N)
        (sheafTensor_locallyRankOne Pₚ N hPₚ hN) : ℝ) + (χO : ℝ)) * logNv := by
  let M := sheafTensor Pₚ N
  let hM := sheafTensor_locallyRankOne Pₚ N hPₚ hN
  let J := verticalNativeFixedPositiveTwistIso C hregular hdim p hp N hN
  let μ := actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν true
  have hm := originalPointNormHaarChi_arithmeticIso C Native M hNative hM J μ
    (actualRRVerticalSignedStepNorm_hom C hregular hdim p hp N hN ν hν true)
    (actualRRVerticalSignedStepNorm_pos C hregular hdim p hp N hN ν hνpos true)
  have hn : (fun w x => μ w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
      ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso J) x)) =
      originalVerticalHaarTransportedNorm C hregular hdim p v hx N hN ν := by
    funext w x
    letI : Algebra K ℂ := w.embedding.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (w.embedding.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : FiniteDimensional ℂ (HR (baseHom (complexFibreMap C w.embedding))
        ((Scheme.Modules.pullback (complexFibreι C w.embedding)).obj Native) 0) :=
      complexFibre_line_cohomology_finite C w.embedding (complexLine C w.embedding Native)
        (pullback_locallyRankOne (complexFibreι C w.embedding) Native hNative) 0
    letI : FiniteDimensional ℂ (HR (baseHom (complexFibreMap C w.embedding))
        ((Scheme.Modules.pullback (complexFibreι C w.embedding)).obj Native) 1) :=
      complexFibre_line_cohomology_finite C w.embedding (complexLine C w.embedding Native)
        (pullback_locallyRankOne (complexFibreι C w.embedding) Native hNative) 1
    change ν w ((determinantEquiv (baseHom (complexFibreMap C w.embedding))
      (verticalFixedPositiveTensorComplexIso C hregular hdim p hp N hN w.embedding))
        (determinantEquiv (baseHom (complexFibreMap C w.embedding))
          ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso J) x)) = _
    have hvalue := fixedPositiveNormEvaluation_of_factorization
      (X := complexFibre C w.embedding)
      (L := (Scheme.Modules.pullback (complexFibreι C w.embedding)).obj Native)
      (M := (Scheme.Modules.pullback (complexFibreι C w.embedding)).obj M)
      (N := (Scheme.Modules.pullback (complexFibreι C w.embedding)).obj N)
      (baseHom (complexFibreMap C w.embedding))
      (verticalNativePositiveComplexIso C hregular hdim p hp N hN w.embedding)
      ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso J)
      (verticalFixedPositiveTensorComplexIso C hregular hdim p hp N hN w.embedding)
      ((signedStepFactorization% verticalNativeFixed_unit_factorization)
        C hregular hdim p hp N hN w.embedding) (ν w) x
    have hinverse := verticalHeadHaarPointLambda_inverse_unit C hregular hdim p hp N hN w.embedding
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "SIGNED POSITIVE: cached evaluation and inverse identities bound"
      err.flush
    exact hvalue.trans (congrArg
      (fun e : pointLambda C w.embedding (complexLine C w.embedding Native) ≃ₗ[ℂ]
          pointLambda C w.embedding (complexLine C w.embedding N) => ν w (e x))
      hinverse.symm)
  dsimp only [μ] at hn hm
  have hchi := (signedStepPaste% mapEquality_compose)
    ((signedStepDensity% originalPointNormHaarChi) C Native hNative) hn.symm hm
  have h := (signedStepCore% verticalNativePacket_increment) C hregular hdim p hp N hN ν hν hνpos
  have hd := actualRRNativeRestrictionDegree_iso C p hp Native M hNative hM J
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "SIGNED POSITIVE: original Haar and native degree equalities bound"
    err.flush
  exact ((congrArg (fun value : ℝ => value -
    (signedStepDensity% originalPointNormHaarChi) C N hN ν) hchi.symm).trans h).trans
      (congrArg (fun degree : ℤ => ((degree : ℝ) + (χO : ℝ)) * logNv) hd)

end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  let names : List Lean.Name := [
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPositivePacket_increment]
  for name in names do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
#eval IO.eprintln "ORIGINAL POSITIVE PACKET INCREMENT COMPLETE"
