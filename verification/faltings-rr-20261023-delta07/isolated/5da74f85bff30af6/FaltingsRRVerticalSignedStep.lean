import FaltingsRRVerticalNegativePacketIncrement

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

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalSignedStep.actualRRVerticalSignedPacket_increment"
  err.flush : IO Unit)

include hν hνpos in
/-- Both signs in the same scalar polynomial, for induction on the fixed
natural power. The sign is literal Bool, not a recurrence assumption. -/
theorem actualRRVerticalSignedPacket_increment (positive : Bool) :
    let F := if positive then Pₚ else Iₚ
    let hF : LocallyRankOne F := by
      cases positive
      · exact hIₚ
      · exact hPₚ
    (signedStepDensity% originalPointNormHaarChi) C (sheafTensor F N)
      (sheafTensor_locallyRankOne F N hF hN)
      (actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν positive) -
    (signedStepDensity% originalPointNormHaarChi) C N hN ν =
      ((if positive then (1:ℝ) else -1) *
        ((actualRRNativeRestrictionDegree C p hp N hN : ℝ) + (χO : ℝ)) +
        (if positive then (actualRRNativePrimeRestrictionDegree C p hp hregular hdim p : ℝ)
          else 0)) * logNv := by
  cases positive with
  | false =>
      simpa only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, add_zero] using
        actualRRVerticalNegativePacket_increment C hregular hdim p hp N hN ν hν hνpos
  | true =>
      have h := actualRRVerticalPositivePacket_increment C hregular hdim p hp N hN ν hν hνpos
      have hd := actualRRNativeRestrictionDegree_tensor C p hp Pₚ N hPₚ hN
      have hs :
          ((actualRRNativeRestrictionDegree C p hp (sheafTensor Pₚ N)
            (sheafTensor_locallyRankOne Pₚ N hPₚ hN) : ℝ) + (χO : ℝ)) * logNv =
          ((actualRRNativeRestrictionDegree C p hp N hN : ℝ) + (χO : ℝ) +
            (actualRRNativePrimeRestrictionDegree C p hp hregular hdim p : ℝ)) * logNv := by
        simpa only [actualRRNativePrimeRestrictionDegree, Int.cast_add,
          add_assoc, add_left_comm, add_comm] using
            congrArg (fun degree : ℤ => ((degree : ℝ) + (χO : ℝ)) * logNv) hd
      simpa only [↓reduceIte, one_mul] using h.trans hs

end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  let names : List Lean.Name := [
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalSignedPacket_increment]
  for name in names do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
#eval IO.eprintln "ORIGINAL BOTH SIGN PACKET INCREMENT COMPLETE"
