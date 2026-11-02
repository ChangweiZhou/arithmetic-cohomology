import FaltingsRRVerticalNegativePacketNorm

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

local macro "signedNegativeNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNegativePacketNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

private theorem signedNegative_real_sub {a b t s : ℝ}
    (h : a - b = t * s) : b - a = (-t) * s := by
  calc
    b - a = -(a - b) := by ring
    _ = -(t * s) := congrArg Neg.neg h
    _ = (-t) * s := (neg_mul t s).symm

#eval IO.eprintln "ABSTRACT REAL SUBTRACTION NEGATION COMPLETE"

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalSignedStep.actualRRVerticalNegativePacket_increment"
  err.flush : IO Unit)

include hν hνpos in
/-- The negative factor is the inverse of the SAME positive packet. Its norm
square is the proved original evaluation/cancellation square, not an input. -/
theorem actualRRVerticalNegativePacket_increment :
    (signedStepDensity% originalPointNormHaarChi) C (sheafTensor Iₚ N)
      (sheafTensor_locallyRankOne Iₚ N hIₚ hN)
      (actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν false) -
    (signedStepDensity% originalPointNormHaarChi) C N hN ν =
      -((actualRRNativeRestrictionDegree C p hp N hN : ℝ) + (χO : ℝ)) * logNv := by
  let M := sheafTensor Iₚ N
  let hM := sheafTensor_locallyRankOne Iₚ N hIₚ hN
  let μ := actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν false
  have hμ := actualRRVerticalSignedStepNorm_hom C hregular hdim p hp N hN ν hν false
  have hμpos := actualRRVerticalSignedStepNorm_pos C hregular hdim p hp N hN ν hνpos false
  let Q := sheafTensor Pₚ M
  let hQ := sheafTensor_locallyRankOne Pₚ M hPₚ hM
  let E := actualRRVerticalPositiveNegativeCancellation C hregular hdim p N hN
  have he := originalPointNormHaarChi_arithmeticIso C Q N hQ hN E ν hν hνpos
  have hn := (signedNegativeNorm% verticalNegativePacketNorm_cancellation)
    C hregular hdim p hp N hN ν
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "SIGNED NEGATIVE: original cancellation norm equality bound"
    err.flush
  have hchi := (signedStepPaste% mapEquality_compose)
    ((signedStepDensity% originalPointNormHaarChi) C Q hQ) hn.symm he
  have h := actualRRVerticalPositivePacket_increment C hregular hdim p hp M hM μ hμ hμpos
  have hd := actualRRNativeRestrictionDegree_iso C p hp Q N hQ hN E
  have hc := ((congrArg (fun value : ℝ => value -
    (signedStepDensity% originalPointNormHaarChi) C M hM μ) hchi.symm).trans h).trans
      (congrArg (fun degree : ℤ => ((degree : ℝ) + (χO : ℝ)) * logNv) hd)
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "SIGNED NEGATIVE: original Haar and degree equations pasted"
    err.flush
  have hfinal := signedNegative_real_sub
    (a := (signedStepDensity% originalPointNormHaarChi) C N hN ν)
    (b := (signedStepDensity% originalPointNormHaarChi) C M hM μ)
    (t := (actualRRNativeRestrictionDegree C p hp N hN : ℝ) + (χO : ℝ))
    (s := logNv) hc
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "SIGNED NEGATIVE: abstract real negation application returned"
    err.flush
  exact hfinal

#eval IO.eprintln "ORIGINAL NEGATIVE PACKET INCREMENT DECLARATION RETURNED"

end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  let names : List Lean.Name := [
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalNegativePacket_increment,
    Lean.mkPrivateNameCore `FaltingsRRVerticalNegativePacketIncrement
      `ArithCoh.Faltings.RiemannRochConstruction.signedNegative_real_sub]
  for name in names do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
#eval IO.eprintln "ORIGINAL NEGATIVE PACKET INCREMENT COMPLETE"
