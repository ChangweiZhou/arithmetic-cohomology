import FaltingsRRVerticalSignedStep

/-! Telescoping is along the literal signed power
and literal suffix used by finite06. No support ordering/descent theorem and
no universal divisor recurrence is imposed. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.DRR.HorizontalIteration
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped Classical TensorProduct
local macro "powerChiLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "powerChiNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "powerChiFactors%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "powerChiNativeDivisor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualNativeDivisorDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "powerChiDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
section Power
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (powerChiLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  (ν : ∀ w : InfinitePlace K, pointLambda C w.embedding (complexLine C w.embedding N) → ℝ)
  (hν : ∀ w (c : ℂ) x, ν w (c • x) = ‖c‖ * ν w x)
  (hνpos : ∀ w x, x ≠ 0 → 0 < ν w x)
local notation "Power" b:arg n:arg => (powerChiLines% actualRRPrimePower) C hregular hdim p b n
local notation "hPower" b:arg n:arg => (powerChiLines% actualRRPrimePower_locallyRankOne) C hregular hdim p b n
local notation "M" b:arg n:arg => sheafTensor (Power b n) N
local notation "hM" b:arg n:arg => sheafTensor_locallyRankOne (Power b n) N (hPower b n) hN
local notation "v" => (powerChiLines% actualRRVerticalPlace) C p hp
local notation "hx" => (powerChiLines% actualRRVerticalPlace_image) C p hp
local notation "χO" => originalVerticalComponent_anyLine_eulerDimension C p v hx
  (SheafOfModules.unit (Scheme.ringCatSheaf (originalVerticalComponentScheme C p v hx)))
  (originalUnit_locallyRankOne _)
local notation "logNv" => Real.log (Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal (v)) : ℝ)
local notation "α" => actualRRNativePrimeRestrictionDegree C p hp hregular hdim p
local notation "dN" => actualRRNativeRestrictionDegree C p hp N hN

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedPowerChi.actualRRVerticalPowerTailNorm"
  err.flush : IO Unit)


/-- Exactly the whole-power unit norm, shown below to telescope by the same
arithmetic associators that occur in the fixed signed construction. -/
def actualRRVerticalPowerTailNorm (positive : Bool) (n : ℕ) (w : InfinitePlace K) :
    pointLambda C w.embedding (complexLine C w.embedding (M positive n)) → ℝ :=
  fun x => ν w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
    (actualRRVerticalPowerTailComplexIso C hregular hdim p hp w.embedding N hN positive n) x)


#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedPowerChi.actualRRVerticalPowerTailNorm_hom"
  err.flush : IO Unit)

include hν in
theorem actualRRVerticalPowerTailNorm_hom (positive : Bool) (n : ℕ)
    (w : InfinitePlace K) (c : ℂ) x :
    actualRRVerticalPowerTailNorm C hregular hdim p hp N hN ν positive n w (c • x) =
      ‖c‖ * actualRRVerticalPowerTailNorm C hregular hdim p hp N hN ν positive n w x := by
  dsimp only [actualRRVerticalPowerTailNorm]
  exact (congrArg (ν w)
    ((determinantEquiv (baseHom (complexFibreMap C w.embedding))
      (actualRRVerticalPowerTailComplexIso C hregular hdim p hp w.embedding N hN positive n)).map_smul c x)).trans
    (hν w c _)


#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedPowerChi.actualRRVerticalPowerTailNorm_pos"
  err.flush : IO Unit)

include hνpos in
theorem actualRRVerticalPowerTailNorm_pos (positive : Bool) (n : ℕ)
    (w : InfinitePlace K) x (hnonzero : x ≠ 0) :
    0 < actualRRVerticalPowerTailNorm C hregular hdim p hp N hN ν positive n w x :=
  hνpos w _ ((LinearEquiv.map_ne_zero_iff _).mpr hnonzero)

end «Power»
end ArithCoh.Faltings.RiemannRochConstruction

#eval IO.eprintln "WHOLE DECLARATION STAGE RETURNED"

open Lean Elab Command
run_cmd do
  let names : List Lean.Name := [
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPowerTailNorm,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPowerTailNorm_hom,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPowerTailNorm_pos]
  for name in names do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
