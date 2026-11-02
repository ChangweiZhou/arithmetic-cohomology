import FaltingsRRVerticalTensorCoherenceCore
import FaltingsRRActualVerticalFoldHead

noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration ArithCoh.Archimedean
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.RankOneTildeTensorComparison
open scoped Classical TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

local macro "coherenceLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "coherenceFactors%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "coherenceUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalComplexUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "coherenceHead%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalFoldHead
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "coherenceFold%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualComplexFold
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "coherenceCore%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalTensorCoherenceCore
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

section ActualPower
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (coherenceLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (σ : K →+* ℂ) (N : C.X.Modules) (hN : LocallyRankOne N)
local notation "PB" => Scheme.Modules.pullback (complexFibreι C σ)

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.actualRRVerticalSignedFactorComplexUnitIso"
  err.flush : IO Unit)


/-- Exact one-factor positive/negative vertical unit map. -/
def actualRRVerticalSignedFactorComplexUnitIso (positive : Bool) :
    (Scheme.Modules.pullback (complexFibreι C σ)).obj (if positive then (coherenceLines% actualRRPrimePositive) C hregular hdim p
      else (coherenceLines% actualRRPrimeNegative) C p) ≅
      SheafOfModules.unit (complexFibre C σ).ringCatSheaf := by
  cases positive
  · exact (coherenceUnit% actualRRVerticalComplexUnitIso) C p hp σ
  · exact (coherenceFactors% actualRRVerticalPositiveComplexUnitIso) C hregular hdim p hp σ

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.actualRRVerticalSignedFactorTailIso"
  err.flush : IO Unit)


/-- The fixed signed factor acting on the exact suffix, with no assigned norm. -/
def actualRRVerticalSignedFactorTailIso (positive : Bool) :
    (Scheme.Modules.pullback (complexFibreι C σ)).obj (sheafTensor
      (if positive then (coherenceLines% actualRRPrimePositive) C hregular hdim p
        else (coherenceLines% actualRRPrimeNegative) C p) N) ≅ (Scheme.Modules.pullback (complexFibreι C σ)).obj N :=
  verticalTensorUnitTail (complexFibreι C σ) _ N
    (by cases positive
        · exact (coherenceLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
        · exact (coherenceLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p)
    hN (actualRRVerticalSignedFactorComplexUnitIso C hregular hdim p hp σ positive)

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.actualRRVerticalPowerTailComplexIso"
  err.flush : IO Unit)


/-- The exact removal of the chosen original power against its same suffix. -/
def actualRRVerticalPowerTailComplexIso (positive : Bool) (n : ℕ) :
    (Scheme.Modules.pullback (complexFibreι C σ)).obj (sheafTensor ((coherenceLines% actualRRPrimePower) C hregular hdim p positive n) N) ≅
      (Scheme.Modules.pullback (complexFibreι C σ)).obj N :=
  verticalTensorUnitTail (complexFibreι C σ) _ N
    ((coherenceLines% actualRRPrimePower_locallyRankOne) C hregular hdim p positive n) hN
    ((coherenceFactors% actualRRVerticalPrimePowerComplexUnitIso)
      C hregular hdim p hp σ positive n)

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.actualRRVerticalPowerTailComplexIso_zero"
  err.flush : IO Unit)


/-- The zero node agrees with the arithmetic unit in the original recursion. -/
theorem actualRRVerticalPowerTailComplexIso_zero (positive : Bool) :
    actualRRVerticalPowerTailComplexIso C hregular hdim p hp σ N hN positive 0 =
      (Scheme.Modules.pullback (complexFibreι C σ)).mapIso (sheafTensorLeftUnitIso N) :=
  verticalTensorUnitTail_unit (complexFibreι C σ) N hN

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.actualRRVerticalPowerTailComplexIso_succ"
  err.flush : IO Unit)


/-- Crucial finite06 successor readback: the original whole-power unit is
exactly the original associator followed by the two actual removal maps. -/
theorem actualRRVerticalPowerTailComplexIso_succ (positive : Bool) (n : ℕ) :
    let F := if positive then (coherenceLines% actualRRPrimePositive) C hregular hdim p
      else (coherenceLines% actualRRPrimeNegative) C p
    let hF : LocallyRankOne F := by
      cases positive
      · exact (coherenceLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
      · exact (coherenceLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
    let G := (coherenceLines% actualRRPrimePower) C hregular hdim p positive n
    let hG := (coherenceLines% actualRRPrimePower_locallyRankOne) C hregular hdim p positive n
    actualRRVerticalPowerTailComplexIso C hregular hdim p hp σ N hN positive (n+1) =
      (Scheme.Modules.pullback (complexFibreι C σ)).mapIso (tensorAssocLineIso F G N hF hG hN) ≪≫
      actualRRVerticalSignedFactorTailIso C hregular hdim p hp σ (sheafTensor G N)
        (sheafTensor_locallyRankOne G N hG hN) positive ≪≫
      actualRRVerticalPowerTailComplexIso C hregular hdim p hp σ N hN positive n := by
  cases positive with
  | false =>
    dsimp only
    unfold actualRRVerticalPowerTailComplexIso actualRRVerticalSignedFactorTailIso
    run_tac
      let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
        `ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPrimePowerComplexUnitIso)
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        conv_lhs => dsimp only [$id0:ident]))
    dsimp only [actualRRVerticalSignedFactorComplexUnitIso]
    rw [(coherenceCore% verticalTensorUnit_product)]
    exact verticalTensorUnitTail_assoc (complexFibreι C σ)
      ((coherenceLines% actualRRPrimeNegative) C p)
      ((coherenceLines% actualRRPrimePower) C hregular hdim p false n) N
      ((coherenceLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
      ((coherenceLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n) hN
      ((coherenceUnit% actualRRVerticalComplexUnitIso) C p hp σ)
      ((coherenceFactors% actualRRVerticalPrimePowerComplexUnitIso) C hregular hdim p hp σ false n)
  | true =>
    dsimp only
    unfold actualRRVerticalPowerTailComplexIso actualRRVerticalSignedFactorTailIso
    run_tac
      let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
        `ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPrimePowerComplexUnitIso)
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        conv_lhs => dsimp only [$id0:ident]))
    dsimp only [actualRRVerticalSignedFactorComplexUnitIso]
    rw [(coherenceCore% verticalTensorUnit_product)]
    exact verticalTensorUnitTail_assoc (complexFibreι C σ)
      ((coherenceLines% actualRRPrimePositive) C hregular hdim p)
      ((coherenceLines% actualRRPrimePower) C hregular hdim p true n) N
      ((coherenceLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p)
      ((coherenceLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n) hN
      ((coherenceFactors% actualRRVerticalPositiveComplexUnitIso) C hregular hdim p hp σ)
      ((coherenceFactors% actualRRVerticalPrimePowerComplexUnitIso) C hregular hdim p hp σ true n)

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.actualRRVerticalConsPullbackIso_eq_power"
  err.flush : IO Unit)


/-- Literal fixed-list head is this same integer-power removal, not an
independently trivialized carrier. -/
theorem actualRRVerticalConsPullbackIso_eq_power
    (d : (coherenceLines% actualRRPrime) C →₀ ℤ)
    (ps : List ((coherenceLines% actualRRPrime) C)) :
    (coherenceHead% actualRRFiniteSheafList_vertical_consPullbackIso)
      C hregular hdim σ d p hp ps =
      verticalTensorUnitTail (complexFibreι C σ)
        ((coherenceLines% actualRRIntegerPrimeSheaf) C hregular hdim p (d p))
        ((coherenceLines% actualRRFiniteSheafList) C hregular hdim d ps)
        ((coherenceLines% actualRRIntegerPrimeSheaf_locallyRankOne) C hregular hdim p (d p))
        ((coherenceLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)
        ((coherenceFactors% actualRRVerticalIntegerPrimeComplexUnitIso)
          C hregular hdim p hp σ (d p)) := by
  run_tac
    let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalFoldHead
      `ArithCoh.Faltings.RiemannRochConstruction.actualRRFiniteSheafList_vertical_consPullbackIso)
    let id1 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalFoldHead
      `ArithCoh.Faltings.RiemannRochConstruction.actualRRComplexFiniteSheafList_vertical_consIso)
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      dsimp only [$id0:ident,
        $id1:ident]))
  run_tac
    let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualComplexFold
      `ArithCoh.Faltings.RiemannRochConstruction.actualRRFiniteSheafList_complexPullbackIso)
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      conv_lhs => dsimp only [$id0:ident]))
  exact (coherenceCore% verticalTensorUnitTail_suffix) (complexFibreι C σ)
    ((coherenceLines% actualRRIntegerPrimeSheaf) C hregular hdim p (d p))
    ((coherenceLines% actualRRFiniteSheafList) C hregular hdim d ps)
    ((coherenceLines% actualRRIntegerPrimeSheaf_locallyRankOne) C hregular hdim p (d p))
    ((coherenceLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)
    ((coherenceFactors% actualRRVerticalIntegerPrimeComplexUnitIso) C hregular hdim p hp σ (d p))
    ((coherenceFold% actualRRComplexFiniteSheafList) C hregular hdim σ d ps)
    ((coherenceFold% actualRRFiniteSheafList_complexPullbackIso) C hregular hdim σ d ps)
end ActualPower
end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  let names : List Lean.Name := [
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalSignedFactorComplexUnitIso,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalSignedFactorTailIso,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPowerTailComplexIso,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPowerTailComplexIso_zero,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPowerTailComplexIso_succ,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalConsPullbackIso_eq_power]
  for name in names do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
#eval IO.eprintln "FaltingsRRVerticalPowerCoherence COMPLETE"
