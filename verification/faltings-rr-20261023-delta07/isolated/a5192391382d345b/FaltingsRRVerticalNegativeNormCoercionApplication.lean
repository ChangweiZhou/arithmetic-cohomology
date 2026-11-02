import FaltingsRRVerticalNegativeNormPointwisePaste
import FaltingsRRVerticalSignedNormExplicitCoercionReadback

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

local macro "signedNegativePointwise%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNegativeNormPointwisePaste
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

/- Return only the ordinary coercion readback application. The transient514 expression
inspection supplies its exact existing maps, carriers and proof witnesses;
it is not retained as a proof term or an unchecked axiom. -/
local elab "originalNegativeCoercionReadback" : term => do
  let getLocalTerm (name : Lean.Name) : Lean.Elab.Term.TermElabM (Lean.TSyntax `term) := do
    let mut found : Option Lean.LocalDecl := none
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes == name then found := some decl
    let some decl := found | throwError "Missing exact original local {name}"
    Lean.Elab.Term.exprToSyntax (Lean.mkFVar decl.fvarId)
  let c ← getLocalTerm `C
  let regular ← getLocalTerm `hregular
  let dim ← getLocalTerm `hdim
  let prime ← getLocalTerm `p
  let vertical ← getLocalTerm `hp
  let n ← getLocalTerm `N
  let rankN ← getLocalTerm `hN
  let norm ← getLocalTerm `ν
  let place ← getLocalTerm `w
  let point ← getLocalTerm `x
  let pointProof ← Lean.Elab.Term.withoutErrToSorry do
    let value ← Lean.Elab.Term.elabTerm (← `(term|
      (signedNegativePointwise% verticalNegativePacketNorm_pointwisePaste)
        $c $regular $dim $prime $vertical $n $rankN $norm $place $point)) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    Lean.instantiateMVars value
  let pointType ← Lean.Meta.whnf (← Lean.Meta.inferType pointProof)
  unless pointType.getAppFn.isConstOf ``Eq && pointType.getAppArgs.size == 3 do
    throwError "Expected the exact506 original pointwise Eq"
  let originalNorm ← Lean.Elab.Term.withoutErrToSorry do
    let value ← Lean.Elab.Term.elabTerm (← `(term|
      actualRRVerticalSignedStepNorm $c $regular $dim $prime $vertical
        (sheafTensor ((signedStepLines% actualRRPrimeNegative) $c $prime) $n)
        (sheafTensor_locallyRankOne _ $n
          ((signedStepLines% actualRRPrimeNegative_locallyRankOne) $c $regular $dim $prime) $rankN)
        (actualRRVerticalSignedStepNorm $c $regular $dim $prime $vertical $n $rankN $norm false)
        true $place $point)) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    Lean.instantiateMVars value
  let normalize (value : Lean.Expr) : Lean.MetaM Lean.Expr := do
    let value ← Lean.Meta.zetaReduce value
    let value ← Lean.Core.transform value (pre := fun e =>
      return if e.isHeadBetaTarget then .visit e.headBeta else .continue)
    let value ← Lean.Meta.deltaExpand value
      (fun name => name == ``actualRRVerticalSignedStepNorm)
    let value ← Lean.Meta.zetaReduce value
    Lean.Core.transform value (pre := fun e =>
      return if e.isHeadBetaTarget then .visit e.headBeta else .continue)
  let left ← normalize originalNorm
  let right ← normalize pointType.getAppArgs[2]!
  let atPath (value : Lean.Expr) (path : List Nat) : Lean.Elab.Term.TermElabM Lean.Expr := do
    let mut value := value
    for index in path do
      let args := value.getAppArgs
      if index >= args.size then throwError "Original readback spine index out of bounds"
      value := args[index]!
    return value
  let leftNegative ← atPath left [1, 4]
  let leftPositive ← atPath left [1, 5, 4]
  let rightNegative ← atPath right [1, 4]
  let rightPositive ← atPath right [1, 5, 4]
  for value in [leftNegative, leftPositive, rightNegative, rightPositive] do
    unless value.getAppFn.isConstOf ``determinantEquiv && value.getAppArgs.size == 6 do
      throwError "Expected the exact original determinant application"
  let ln := leftNegative.getAppArgs
  let lp := leftPositive.getAppArgs
  let rn := rightNegative.getAppArgs
  let rp := rightPositive.getAppArgs
  unless ln[5]! == rn[5]! && lp[5]! == rp[5]! &&
      ln[1]! == lp[1]! && rn[1]! == rp[1]! && ln[1]! == rn[1]! &&
      ln[0]! == rn[0]! && ln[2]! == rn[2]! do
    throwError "The exact497 maps, scheme, scalar map or same-side witnesses are not shared"
  let negObj := rn[3]!.getAppArgs
  let posObj := rp[3]!.getAppArgs
  unless rn[3]!.getAppFn.isConstOf ``CategoryTheory.Functor.obj &&
      rp[3]!.getAppFn.isConstOf ``CategoryTheory.Functor.obj &&
      negObj.size == 6 && posObj.size == 6 && negObj[4]! == posObj[4]! do
    throwError "Expected the same original pullback functor"
  let negTensor := negObj[5]!.getAppArgs
  let posTensor := posObj[5]!.getAppArgs
  unless negObj[5]!.getAppFn.isConstOf ``sheafTensor &&
      posObj[5]!.getAppFn.isConstOf ``sheafTensor &&
      negTensor.size == 3 && posTensor.size == 3 && negTensor[0]! == posTensor[0]! do
    throwError "Expected the exact original signed tensor carriers"
  let negChoice := negTensor[1]!.getAppArgs
  let posChoice := posTensor[1]!.getAppArgs
  unless negTensor[1]!.getAppFn.isConstOf ``ite &&
      posTensor[1]!.getAppFn.isConstOf ``ite && negChoice.size == 5 && posChoice.size == 5 &&
      negChoice[3]! == posChoice[3]! && negChoice[4]! == posChoice[4]! do
    throwError "Expected the identical original P/I branches"
  let innerSuffix := posTensor[2]!.getAppArgs
  unless posTensor[2]!.getAppFn.isConstOf ``sheafTensor && innerSuffix.size == 3 &&
      innerSuffix[1]! == negChoice[4]! && innerSuffix[2]! == negTensor[2]! do
    throwError "Expected the exact original I tensor N suffix"
  let la := left.getAppArgs
  let ra := right.getAppArgs
  let leftPoint ← atPath left [1, 5, 5]
  let rightPoint ← atPath right [1, 5, 5]
  unless left.getAppFn == right.getAppFn && la.size == 2 && ra.size == 2 &&
      la[0]! == ra[0]! && leftPoint == rightPoint do
    throwError "Expected the same original norm, place and determinant section"
  let hLeft ← atPath left [1, 0, 10, 2, 0, 3, 5]
  let hRight ← atPath right [1, 0, 10, 2, 0, 3, 5]
  let fn := Lean.mkConst ``verticalSignedNormExplicitCoercion_hasExt_readback
  let initialType ← Lean.Meta.whnf (← Lean.Meta.inferType (Lean.mkApp2 fn negTensor[0]! rn[0]!))
  unless initialType.isForall do throwError "Expected the existing HasExt witness binder"
  let witnessType := initialType.bindingDomain!
  for (label, witness) in [("MAP", ln[1]!), ("GOAL_COERCION", hLeft), ("506_COERCION", hRight)] do
    let actualType ← Lean.Meta.inferType witness
    unless (← Lean.Meta.isProp actualType) && (← Lean.Meta.isDefEq actualType witnessType) do
      throwError "Original {label} parameter is not the exact HasExt proof"
    (← IO.getStderr).putStrLn ("ORIGINAL HAS-EXT PARAMETER " ++ label ++
      " head=" ++ toString witness.getAppFn.constName? ++ " typeHash=" ++ toString (hash actualType))
  let normAtPlace := Lean.mkApp right.getAppFn ra[0]!
  let proof := Lean.mkAppN fn
    #[negTensor[0]!, rn[0]!, ln[1]!, hLeft, hRight, negObj[4]!, rn[2]!,
      posChoice[3]!, negChoice[4]!, negTensor[2]!, rp[5]!, rn[5]!, normAtPlace, rightPoint]
  let readbackType ← Lean.Meta.whnf (← Lean.Meta.inferType proof)
  unless readbackType.getAppFn.isConstOf ``Eq && readbackType.getAppArgs.size == 3 do
    throwError "Expected the coercion readback equality"
  let obtainedLeft ← normalize readbackType.getAppArgs[1]!
  let obtainedRight ← normalize readbackType.getAppArgs[2]!
  (← IO.getStderr).putStrLn ("EXACT ORIGINAL ENDPOINT GUARD left=" ++ toString (obtainedLeft == left) ++
    " right=" ++ toString (obtainedRight == right))
  (← IO.getStderr).flush
  unless obtainedLeft == left && obtainedRight == right do
    throwError "Installed-witness readback does not yet reproduce the exact original coercion endpoints"
  (← IO.getStderr).putStrLn "ORIGINAL COERCION HAS-EXT APPLICATION RETURNED"
  (← IO.getStderr).flush
  return proof

#eval IO.eprintln "BEGIN ORIGINAL NEGATIVE NORM COERCION READBACK"

include C hregular hdim p hp N hN ν in
private def verticalNegativePacketNorm_coercionReadback (w : InfinitePlace K)
    (x : pointLambda C w.embedding
      (complexLine C w.embedding (sheafTensor Pₚ (sheafTensor Iₚ N)))) :=
  originalNegativeCoercionReadback

#eval IO.eprintln "ORIGINAL NEGATIVE NORM COERCION READBACK DECLARATION RETURNED"

end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  let name := Lean.mkPrivateNameCore `FaltingsRRVerticalNegativeNormCoercionApplication
    `ArithCoh.Faltings.RiemannRochConstruction.verticalNegativePacketNorm_coercionReadback
  let id := Lean.mkIdent name
  Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
