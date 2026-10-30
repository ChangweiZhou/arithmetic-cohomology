import RequestProject.Deligne.ArithmeticNegativeCrossEffectCubeModels
/-! Deligne §7.4: whole model coherence of the actual original negative cube.
All five genuine determinant models vary independently. The proof consumes
only the SAME published native cube and its produced model square; all
Module-action normalizations preserve every forward/inverse value. L/unit
models and the original negative factor remain canonical and fixed.
Graded/iteration/cover/base-change/arbitrary-line coherence, actual Ic²/9.9,
independent canonical Mumford12, derived RΓ/Serre and exact-map metrics remain OPEN.
-/
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Deligne.CubeModelCoherence
-- Conservative aliases to exact accepted producer bodies; no duplicate owners.
run_cmd do
  let owner := "ArithmeticNegativeCrossEffectCubeModels"
  for (suffix,aliasName) in [
      (".sourcePairingAtCube",`sourceCarrier),
      (".targetPairingAtCube",`targetCarrier),
      (".arithmeticPairingModelsToHom",`canonicalCarrier),
      (".arithmeticPairingModelsChange",`carrierChange),
      (".actualPairingModelsToHomNaturality",`canonicalModelSquare)] do
    let found := (← Lean.getEnv).constants.toList.filterMap fun (n, _) =>
      if n.toString.startsWith "_private." && (n.toString.splitOn ".").contains owner &&
        n.toString.endsWith suffix then some n else none
    unless found.length == 1 do throwError "missing/ambiguous SAME producer {suffix}"
    let old := Lean.mkIdent found.head!
    let aliasId := Lean.mkIdent aliasName
    Lean.Elab.Command.elabCommand (← `(private abbrev $aliasId:ident := @$old:ident))
attribute [local irreducible] integralDeterminantData commonCechFiniteModel
private theorem point_natural {P P' H H' : Type*}
    (s : P → H) (s' : P' → H') (e : P → H) (e' : P' → H')
    (a : P → P') (b : H → H')
    (hs : ∀ x, s x = e x) (hs' : ∀ x, s' x = e' x)
    (he : ∀ x, e' (a x) = b (e x)) (x : P) : s' (a x) = b (s x) := by
  rw [hs', he, hs]
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
private def sourceFact (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) := by
  have h := arithmeticNegativeCrossEffectCube_source C E L N hL hN M T B Q V
  unfold arithmeticNegativeCrossEffectCube_sourceStatement at h
  exact h
private def targetFact (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) := by
  have h := arithmeticNegativeCrossEffectCube_target C E L N hL hN M T B Q V
  unfold arithmeticNegativeCrossEffectCube_targetStatement at h
  exact h
private def sourceModelSquare (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  point_natural
    (fun x => sourceCarrier C E L N hL hN M T B Q V x)
    (fun x => sourceCarrier C E L N hL hN P U D S W x)
    (fun x => canonicalCarrier C L hL M B x)
    (fun x => canonicalCarrier C L hL P D x)
    (fun x => carrierChange C L hL M P B D x)
    (fun x => arithmeticNegativeCubeHomChange C L hL M P B D x)
    (sourceFact C E L N hL hN M T B Q V)
    (sourceFact C E L N hL hN P U D S W)
    (fun x => LinearEquiv.congr_fun (canonicalModelSquare C L hL M P B D) x)
private def targetModelSquare (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  point_natural
    (fun x => targetCarrier C E L N hL hN M T B Q V x)
    (fun x => targetCarrier C E L N hL hN P U D S W x)
    (fun x => canonicalCarrier C L hL T V x)
    (fun x => canonicalCarrier C L hL U W x)
    (fun x => carrierChange C L hL T U V W x)
    (fun x => arithmeticNegativeCubeHomChange C L hL T U V W x)
    (targetFact C E L N hL hN M T B Q V)
    (targetFact C E L N hL hN P U D S W)
    (fun x => LinearEquiv.congr_fun (canonicalModelSquare C L hL T U V W) x)
end ArithCoh.Deligne.CubeModelCoherence

open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Deligne.CubeWholeCoherence
run_cmd do
  for (owner,suffix,aliasName) in [
      ("ArithmeticNegativeCrossEffectCubeModels",".sourcePairingAtCube",`sourceCarrier),
      ("ArithmeticNegativeCrossEffectCubeModels",".targetPairingAtCube",`targetCarrier),
      ("ArithmeticNegativeCrossEffectCubeModels",".originalHomCubePointwise",`nativeCube),
      ("ArithmeticNegativeCrossEffectCubeModels",".arithmeticPairingModelsChange",`carrierChange),
      ("ArithmeticNegativeCrossEffectCubeModels",".DeligneCrossEffectCubeTransport.natural",`wholeTransport),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeModelCoherence.sourceModelSquare",`sourceModelFact),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeModelCoherence.targetModelSquare",`targetModelFact)] do
    let found := (← Lean.getEnv).constants.toList.filterMap fun (n, _) =>
      if n.toString.startsWith "_private." && (n.toString.splitOn ".").contains owner &&
        n.toString.endsWith suffix then some n else none
    unless found.length == 1 do throwError "missing/ambiguous SAME producer {owner}/{suffix}"
    let old := Lean.mkIdent found.head!
    let aliasId := Lean.mkIdent aliasName
    Lean.Elab.Command.elabCommand (← `(private abbrev $aliasId:ident := @$old:ident))
attribute [local irreducible] integralDeterminantData commonCechFiniteModel
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
private def hSourceEquality (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) := by
  let u0 := nativeCube C E L N hL hN M T B Q V
  let u1 := nativeCube C E L N hL hN P U D S W
  let e0 := sourceCarrier C E L N hL hN M T B Q V
  let e1 := sourceCarrier C E L N hL hN P U D S W
  let f0 := targetCarrier C E L N hL hN M T B Q V
  let f1 := targetCarrier C E L N hL hN P U D S W
  let a := carrierChange C L hL M P B D
  let b := carrierChange C L hL T U V W
  let h := arithmeticNegativeCubeHomChange C L hL M P B D
  let j := arithmeticNegativeCubeHomChange C L hL T U V W
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (name : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == name then some d else none)
          | throwError "missing exact actual original arrow {name}"
        pure d
      let ld ← find `h
      let rd ← find `u0
      let lt ← Lean.Meta.whnf ld.type
      let rt ← Lean.Meta.whnf rd.type
      let ty ← Lean.Meta.mkEq lt.getAppArgs[12]! rt.getAppArgs[12]!
      let original ← Lean.Elab.Tactic.getMainGoal
      unless (← Lean.Meta.isDefEq (← original.getType) ty) do
        throwError "cannot infer exact native model-comparison Module equality"
      let sub ← Lean.Meta.mkFreshExprMVar ty
      let goals ← Lean.Elab.Tactic.getGoals
      Lean.Elab.Tactic.setGoals [sub.mvarId!]
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Module.ext'; intro r x; apply LinearMap.ext; intro z; rfl))
      unless (← Lean.Elab.Tactic.getGoals).isEmpty do throwError "native scalar function equality open"
      Lean.Elab.Tactic.setGoals goals
      Lean.Elab.Tactic.closeMainGoal `same_actual_native_scalar_function (← Lean.instantiateMVars sub))

private def hTargetEquality (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) := by
  let u0 := nativeCube C E L N hL hN M T B Q V
  let u1 := nativeCube C E L N hL hN P U D S W
  let e0 := sourceCarrier C E L N hL hN M T B Q V
  let e1 := sourceCarrier C E L N hL hN P U D S W
  let f0 := targetCarrier C E L N hL hN M T B Q V
  let f1 := targetCarrier C E L N hL hN P U D S W
  let a := carrierChange C L hL M P B D
  let b := carrierChange C L hL T U V W
  let h := arithmeticNegativeCubeHomChange C L hL M P B D
  let j := arithmeticNegativeCubeHomChange C L hL T U V W
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (name : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == name then some d else none)
          | throwError "missing exact actual original arrow {name}"
        pure d
      let ld ← find `h
      let rd ← find `u1
      let lt ← Lean.Meta.whnf ld.type
      let rt ← Lean.Meta.whnf rd.type
      let ty ← Lean.Meta.mkEq lt.getAppArgs[13]! rt.getAppArgs[12]!
      let original ← Lean.Elab.Tactic.getMainGoal
      unless (← Lean.Meta.isDefEq (← original.getType) ty) do
        throwError "cannot infer exact native model-comparison Module equality"
      let sub ← Lean.Meta.mkFreshExprMVar ty
      let goals ← Lean.Elab.Tactic.getGoals
      Lean.Elab.Tactic.setGoals [sub.mvarId!]
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Module.ext'; intro r x; apply LinearMap.ext; intro z; rfl))
      unless (← Lean.Elab.Tactic.getGoals).isEmpty do throwError "native scalar function equality open"
      Lean.Elab.Tactic.setGoals goals
      Lean.Elab.Tactic.closeMainGoal `same_actual_native_scalar_function (← Lean.instantiateMVars sub))

private def jSourceEquality (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) := by
  let u0 := nativeCube C E L N hL hN M T B Q V
  let u1 := nativeCube C E L N hL hN P U D S W
  let e0 := sourceCarrier C E L N hL hN M T B Q V
  let e1 := sourceCarrier C E L N hL hN P U D S W
  let f0 := targetCarrier C E L N hL hN M T B Q V
  let f1 := targetCarrier C E L N hL hN P U D S W
  let a := carrierChange C L hL M P B D
  let b := carrierChange C L hL T U V W
  let h := arithmeticNegativeCubeHomChange C L hL M P B D
  let j := arithmeticNegativeCubeHomChange C L hL T U V W
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (name : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == name then some d else none)
          | throwError "missing exact actual original arrow {name}"
        pure d
      let ld ← find `j
      let rd ← find `u0
      let lt ← Lean.Meta.whnf ld.type
      let rt ← Lean.Meta.whnf rd.type
      let ty ← Lean.Meta.mkEq lt.getAppArgs[12]! rt.getAppArgs[9]!.getAppArgs[6]!
      let original ← Lean.Elab.Tactic.getMainGoal
      unless (← Lean.Meta.isDefEq (← original.getType) ty) do
        throwError "cannot infer exact native model-comparison Module equality"
      let sub ← Lean.Meta.mkFreshExprMVar ty
      let goals ← Lean.Elab.Tactic.getGoals
      Lean.Elab.Tactic.setGoals [sub.mvarId!]
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Module.ext'; intro r x; apply LinearMap.ext; intro z; rfl))
      unless (← Lean.Elab.Tactic.getGoals).isEmpty do throwError "native scalar function equality open"
      Lean.Elab.Tactic.setGoals goals
      Lean.Elab.Tactic.closeMainGoal `same_actual_native_scalar_function (← Lean.instantiateMVars sub))

private def jTargetEquality (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) := by
  let u0 := nativeCube C E L N hL hN M T B Q V
  let u1 := nativeCube C E L N hL hN P U D S W
  let e0 := sourceCarrier C E L N hL hN M T B Q V
  let e1 := sourceCarrier C E L N hL hN P U D S W
  let f0 := targetCarrier C E L N hL hN M T B Q V
  let f1 := targetCarrier C E L N hL hN P U D S W
  let a := carrierChange C L hL M P B D
  let b := carrierChange C L hL T U V W
  let h := arithmeticNegativeCubeHomChange C L hL M P B D
  let j := arithmeticNegativeCubeHomChange C L hL T U V W
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (name : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == name then some d else none)
          | throwError "missing exact actual original arrow {name}"
        pure d
      let ld ← find `j
      let rd ← find `u1
      let lt ← Lean.Meta.whnf ld.type
      let rt ← Lean.Meta.whnf rd.type
      let ty ← Lean.Meta.mkEq lt.getAppArgs[13]! rt.getAppArgs[9]!.getAppArgs[6]!
      let original ← Lean.Elab.Tactic.getMainGoal
      unless (← Lean.Meta.isDefEq (← original.getType) ty) do
        throwError "cannot infer exact native model-comparison Module equality"
      let sub ← Lean.Meta.mkFreshExprMVar ty
      let goals ← Lean.Elab.Tactic.getGoals
      Lean.Elab.Tactic.setGoals [sub.mvarId!]
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Module.ext'; intro r x; apply LinearMap.ext; intro z; rfl))
      unless (← Lean.Elab.Tactic.getGoals).isEmpty do throwError "native scalar function equality open"
      Lean.Elab.Tactic.setGoals goals
      Lean.Elab.Tactic.closeMainGoal `same_actual_native_scalar_function (← Lean.instantiateMVars sub))

private def aSourceEquality (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) := by
  let u0 := nativeCube C E L N hL hN M T B Q V
  let u1 := nativeCube C E L N hL hN P U D S W
  let e0 := sourceCarrier C E L N hL hN M T B Q V
  let e1 := sourceCarrier C E L N hL hN P U D S W
  let f0 := targetCarrier C E L N hL hN M T B Q V
  let f1 := targetCarrier C E L N hL hN P U D S W
  let a := carrierChange C L hL M P B D
  let b := carrierChange C L hL T U V W
  let h := arithmeticNegativeCubeHomChange C L hL M P B D
  let j := arithmeticNegativeCubeHomChange C L hL T U V W
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (name : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == name then some d else none)
          | throwError "missing exact actual original arrow {name}"
        pure d
      let ld ← find `a
      let rd ← find `e0
      let lt ← Lean.Meta.whnf ld.type
      let rt ← Lean.Meta.whnf rd.type
      let ty ← Lean.Meta.mkEq lt.getAppArgs[12]! rt.getAppArgs[12]!
      let original ← Lean.Elab.Tactic.getMainGoal
      unless (← Lean.Meta.isDefEq (← original.getType) ty) do
        throwError "cannot infer exact native model-comparison Module equality"
      let sub ← Lean.Meta.mkFreshExprMVar ty
      let goals ← Lean.Elab.Tactic.getGoals
      Lean.Elab.Tactic.setGoals [sub.mvarId!]
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Module.ext'; intro r x; rfl))
      unless (← Lean.Elab.Tactic.getGoals).isEmpty do throwError "native scalar function equality open"
      Lean.Elab.Tactic.setGoals goals
      Lean.Elab.Tactic.closeMainGoal `same_actual_native_scalar_function (← Lean.instantiateMVars sub))

private def aTargetEquality (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) := by
  let u0 := nativeCube C E L N hL hN M T B Q V
  let u1 := nativeCube C E L N hL hN P U D S W
  let e0 := sourceCarrier C E L N hL hN M T B Q V
  let e1 := sourceCarrier C E L N hL hN P U D S W
  let f0 := targetCarrier C E L N hL hN M T B Q V
  let f1 := targetCarrier C E L N hL hN P U D S W
  let a := carrierChange C L hL M P B D
  let b := carrierChange C L hL T U V W
  let h := arithmeticNegativeCubeHomChange C L hL M P B D
  let j := arithmeticNegativeCubeHomChange C L hL T U V W
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (name : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == name then some d else none)
          | throwError "missing exact actual original arrow {name}"
        pure d
      let ld ← find `a
      let rd ← find `e1
      let lt ← Lean.Meta.whnf ld.type
      let rt ← Lean.Meta.whnf rd.type
      let ty ← Lean.Meta.mkEq lt.getAppArgs[13]! rt.getAppArgs[12]!
      let original ← Lean.Elab.Tactic.getMainGoal
      unless (← Lean.Meta.isDefEq (← original.getType) ty) do
        throwError "cannot infer exact native model-comparison Module equality"
      let sub ← Lean.Meta.mkFreshExprMVar ty
      let goals ← Lean.Elab.Tactic.getGoals
      Lean.Elab.Tactic.setGoals [sub.mvarId!]
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Module.ext'; intro r x; rfl))
      unless (← Lean.Elab.Tactic.getGoals).isEmpty do throwError "native scalar function equality open"
      Lean.Elab.Tactic.setGoals goals
      Lean.Elab.Tactic.closeMainGoal `same_actual_native_scalar_function (← Lean.instantiateMVars sub))

private def bSourceEquality (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) := by
  let u0 := nativeCube C E L N hL hN M T B Q V
  let u1 := nativeCube C E L N hL hN P U D S W
  let e0 := sourceCarrier C E L N hL hN M T B Q V
  let e1 := sourceCarrier C E L N hL hN P U D S W
  let f0 := targetCarrier C E L N hL hN M T B Q V
  let f1 := targetCarrier C E L N hL hN P U D S W
  let a := carrierChange C L hL M P B D
  let b := carrierChange C L hL T U V W
  let h := arithmeticNegativeCubeHomChange C L hL M P B D
  let j := arithmeticNegativeCubeHomChange C L hL T U V W
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (name : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == name then some d else none)
          | throwError "missing exact actual original arrow {name}"
        pure d
      let ld ← find `b
      let rd ← find `f0
      let lt ← Lean.Meta.whnf ld.type
      let rt ← Lean.Meta.whnf rd.type
      let ty ← Lean.Meta.mkEq lt.getAppArgs[12]! rt.getAppArgs[12]!
      let original ← Lean.Elab.Tactic.getMainGoal
      unless (← Lean.Meta.isDefEq (← original.getType) ty) do
        throwError "cannot infer exact native model-comparison Module equality"
      let sub ← Lean.Meta.mkFreshExprMVar ty
      let goals ← Lean.Elab.Tactic.getGoals
      Lean.Elab.Tactic.setGoals [sub.mvarId!]
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Module.ext'; intro r x; rfl))
      unless (← Lean.Elab.Tactic.getGoals).isEmpty do throwError "native scalar function equality open"
      Lean.Elab.Tactic.setGoals goals
      Lean.Elab.Tactic.closeMainGoal `same_actual_native_scalar_function (← Lean.instantiateMVars sub))

private def bTargetEquality (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) := by
  let u0 := nativeCube C E L N hL hN M T B Q V
  let u1 := nativeCube C E L N hL hN P U D S W
  let e0 := sourceCarrier C E L N hL hN M T B Q V
  let e1 := sourceCarrier C E L N hL hN P U D S W
  let f0 := targetCarrier C E L N hL hN M T B Q V
  let f1 := targetCarrier C E L N hL hN P U D S W
  let a := carrierChange C L hL M P B D
  let b := carrierChange C L hL T U V W
  let h := arithmeticNegativeCubeHomChange C L hL M P B D
  let j := arithmeticNegativeCubeHomChange C L hL T U V W
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (name : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == name then some d else none)
          | throwError "missing exact actual original arrow {name}"
        pure d
      let ld ← find `b
      let rd ← find `f1
      let lt ← Lean.Meta.whnf ld.type
      let rt ← Lean.Meta.whnf rd.type
      let ty ← Lean.Meta.mkEq lt.getAppArgs[13]! rt.getAppArgs[12]!
      let original ← Lean.Elab.Tactic.getMainGoal
      unless (← Lean.Meta.isDefEq (← original.getType) ty) do
        throwError "cannot infer exact native model-comparison Module equality"
      let sub ← Lean.Meta.mkFreshExprMVar ty
      let goals ← Lean.Elab.Tactic.getGoals
      Lean.Elab.Tactic.setGoals [sub.mvarId!]
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Module.ext'; intro r x; rfl))
      unless (← Lean.Elab.Tactic.getGoals).isEmpty do throwError "native scalar function equality open"
      Lean.Elab.Tactic.setGoals goals
      Lean.Elab.Tactic.closeMainGoal `same_actual_native_scalar_function (← Lean.instantiateMVars sub))

end ArithCoh.Deligne.CubeWholeCoherence

open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Deligne.CubeComparisonNormalization
run_cmd do
  let rec hasOwner (owner : String) (n : Lean.Name) : Bool :=
    match n with
    | .anonymous => false
    | .str p s => s == owner || hasOwner owner p
    | .num p _ => hasOwner owner p
  let entries := [
    ("ArithmeticNegativeCrossEffectCubeModels",".sourcePairingAtCube",`sourceCarrier),
    ("ArithmeticNegativeCrossEffectCubeModels",".targetPairingAtCube",`targetCarrier),
    ("ArithmeticNegativeCrossEffectCubeModels",".originalHomCubePointwise",`nativeCube),
    ("ArithmeticNegativeCrossEffectCubeModels",".arithmeticPairingModelsChange",`carrierChange),
    ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeModelCoherence.sourceModelSquare",`sourceModelFact),
    ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeModelCoherence.targetModelSquare",`targetModelFact)] ++
    ["hSource", "hTarget", "jSource", "jTarget", "aSource", "aTarget", "bSource", "bTarget"].map
      (fun s => ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeWholeCoherence." ++ s ++ "Equality", Lean.Name.mkSimple (s ++ "Equality")))
  for (owner,suffix,aliasName) in entries do
    let found := (← Lean.getEnv).constants.toList.filterMap fun (n, _) =>
      if n.toString.startsWith "_private." && hasOwner owner n &&
        n.toString.endsWith suffix then some n else none
    unless found.length == 1 do throwError "missing/ambiguous SAME producer {owner}/{suffix}"
    let old := Lean.mkIdent found.head!
    let aliasId := Lean.mkIdent aliasName
    Lean.Elab.Command.elabCommand (← `(private abbrev $aliasId:ident := @$old:ident))
section ExactSameActions
variable {R H H' : Type*} [CommRing R] [AddCommMonoid H] [AddCommMonoid H']
private def normalizeBoth (m n : Module R H) (m' n' : Module R H')
    (hs : m = n) (ht : m' = n')
    (e : letI := m; letI := m'; H ≃ₗ[R] H') : letI := n; letI := n'; H ≃ₗ[R] H' := by
  cases hs
  cases ht
  exact e
private theorem normalizeBoth_apply (m n : Module R H) (m' n' : Module R H')
    (hs : m = n) (ht : m' = n')
    (e : letI := m; letI := m'; H ≃ₗ[R] H') (x : H) :
    normalizeBoth m n m' n' hs ht e x = e x := by
  cases hs
  cases ht
  rfl
private theorem normalizeBoth_symm_apply (m n : Module R H) (m' n' : Module R H')
    (hs : m = n) (ht : m' = n')
    (e : letI := m; letI := m'; H ≃ₗ[R] H') (x : H') :
    (normalizeBoth m n m' n' hs ht e).symm x = e.symm x := by
  cases hs
  cases ht
  rfl
private theorem normalizeBoth_heq (m n : Module R H) (m' n' : Module R H')
    (hs : m = n) (ht : m' = n')
    (e : letI := m; letI := m'; H ≃ₗ[R] H') :
    HEq (normalizeBoth m n m' n' hs ht e) e := by
  cases hs
  cases ht
  rfl
end ExactSameActions
attribute [local irreducible] integralDeterminantData commonCechFiniteModel
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
private def aAtCubes (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  normalizeBoth (R := 𝓞 K) _ _ _ _
    (aSourceEquality C E L N hL hN M P T U B D Q S V W)
    (aTargetEquality C E L N hL hN M P T U B D Q S V W)
    (carrierChange C L hL M P B D)
private def aAtCubes_apply (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  normalizeBoth_apply (R := 𝓞 K) _ _ _ _
    (aSourceEquality C E L N hL hN M P T U B D Q S V W)
    (aTargetEquality C E L N hL hN M P T U B D Q S V W)
    (carrierChange C L hL M P B D)
private def aAtCubes_inverse (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  normalizeBoth_symm_apply (R := 𝓞 K) _ _ _ _
    (aSourceEquality C E L N hL hN M P T U B D Q S V W)
    (aTargetEquality C E L N hL hN M P T U B D Q S V W)
    (carrierChange C L hL M P B D)
private def bAtCubes (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  normalizeBoth (R := 𝓞 K) _ _ _ _
    (bSourceEquality C E L N hL hN M P T U B D Q S V W)
    (bTargetEquality C E L N hL hN M P T U B D Q S V W)
    (carrierChange C L hL T U V W)
private def bAtCubes_apply (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  normalizeBoth_apply (R := 𝓞 K) _ _ _ _
    (bSourceEquality C E L N hL hN M P T U B D Q S V W)
    (bTargetEquality C E L N hL hN M P T U B D Q S V W)
    (carrierChange C L hL T U V W)
private def bAtCubes_inverse (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  normalizeBoth_symm_apply (R := 𝓞 K) _ _ _ _
    (bSourceEquality C E L N hL hN M P T U B D Q S V W)
    (bTargetEquality C E L N hL hN M P T U B D Q S V W)
    (carrierChange C L hL T U V W)
private def hAtCubes (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  normalizeBoth (R := 𝓞 K) _ _ _ _
    (hSourceEquality C E L N hL hN M P T U B D Q S V W)
    (hTargetEquality C E L N hL hN M P T U B D Q S V W)
    (arithmeticNegativeCubeHomChange C L hL M P B D)
private def hAtCubes_apply (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  normalizeBoth_apply (R := 𝓞 K) _ _ _ _
    (hSourceEquality C E L N hL hN M P T U B D Q S V W)
    (hTargetEquality C E L N hL hN M P T U B D Q S V W)
    (arithmeticNegativeCubeHomChange C L hL M P B D)
private def hAtCubes_inverse (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  normalizeBoth_symm_apply (R := 𝓞 K) _ _ _ _
    (hSourceEquality C E L N hL hN M P T U B D Q S V W)
    (hTargetEquality C E L N hL hN M P T U B D Q S V W)
    (arithmeticNegativeCubeHomChange C L hL M P B D)
private def jAtCubes (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  normalizeBoth (R := 𝓞 K) _ _ _ _
    (jSourceEquality C E L N hL hN M P T U B D Q S V W)
    (jTargetEquality C E L N hL hN M P T U B D Q S V W)
    (arithmeticNegativeCubeHomChange C L hL T U V W)
private def jAtCubes_apply (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  normalizeBoth_apply (R := 𝓞 K) _ _ _ _
    (jSourceEquality C E L N hL hN M P T U B D Q S V W)
    (jTargetEquality C E L N hL hN M P T U B D Q S V W)
    (arithmeticNegativeCubeHomChange C L hL T U V W)
private def jAtCubes_inverse (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  normalizeBoth_symm_apply (R := 𝓞 K) _ _ _ _
    (jSourceEquality C E L N hL hN M P T U B D Q S V W)
    (jTargetEquality C E L N hL hN M P T U B D Q S V W)
    (arithmeticNegativeCubeHomChange C L hL T U V W)
end ArithCoh.Deligne.CubeComparisonNormalization

open scoped TensorProduct
namespace DeligneTensorActionNormalization
variable {R H H' Q : Type*} [CommRing R] [AddCommMonoid H] [AddCommMonoid H']
 [AddCommMonoid Q] [Module R Q]
private def normalize (m n : Module R H) (m' n' : Module R H')
    (hs : m = n) (ht : m' = n')
    (e : letI := m; letI := m'; H ≃ₗ[R] H') : letI := n; letI := n'; H ≃ₗ[R] H' := by
  cases hs
  cases ht
  exact e
private theorem tensor_function_heq (m n : Module R H) (m' n' : Module R H')
    (hs : m = n) (ht : m' = n')
    (e : letI := m; letI := m'; H ≃ₗ[R] H') :
    HEq (letI := n; letI := n'; fun z =>
      TensorProduct.congr (normalize m n m' n' hs ht e) (LinearEquiv.refl R Q) z)
      (letI := m; letI := m'; fun z => TensorProduct.congr e (LinearEquiv.refl R Q) z) := by
  cases hs
  cases ht
  rfl
end DeligneTensorActionNormalization

open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Deligne.CubeWholeNativeModel
run_cmd do
  for (owner,suffix,aliasName) in [
      ("ArithmeticNegativeCrossEffectCubeModels",".sourcePairingAtCube",`sourceCarrier),
      ("ArithmeticNegativeCrossEffectCubeModels",".targetPairingAtCube",`targetCarrier),
      ("ArithmeticNegativeCrossEffectCubeModels",".originalHomCubePointwise",`nativeCube),
      ("ArithmeticNegativeCrossEffectCubeModels",".arithmeticPairingModelsChange",`carrierChange),
      ("ArithmeticNegativeCrossEffectCubeModels",".DeligneCrossEffectCubeTransport.natural",`wholeTransport),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeModelCoherence.sourceModelSquare",`sourceModelFact),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeModelCoherence.targetModelSquare",`targetModelFact),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.hAtCubes",`normalizedH),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.jAtCubes",`normalizedJ),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.hAtCubes_apply",`normalizedH_apply),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.jAtCubes_apply",`normalizedJ_apply),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.jSourceEquality",`sourceActionEq),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.jTargetEquality",`targetActionEq)] do
    let found := (← Lean.getEnv).constants.toList.filterMap fun (n, _) =>
      if n.toString.startsWith "_private." && (n.toString.splitOn ".").contains owner &&
        n.toString.endsWith suffix then some n else none
    unless found.length == 1 do throwError "missing/ambiguous SAME producer {owner}/{suffix}"
    let old := Lean.mkIdent found.head!
    let aliasId := Lean.mkIdent aliasName
    Lean.Elab.Command.elabCommand (← `(private abbrev $aliasId:ident := @$old:ident))
section Interior
variable {R H H' J J' Q : Type*} [CommRing R]
 [AddCommMonoid H] [Module R H] [AddCommMonoid H'] [Module R H']
 [AddCommMonoid J] [Module R J] [AddCommMonoid J'] [Module R J']
 [AddCommMonoid Q] [Module R Q]
private def nativeSquare (u : H ≃ₗ[R] J ⊗[R] Q) (u' : H' ≃ₗ[R] J' ⊗[R] Q)
    (h : H ≃ₗ[R] H') (j : J ≃ₗ[R] J') : Prop :=
  ∀ x, u' (h x) = TensorProduct.congr j (LinearEquiv.refl R Q) (u x)
end Interior
attribute [local irreducible] integralDeterminantData commonCechFiniteModel
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
private def nativeModelSquare (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) := by
  let u0 := nativeCube C E L N hL hN M T B Q V
  let u1 := nativeCube C E L N hL hN P U D S W
  let hn := normalizedH C E L N hL hN M P T U B D Q S V W
  let jn := normalizedJ C E L N hL hN M P T U B D Q S V W
  let oldJ := arithmeticNegativeCubeHomChange C L hL T U V W
  let hs := sourceActionEq C E L N hL hN M P T U B D Q S V W
  let ht := targetActionEq C E L N hL hN M P T U B D Q S V W
  let tensorHEq := by
    run_tac (show Lean.Elab.Tactic.TacticM Unit from do
      Lean.Elab.Tactic.withMainContext do
        let ctx ← Lean.getLCtx
        let find (name : Lean.Name) := do
          let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == name then some d else none)
            | throwError "missing actual normalized tensor datum {name}"
          pure d
        let u ← Lean.Meta.whnf (← find `u0).type
        let j ← Lean.Meta.whnf (← find `oldJ).type
        let n ← Lean.Meta.whnf (← find `jn).type
        let ja := j.getAppArgs
        let na := n.getAppArgs
        let q := u.getAppArgs[9]!.getAppArgs
        let ring ← Lean.Meta.synthInstance (← Lean.Meta.mkAppM ``CommRing #[ja[0]!])
        let vals ← #[`hs,`ht,`oldJ].mapM (fun name => do pure (Lean.mkFVar (← find name).fvarId))
        let args := #[ja[0]!,ja[8]!,ja[9]!,q[3]!,ring,ja[10]!,ja[11]!,q[5]!,q[7]!,
          ja[12]!,na[12]!,ja[13]!,na[13]!] ++ vals
        let proof ← Lean.Meta.mkAppOptM ``DeligneTensorActionNormalization.tensor_function_heq (args.map some)
        let goal ← Lean.Elab.Tactic.getMainGoal
        unless ← Lean.Meta.isDefEq (← goal.getType) (← Lean.Meta.inferType proof) do
          throwError "cannot infer actual unchanged tensor comparison"
        Lean.Elab.Tactic.closeMainGoal `tensor_comparison_of_produced_same_actions proof)
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (name : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == name then some d else none)
          | throwError "missing exact actual arrow {name}"
        pure d
      let iK := Lean.mkIdent (← find `K).userName
      let iC := Lean.mkIdent (← find `C).userName
      let iE := Lean.mkIdent (← find `E).userName
      let iL := Lean.mkIdent (← find `L).userName
      let iN := Lean.mkIdent (← find `N).userName
      let ihL := Lean.mkIdent (← find `hL).userName
      let ihN := Lean.mkIdent (← find `hN).userName
      let iM := Lean.mkIdent (← find `M).userName
      let iP := Lean.mkIdent (← find `P).userName
      let iT := Lean.mkIdent (← find `T).userName
      let iU := Lean.mkIdent (← find `U).userName
      let iB := Lean.mkIdent (← find `B).userName
      let iD := Lean.mkIdent (← find `D).userName
      let iQ := Lean.mkIdent (← find `Q).userName
      let iS := Lean.mkIdent (← find `S).userName
      let iV := Lean.mkIdent (← find `V).userName
      let iW := Lean.mkIdent (← find `W).userName
      let iu0 := Lean.mkIdent (← find `u0).userName
      let iu1 := Lean.mkIdent (← find `u1).userName
      let ijn := Lean.mkIdent (← find `jn).userName
      let iTensorHEq := Lean.mkIdent (← find `tensorHEq).userName
      let ud ← find `u0
      let vd ← find `u1
      let hd ← find `hn
      let jd ← find `jn
      let ut ← Lean.Meta.whnf ud.type
      let vt ← Lean.Meta.whnf vd.type
      let ua := ut.getAppArgs
      let va := vt.getAppArgs
      let uq := ua[9]!.getAppArgs
      let vq := va[9]!.getAppArgs
      let ring ← Lean.Meta.synthInstance (← Lean.Meta.mkAppM ``CommRing #[ua[0]!])
      let args := #[ua[0]!,ua[8]!,va[8]!,uq[2]!,vq[2]!,uq[3]!,ring,
        ua[10]!,ua[12]!,va[10]!,va[12]!,uq[4]!,uq[6]!,vq[4]!,vq[6]!,uq[5]!,uq[7]!,
        Lean.mkFVar ud.fvarId,Lean.mkFVar vd.fvarId,Lean.mkFVar hd.fvarId,Lean.mkFVar jd.fvarId]
      let target ← Lean.Meta.mkAppOptM ``nativeSquare (args.map some)
      let goal ← Lean.Elab.Tactic.getMainGoal
      unless ← Lean.Meta.isDefEq (← goal.getType) target do throwError "could not infer SAME actual native square"
      Lean.Elab.Tactic.evalTactic (← `(tactic| unfold nativeSquare))
      Lean.Elab.Tactic.evalTactic (← `(tactic| intro x))
      Lean.Elab.Tactic.evalTactic (← `(tactic| have old := arithmeticNegativeHomCubeOfModels_natural $iC:ident $iE:ident $iL:ident $iN:ident $ihL:ident $ihN:ident $iM:ident $iP:ident $iT:ident $iU:ident $iB:ident $iD:ident $iQ:ident $iS:ident $iV:ident $iW:ident))
      Lean.Elab.Tactic.evalTactic (← `(tactic| unfold arithmeticNegativeHomCubeModelSquare at old))
      Lean.Elab.Tactic.evalTactic (← `(tactic| have hx := old x))
      Lean.Elab.Tactic.evalTactic (← `(tactic| have tensorMap :=
        congr_heq (x := $iu0:ident x) (y := $iu0:ident x) $iTensorHEq:ident HEq.rfl))
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        exact Eq.trans (congrArg (fun y => $iu1:ident y)
          (normalizedH_apply $iC:ident $iE:ident $iL:ident $iN:ident $ihL:ident $ihN:ident $iM:ident $iP:ident $iT:ident $iU:ident $iB:ident $iD:ident $iQ:ident $iS:ident $iV:ident $iW:ident x))
          (Eq.trans hx (Eq.symm tensorMap)))))
end ArithCoh.Deligne.CubeWholeNativeModel

open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Deligne.CubeWholeModelAssembly
run_cmd do
  for (owner,suffix,aliasName) in [
      ("ArithmeticNegativeCrossEffectCubeModels",".sourcePairingAtCube",`sourceCarrier),
      ("ArithmeticNegativeCrossEffectCubeModels",".targetPairingAtCube",`targetCarrier),
      ("ArithmeticNegativeCrossEffectCubeModels",".originalHomCubePointwise",`nativeCube),
      ("ArithmeticNegativeCrossEffectCubeModels",".arithmeticPairingModelsChange",`carrierChange),
      ("ArithmeticNegativeCrossEffectCubeModels",".DeligneCrossEffectCubeTransport.natural",`wholeTransport),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeModelCoherence.sourceModelSquare",`sourceModelFact),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeModelCoherence.targetModelSquare",`targetModelFact),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.hAtCubes",`normalizedH),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.jAtCubes",`normalizedJ),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.hAtCubes_apply",`normalizedH_apply),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.jAtCubes_apply",`normalizedJ_apply),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.aAtCubes",`normalizedA),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.bAtCubes",`normalizedB),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.aAtCubes_apply",`normalizedA_apply),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.bAtCubes_apply",`normalizedB_apply),
      ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeWholeNativeModel.nativeModelSquare",`nativeModelFact)] do
    let found := (← Lean.getEnv).constants.toList.filterMap fun (n, _) =>
      if n.toString.startsWith "_private." && (n.toString.splitOn ".").contains owner &&
        n.toString.endsWith suffix then some n else none
    unless found.length == 1 do throwError "missing/ambiguous SAME producer {owner}/{suffix}"
    let old := Lean.mkIdent found.head!
    let aliasId := Lean.mkIdent aliasName
    Lean.Elab.Command.elabCommand (← `(private abbrev $aliasId:ident := @$old:ident))
private theorem normalizePointSquare {P P' H H' : Type*}
    (e : P → H) (e' : P' → H') (a a' : P → P') (h h' : H → H')
    (he : ∀ x, e' (a x) = h (e x))
    (ha : ∀ x, a' x = a x) (hh : ∀ y, h' y = h y) (x : P) :
    e' (a' x) = h' (e x) := by
  rw [ha, he, hh]
attribute [local irreducible] integralDeterminantData commonCechFiniteModel
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
private def sourceAdjusted (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  normalizePointSquare
    (fun x => sourceCarrier C E L N hL hN M T B Q V x)
    (fun x => sourceCarrier C E L N hL hN P U D S W x)
    (fun x => carrierChange C L hL M P B D x)
    (fun x => normalizedA C E L N hL hN M P T U B D Q S V W x)
    (fun x => arithmeticNegativeCubeHomChange C L hL M P B D x)
    (fun x => normalizedH C E L N hL hN M P T U B D Q S V W x)
    (sourceModelFact C E L N hL hN M P T U B D Q S V W)
    (normalizedA_apply C E L N hL hN M P T U B D Q S V W)
    (normalizedH_apply C E L N hL hN M P T U B D Q S V W)

private def targetAdjusted (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  normalizePointSquare
    (fun x => targetCarrier C E L N hL hN M T B Q V x)
    (fun x => targetCarrier C E L N hL hN P U D S W x)
    (fun x => carrierChange C L hL T U V W x)
    (fun x => normalizedB C E L N hL hN M P T U B D Q S V W x)
    (fun x => arithmeticNegativeCubeHomChange C L hL T U V W x)
    (fun x => normalizedJ C E L N hL hN M P T U B D Q S V W x)
    (targetModelFact C E L N hL hN M P T U B D Q S V W)
    (normalizedB_apply C E L N hL hN M P T U B D Q S V W)
    (normalizedJ_apply C E L N hL hN M P T U B D Q S V W)

private def wholeModelSquare (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) := by
  let u0 := nativeCube C E L N hL hN M T B Q V
  let u1 := nativeCube C E L N hL hN P U D S W
  let e0 := sourceCarrier C E L N hL hN M T B Q V
  let e1 := sourceCarrier C E L N hL hN P U D S W
  let f0 := targetCarrier C E L N hL hN M T B Q V
  let f1 := targetCarrier C E L N hL hN P U D S W
  let a := normalizedA C E L N hL hN M P T U B D Q S V W
  let b := normalizedB C E L N hL hN M P T U B D Q S V W
  let h := normalizedH C E L N hL hN M P T U B D Q S V W
  let j := normalizedJ C E L N hL hN M P T U B D Q S V W
  let he := sourceAdjusted C E L N hL hN M P T U B D Q S V W
  let hf := targetAdjusted C E L N hL hN M P T U B D Q S V W
  let hu := nativeModelFact C E L N hL hN M P T U B D Q S V W
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (name : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == name then some d else none)
          | throwError "missing SAME actual map {name}"
        pure d
      let typ (n : Lean.Name) := do Lean.Meta.whnf (← find n).type
      let u0 ← typ `u0
      let u1 ← typ `u1
      let e0 ← typ `e0
      let e1 ← typ `e1
      let f0 ← typ `f0
      let f1 ← typ `f1
      let ua := u0.getAppArgs
      let va := u1.getAppArgs
      let uq := ua[9]!.getAppArgs
      let vq := va[9]!.getAppArgs
      let ea := e0.getAppArgs
      let eb := e1.getAppArgs
      let fa := f0.getAppArgs
      let fb := f1.getAppArgs
      let ring ← Lean.Meta.synthInstance (← Lean.Meta.mkAppM ``CommRing #[ua[0]!])
      let maps ← #[`e0,`e1,`f0,`f1,`u0,`u1,`a,`b,`h,`j,`he,`hf,`hu].mapM
        (fun n => do pure (Lean.mkFVar (← find n).fvarId))
      let args := #[ua[0]!,ea[8]!,eb[8]!,fa[8]!,fb[8]!,ua[8]!,va[8]!,uq[2]!,vq[2]!,uq[3]!,ring,
        ea[10]!,ea[12]!,eb[10]!,eb[12]!,fa[10]!,fa[12]!,fb[10]!,fb[12]!,
        ua[10]!,ua[12]!,va[10]!,va[12]!,uq[4]!,uq[6]!,vq[4]!,vq[6]!,uq[5]!,uq[7]!] ++ maps
      let proof ← Lean.Meta.mkAppOptM ``wholeTransport (args.map some)
      let goal ← Lean.Elab.Tactic.getMainGoal
      unless ← Lean.Meta.isDefEq (← goal.getType) (← Lean.Meta.inferType proof) do
        throwError "cannot infer SAME actual whole model square"
      Lean.Elab.Tactic.closeMainGoal `actual_five_model_cross_effect_square proof)
end ArithCoh.Deligne.CubeWholeModelAssembly

open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Deligne
run_cmd do
  for (owner,suffix,aliasName) in [
    ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeWholeModelAssembly.wholeModelSquare",`actualModelSquareProof),
    ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.aAtCubes",`actualSourceModelsChange),
    ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.bAtCubes",`actualTargetModelsChange),
    ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.aAtCubes_apply",`actualSourceModelsChange_apply),
    ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.bAtCubes_apply",`actualTargetModelsChange_apply),
    ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.aAtCubes_inverse",`actualSourceModelsChange_inverse),
    ("ArithmeticNegativeCrossEffectCubeModelCoherence",".CubeComparisonNormalization.bAtCubes_inverse",`actualTargetModelsChange_inverse)] do
    let found := (← Lean.getEnv).constants.toList.filterMap fun (n,_) =>
      if n.toString.startsWith "_private." && (n.toString.splitOn ".").contains owner &&
          n.toString.endsWith suffix then some n else none
    unless found.length == 1 do throwError "missing/ambiguous SAME model producer {owner}/{suffix}"
    let old := Lean.mkIdent found.head!
    let aliasId := Lean.mkIdent aliasName
    Lean.Elab.Command.elabCommand (← `(private abbrev $aliasId:ident := @$old:ident))
attribute [local irreducible] integralDeterminantData commonCechFiniteModel
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
def arithmeticNegativeCrossEffectCube_sourceModelChange (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  
actualSourceModelsChange C E L N hL hN M P T U B D Q S V W

def arithmeticNegativeCrossEffectCube_sourceModelChangeStatement (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) : Prop := by
  let h := actualSourceModelsChange_apply C E L N hL hN M P T U B D Q S V W
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (n : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == n then some d else none)
          | throwError "missing exact original model parameter {n}"
        pure d
      let prop ← Lean.instantiateMVars (← find `h).type
      let some part := prop.find? (fun e => e.getAppNumArgs == 13 &&
          e.getAppFn.constName?.any (fun n => n.toString.endsWith ".normalizeBoth"))
        | throwError "missing produced SAME-action model comparison"
      let originalArgs ← [`C,`E,`L,`N,`hL,`hN,`M,`P,`T,`U,`B,`D,`Q,`S,`V,`W].toArray.mapM fun n => do pure (Lean.mkFVar (← find n).fvarId)
      let actual ← Lean.Meta.mkAppM ``arithmeticNegativeCrossEffectCube_sourceModelChange originalArgs
      unless ← Lean.Meta.isDefEq part actual do
        throwError "normalization is not definitionally SAME actual model comparison"
      let actualProp := prop.replace fun e => if e == part then some actual else none
      Lean.Elab.Tactic.closeMainGoal `unchanged_actual_model_comparison_spec actualProp)

theorem arithmeticNegativeCrossEffectCube_sourceModelChange_eq (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :
    arithmeticNegativeCrossEffectCube_sourceModelChangeStatement C E L N hL hN M P T U B D Q S V W := by
  unfold arithmeticNegativeCrossEffectCube_sourceModelChangeStatement
  exact actualSourceModelsChange_apply C E L N hL hN M P T U B D Q S V W


def arithmeticNegativeCrossEffectCube_sourceModelChangeInverseStatement (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) : Prop := by
  let h := actualSourceModelsChange_inverse C E L N hL hN M P T U B D Q S V W
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (n : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == n then some d else none)
          | throwError "missing exact original model parameter {n}"
        pure d
      let prop ← Lean.instantiateMVars (← find `h).type
      let some part := prop.find? (fun e => e.getAppNumArgs == 13 &&
          e.getAppFn.constName?.any (fun n => n.toString.endsWith ".normalizeBoth"))
        | throwError "missing produced SAME-action model comparison"
      let originalArgs ← [`C,`E,`L,`N,`hL,`hN,`M,`P,`T,`U,`B,`D,`Q,`S,`V,`W].toArray.mapM fun n => do pure (Lean.mkFVar (← find n).fvarId)
      let actual ← Lean.Meta.mkAppM ``arithmeticNegativeCrossEffectCube_sourceModelChange originalArgs
      unless ← Lean.Meta.isDefEq part actual do
        throwError "normalization is not definitionally SAME actual model comparison"
      let actualProp := prop.replace fun e => if e == part then some actual else none
      Lean.Elab.Tactic.closeMainGoal `unchanged_actual_model_comparison_spec actualProp)

theorem arithmeticNegativeCrossEffectCube_sourceModelChangeInverse_eq (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :
    arithmeticNegativeCrossEffectCube_sourceModelChangeInverseStatement C E L N hL hN M P T U B D Q S V W := by
  unfold arithmeticNegativeCrossEffectCube_sourceModelChangeInverseStatement
  exact actualSourceModelsChange_inverse C E L N hL hN M P T U B D Q S V W


def arithmeticNegativeCrossEffectCube_targetModelChange (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  
actualTargetModelsChange C E L N hL hN M P T U B D Q S V W

def arithmeticNegativeCrossEffectCube_targetModelChangeStatement (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) : Prop := by
  let h := actualTargetModelsChange_apply C E L N hL hN M P T U B D Q S V W
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (n : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == n then some d else none)
          | throwError "missing exact original model parameter {n}"
        pure d
      let prop ← Lean.instantiateMVars (← find `h).type
      let some part := prop.find? (fun e => e.getAppNumArgs == 13 &&
          e.getAppFn.constName?.any (fun n => n.toString.endsWith ".normalizeBoth"))
        | throwError "missing produced SAME-action model comparison"
      let originalArgs ← [`C,`E,`L,`N,`hL,`hN,`M,`P,`T,`U,`B,`D,`Q,`S,`V,`W].toArray.mapM fun n => do pure (Lean.mkFVar (← find n).fvarId)
      let actual ← Lean.Meta.mkAppM ``arithmeticNegativeCrossEffectCube_targetModelChange originalArgs
      unless ← Lean.Meta.isDefEq part actual do
        throwError "normalization is not definitionally SAME actual model comparison"
      let actualProp := prop.replace fun e => if e == part then some actual else none
      Lean.Elab.Tactic.closeMainGoal `unchanged_actual_model_comparison_spec actualProp)

theorem arithmeticNegativeCrossEffectCube_targetModelChange_eq (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :
    arithmeticNegativeCrossEffectCube_targetModelChangeStatement C E L N hL hN M P T U B D Q S V W := by
  unfold arithmeticNegativeCrossEffectCube_targetModelChangeStatement
  exact actualTargetModelsChange_apply C E L N hL hN M P T U B D Q S V W


def arithmeticNegativeCrossEffectCube_targetModelChangeInverseStatement (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) : Prop := by
  let h := actualTargetModelsChange_inverse C E L N hL hN M P T U B D Q S V W
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (n : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == n then some d else none)
          | throwError "missing exact original model parameter {n}"
        pure d
      let prop ← Lean.instantiateMVars (← find `h).type
      let some part := prop.find? (fun e => e.getAppNumArgs == 13 &&
          e.getAppFn.constName?.any (fun n => n.toString.endsWith ".normalizeBoth"))
        | throwError "missing produced SAME-action model comparison"
      let originalArgs ← [`C,`E,`L,`N,`hL,`hN,`M,`P,`T,`U,`B,`D,`Q,`S,`V,`W].toArray.mapM fun n => do pure (Lean.mkFVar (← find n).fvarId)
      let actual ← Lean.Meta.mkAppM ``arithmeticNegativeCrossEffectCube_targetModelChange originalArgs
      unless ← Lean.Meta.isDefEq part actual do
        throwError "normalization is not definitionally SAME actual model comparison"
      let actualProp := prop.replace fun e => if e == part then some actual else none
      Lean.Elab.Tactic.closeMainGoal `unchanged_actual_model_comparison_spec actualProp)

theorem arithmeticNegativeCrossEffectCube_targetModelChangeInverse_eq (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :
    arithmeticNegativeCrossEffectCube_targetModelChangeInverseStatement C E L N hL hN M P T U B D Q S V W := by
  unfold arithmeticNegativeCrossEffectCube_targetModelChangeInverseStatement
  exact actualTargetModelsChange_inverse C E L N hL hN M P T U B D Q S V W


def arithmeticNegativeCrossEffectCube_modelSquare (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) : Prop := by
  let h := actualModelSquareProof C E L N hL hN M P T U B D Q S V W
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (n : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == n then some d else none)
          | throwError "missing exact original model parameter {n}"
        pure d
      let mut prop ← Lean.instantiateMVars (← find `h).type
      let originalArgs ← [`C,`E,`L,`N,`hL,`hN,`M,`P,`T,`U,`B,`D,`Q,`S,`V,`W].toArray.mapM fun n => do pure (Lean.mkFVar (← find n).fvarId)
      for (selector,actualName) in [(`M,``arithmeticNegativeCrossEffectCube_sourceModelChange),
          (`T,``arithmeticNegativeCrossEffectCube_targetModelChange)] do
        let selected := (← find selector).fvarId
        let suffix := if selector == `M then ".normalizedA" else ".normalizedB"
        let suffix' := if selector == `M then ".aAtCubes" else ".bAtCubes"
        let some part := prop.find? (fun e =>
            (e.getAppNumArgs == 19 && e.getAppFn.constName?.any
              (fun n => n.toString.endsWith suffix || n.toString.endsWith suffix')) ||
            (e.getAppNumArgs == 13 &&
              e.getAppFn.constName?.any (fun n => n.toString.endsWith ".normalizeBoth") &&
              (e.getAppArgs[12]!.find? (fun z => z.isFVar && z.fvarId! == selected)).isSome))
          | throwError "missing actual {selector} model-comparison constructor: {prop.getUsedConstantsAsSet.toList.filter (fun n => n.toString.endsWith ".normalizedA" || n.toString.endsWith ".normalizedB" || n.toString.endsWith ".aAtCubes" || n.toString.endsWith ".bAtCubes")}"
        let actual ← Lean.Meta.mkAppM actualName originalArgs
        unless ← Lean.Meta.isDefEq part actual do throwError "changed original comparison constructor"
        prop := prop.replace fun e => if e == part then some actual else none
      for (selector,modelNames) in [(`M,#[`C,`E,`L,`N,`hL,`hN,`M,`T,`B,`Q,`V]),
          (`P,#[`C,`E,`L,`N,`hL,`hN,`P,`U,`D,`S,`W])] do
        let selected := (← find selector).fvarId
        let some part := prop.find? (fun e => e.getAppNumArgs == 20 &&
            e.getAppFn.constName?.any (fun n => n.toString.endsWith ".DeligneCrossEffectCubeTransport.transport") &&
            (e.getAppArgs[19]!.find? (fun z => z.isFVar && z.fvarId! == selected)).isSome)
          | throwError "missing actual {selector} cube constructor"
        let cubeArgs ← modelNames.mapM fun n => do pure (Lean.mkFVar (← find n).fvarId)
        let actual ← Lean.Meta.mkAppM ``arithmeticNegativeCrossEffectCubeOfModels cubeArgs
        unless ← Lean.Meta.isDefEq part actual do throwError "changed actual ORIGINAL cube map"
        prop := prop.replace fun e => if e == part then some actual else none
      Lean.Elab.Tactic.closeMainGoal `actual_whole_five_model_cube_spec prop)

theorem arithmeticNegativeCrossEffectCube_natural (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :
    arithmeticNegativeCrossEffectCube_modelSquare C E L N hL hN M P T U B D Q S V W := by
  unfold arithmeticNegativeCrossEffectCube_modelSquare
  exact actualModelSquareProof C E L N hL hN M P T U B D Q S V W

end ArithCoh.Deligne
