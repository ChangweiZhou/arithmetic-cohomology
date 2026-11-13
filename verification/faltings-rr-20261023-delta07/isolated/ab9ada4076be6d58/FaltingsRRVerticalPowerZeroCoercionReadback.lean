import FaltingsRRVerticalHeadDeterminantProofReadback

/- Exact545 single-map interface: explicitly supply only the RH HasExt proof inside
DFunLike coercion instance indices. The template is the existing423 equality;
its determinant terms, carrier data, norm and section are never replaced. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.SheafCoh
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
namespace ArithCoh.Faltings.RiemannRochConstruction

local elab "explicitPowerZeroCoercionType" : term => do
  let getLocal (name : Lean.Name) : Lean.Elab.Term.TermElabM Lean.Expr := do
    let mut found : Option Lean.LocalDecl := none
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes == name then found := some decl
    let some decl := found | throwError "Missing exact abstract parameter {name}"
    return Lean.mkFVar decl.fvarId
  let mut args : Array Lean.Expr := #[]
  for name in [`X, `hMap₁, `hMap₂, `h₁, `h₂, `φ, `M, `N, `e, `ν, `t] do
    args := args.push (← getLocal name)
  let templateProof := Lean.mkAppN (Lean.mkConst ``verticalHeadDeterminantApplication_hasExt_readback)
    #[args[0]!, args[1]!, args[2]!, args[5]!, args[6]!, args[7]!, args[8]!, args[9]!, args[10]!]
  let template ← Lean.Meta.whnf (← Lean.Meta.inferType templateProof)
  let template ← Lean.Meta.zetaReduce template
  let template ← Lean.Core.transform template (pre := fun e =>
    return if e.isHeadBetaTarget then .visit e.headBeta else .continue)
  unless template.getAppFn.isConstOf ``Eq && template.getAppArgs.size == 3 do
    throwError "Expected the exact423 abstract equality"
  let sides := template.getAppArgs
  let atPath (value : Lean.Expr) (path : List Nat) : Lean.Elab.Term.TermElabM Lean.Expr := do
    let mut value := value
    for index in path do
      unless index < value.getAppArgs.size do throwError "Unexpected exact423 coercion spine"
      value := value.getAppArgs[index]!
    return value
  let oldProof ← atPath sides[1]! [0, 0, 10, 2, 0, 3, 5]
  unless oldProof.getAppFn.constName? == some `ArithCoh.Curves.HR._proof_4 do
    throwError "Expected only the fixed original HR HasExt proof leaf"
  let oldType ← Lean.Meta.inferType oldProof
  unless (← Lean.Meta.isProp oldType) && (← Lean.Meta.isDefEq oldType (← Lean.Meta.inferType args[3]!)) do
    throwError "Original fixed leaf is not the same Prop-valued HasExt witness type"
  let replaceWitness (value witness : Lean.Expr) : Lean.CoreM Lean.Expr :=
    Lean.Core.transform value (pre := fun e =>
      return if e == oldProof then .done witness else .continue)
  let buildSide (value witness : Lean.Expr) : Lean.Elab.Term.TermElabM Lean.Expr := do
    let result ← Lean.Core.transform value (post := fun e => do
      let a := e.getAppArgs
      if e.getAppFn.isConstOf ``DFunLike.coe && a.size == 6 &&
          a[4]!.getAppFn.isConstOf ``determinantEquiv then
        unless a[0]!.getAppFn.isConstOf ``LinearEquiv && a[0]!.getAppArgs.size == 14 do
          throwError "Expected the original LinearEquiv coercion type"
        let oldTypeArgs := a[0]!.getAppArgs
        let mut newTypeArgs := oldTypeArgs
        for index in [10, 11, 12, 13] do
          newTypeArgs := newTypeArgs.set! index (← replaceWitness oldTypeArgs[index]! witness)
        let newType := Lean.mkAppN a[0]!.getAppFn newTypeArgs
        -- Rebuild the existing EquivLike tree from the same four instance roots.
        -- Never replace proof leaves in any carrier or map argument.
        let newClass ← Lean.Core.transform a[3]! (pre := fun part => do
          if part == a[0]! then return .done newType
          for index in [10, 11, 12, 13] do
            if part == oldTypeArgs[index]! then return .done newTypeArgs[index]!
          return .continue)
        for index in [:10] do
          unless newType.getAppArgs[index]! == oldTypeArgs[index]! do
            throwError "Explicit coercion generation changed a LinearEquiv data parameter"
        let mut b := a
        b := b.set! 0 newType
        b := b.set! 3 newClass
        return .done (Lean.mkAppN e.getAppFn b)
      return .continue)
    -- Only the single coercion' instance expressions may change.
    for path in ([[0, 4], [0, 1], [0, 2], [0, 5]] : List (List Nat)) do
      unless (← atPath value path) == (← atPath result path) do
        throwError "Explicit coercion generation changed an original map/carrier/section"
    return result
  let left ← buildSide sides[1]! args[3]!
  let right ← buildSide sides[2]! args[4]!
  return Lean.mkAppN template.getAppFn #[sides[0]!, left, right]

theorem verticalPowerZeroCoercion_hasExt_readback
    (X : Scheme.{0})
    (hMap₁ hMap₂ h₁ h₂ : HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology X) AddCommGrpCat.{0}))
    (φ : ℂ →+* Γ(X, ⊤)) (M N : X.Modules) (e : M ≅ N)
    (ν : cohomologyLine φ N → ℝ) (t : cohomologyLine φ M) :
    explicitPowerZeroCoercionType := by
  cases Subsingleton.elim hMap₁ hMap₂
  cases Subsingleton.elim h₁ h₂
  rfl

#eval IO.eprintln "EXPLICIT ABSTRACT COERCION HAS-EXT READBACK RETURNED"
end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.verticalPowerZeroCoercion_hasExt_readback
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalPowerZeroCoercion_hasExt_readback
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"

/- Fail here, before an actual geometric application, if type elaboration did
not actually select the local witness in every coercion instance index. -/
run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo ``ArithCoh.Faltings.RiemannRochConstruction.verticalPowerZeroCoercion_hasExt_readback
  Lean.Meta.forallTelescope info.type fun args body => do
    unless args.size == 11 do throwError "Unexpected typed-coercion binder arity"
    let body ← Lean.Meta.zetaReduce body
    let body ← Lean.Core.transform body (pre := fun e =>
      return if e.isHeadBetaTarget then .visit e.headBeta else .continue)
    unless body.getAppFn.isConstOf ``Eq && body.getAppArgs.size == 3 do
      throwError "Expected the exact typed-coercion equality"
    for (side, witness) in [(body.getAppArgs[1]!, args[3]!), (body.getAppArgs[2]!, args[4]!)] do
      for path in ([[0, 0]] : List (List Nat)) do
        let mut current := side
        for index in path do
          unless index < current.getAppArgs.size do throwError "Unexpected coercion index spine"
          current := current.getAppArgs[index]!
        unless current.getAppFn.isConstOf ``LinearEquiv && current.getAppArgs.size == 14 do
          throwError "Expected the original LinearEquiv type"
        for index in [10, 11, 12, 13] do
          unless current.getAppArgs[index]!.containsFVar witness.fvarId! do
            throwError "Local HasExt witness was not selected in coercion instance index {index}"
    logInfo "All eight abstract coercion instance indices contain their intended local HasExt witness"
