import FaltingsRROriginalQuotientH0CoercionTransport02Check
import FaltingsRROriginalQuotientH0Construction07Check

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open ArithCoh.Archimedean ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion

namespace ArithCoh.Faltings.RiemannRochConstruction

-- The exact checked coercion theorem, imported without re-elaboration.
local macro "originalQuotientLinearEquiv_rec_apply" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0CoercionTransport02Check
    `ArithCoh.Faltings.RiemannRochConstruction.originalQuotientLinearEquiv_rec_apply)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (E : RelEffCartierDivisor C.f)

local macro "arithmeticComplexQuotientH0Sections" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections)
local macro "deltaOriginalQuotientH0Wrapper" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections)
  `(tactic| delta $n:ident)

-- Normalize only the observed computational nodes, not any carrier or instance.
private partial def originalQuotientMotiveHeadLets (e : Lean.Expr) : Lean.Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => originalQuotientMotiveHeadLets (b.instantiate1 v)
  | e => e

elab "originalQuotientCoercionMarker" s:str : tactic => do
  let err ← IO.getStderr
  err.putStrLn s.getString
  err.flush

elab "normalizeOriginalQuotientCoercionNodes" : tactic => do
  let err ← IO.getStderr
  err.putStrLn "RR H0 static normalization entered"
  err.flush
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let target := (← g.getDecl).type.consumeMData
    let eqArgs := target.consumeMData.getAppArgs
    unless target.getAppFn.constName? == some ``Eq && eqArgs.size == 3 do
      throwError "Expected the original sections equality"
    let lhs := eqArgs[1]!.consumeMData
    let lhsArgs := lhs.getAppArgs
    unless lhs.getAppFn.constName? == some ``DFunLike.coe && lhsArgs.size == 6 do
      throwError "Expected the original equivalence application"
    let wrapped := lhsArgs[4]!.consumeMData
    unless wrapped.getAppFn.constName? == some ``id && wrapped.getAppArgs.size == 2 do
      throwError "Expected the observed id wrapper"
    -- The raw reporter exposes Eq.rec only after reducing this exact head-let spine.
    let recExpr := originalQuotientMotiveHeadLets wrapped.getAppArgs[1]!
    err.putStrLn ("RR H0 selected rec argument count " ++ toString recExpr.getAppArgs.size)
    err.flush
    let recArgs := recExpr.getAppArgs
    unless recExpr.getAppFn.constName? == some ``Eq.rec && recArgs.size == 6 do
      err.putStrLn "RR H0 FAIL selected rec guard"
      err.flush
      throwError "Expected the original support-map Eq.rec"
    let motive := recArgs[2]!.consumeMData
    let .lam n d inner bi := motive | do
      err.putStrLn "RR H0 FAIL first motive lambda"
      err.flush
      throwError "Expected the first original motive binder"
    let .lam n' d' rawBody bi' := inner.consumeMData | do
      err.putStrLn "RR H0 FAIL second motive lambda"
      err.flush
      throwError "Expected the second original motive binder"
    let body := rawBody.consumeMData
    unless body.isHeadBetaTarget do
      err.putStrLn "RR H0 FAIL selected beta guard"
      err.flush
      throwError "Expected the observed single lambda application"
    let body' := originalQuotientMotiveHeadLets body.headBeta
    unless body'.getAppFn.constName? == some ``LinearEquiv && body'.getAppArgs.size == 14 do
      err.putStrLn "RR H0 FAIL normalized LinearEquiv guard"
      err.flush
      throwError "The selected motive did not reduce to the original LinearEquiv"
    let motive' := Lean.Expr.lam n d (Lean.Expr.lam n' d' body' bi') bi
    let rec' := Lean.mkAppN recExpr.getAppFn (recArgs.set! 2 motive')
    let lhs' := Lean.mkAppN lhs.getAppFn (lhsArgs.set! 4 rec')
    let target' := Lean.mkAppN target.getAppFn (eqArgs.set! 1 lhs')
    err.putStrLn "RR H0 exact id and motive beta nodes normalized syntactically"
    err.flush
    -- Only definitional id/beta/zeta reductions above. The final proof is kernel checked.
    let g' ← g.change target' (checkDefEq := false)
    Lean.Elab.Tactic.replaceMainGoal [g']
    err.putStrLn "RR H0 selected-node target installed"
    err.flush

-- Specialize the checked theorem to the exact instances already present in the
-- original Eq.rec motive. No rewrite search or replacement sections family.
elab "applyOriginalQuotientCoercionExplicit" : tactic => do
  let err ← IO.getStderr
  let mark (s : String) : Lean.Elab.Tactic.TacticM Unit := do
    err.putStrLn s
    err.flush
  mark "RR H0 explicit cached application entered"
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let target := (← g.getDecl).type.consumeMData
    let eqArgs := target.getAppArgs
    unless target.getAppFn.constName? == some ``Eq && eqArgs.size == 3 do
      mark "RR H0 EXPLICIT FAIL goal equality"
      throwError "Expected original normalized equality"
    let lhs := eqArgs[1]!.consumeMData
    let lhsArgs := lhs.getAppArgs
    unless lhs.getAppFn.constName? == some ``DFunLike.coe && lhsArgs.size == 6 do
      mark "RR H0 EXPLICIT FAIL application"
      throwError "Expected original normalized application"
    let recExpr := lhsArgs[4]!.consumeMData
    let rr := recExpr.getAppArgs
    unless recExpr.getAppFn.constName? == some ``Eq.rec && rr.size == 6 do
      mark "RR H0 EXPLICIT FAIL Eq.rec"
      throwError "Expected original normalized Eq.rec"
    let .lam n d inner bi := rr[2]!.consumeMData | do
      mark "RR H0 EXPLICIT FAIL first binder"
      throwError "Expected original motive index binder"
    let .lam _ _ rawBody _ := inner.consumeMData | do
      mark "RR H0 EXPLICIT FAIL second binder"
      throwError "Expected original motive equality binder"
    let body := rawBody.consumeMData
    let aa := body.getAppArgs
    unless body.getAppFn.constName? == some ``LinearEquiv && aa.size == 14 do
      mark "RR H0 EXPLICIT FAIL LinearEquiv body"
      throwError "Expected normalized original motive"
    for k in #[0, 2, 8, 9, 10, 11, 12] do
      if (aa[k]!).hasLooseBVar 0 || (aa[k]!).hasLooseBVar 1 then
        mark ("RR H0 EXPLICIT FAIL varying source argument " ++ toString k)
        throwError "A purported fixed source argument varies with the support-map index"
    if (aa[13]!).hasLooseBVar 0 then
      mark "RR H0 EXPLICIT FAIL proof-dependent target action"
      throwError "Original target action unexpectedly depends on equality proof"
    let fixed (k : Nat) := (aa[k]!).lowerLooseBVars 2 2
    let m := Lean.Expr.lam n d ((aa[13]!).lowerLooseBVars 1 1) bi
    let owner := Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0CoercionTransport02Check
      `ArithCoh.Faltings.RiemannRochConstruction.originalQuotientLinearEquiv_rec_apply
    let info ← Lean.getConstInfo owner
    unless info.levelParams.isEmpty do
      mark "RR H0 EXPLICIT FAIL unexpected universe parameters"
      throwError "Checked coercion owner has unexpected universe parameters"
    -- I,R,A,B,semiring,addA,addB,moduleA,m,i,j,h,e,x, copied from the actual term.
    let proof := Lean.mkAppN (Lean.mkConst owner) #[rr[0]!, fixed 0, fixed 8, fixed 9,
      fixed 2, fixed 10, fixed 11, fixed 12, m, rr[1]!, rr[4]!, rr[5]!, rr[3]!, lhsArgs[5]!]
    mark "RR H0 exact original e and hp explicitly supplied to cached lemma"
    let proofType ← Lean.Meta.inferType proof
    mark "RR H0 explicit cached proof type inferred"
    let hh := proofType.consumeMData.getAppArgs
    unless proofType.consumeMData.getAppFn.constName? == some ``Eq && hh.size == 3 do
      mark "RR H0 EXPLICIT FAIL checked theorem result shape"
      throwError "Expected checked theorem application equality"
    let levels := target.getAppFn.constLevels!
    let tailType := Lean.mkAppN (Lean.mkConst ``Eq levels) #[eqArgs[0]!, hh[2]!, eqArgs[2]!]
    let tail ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar tailType
    let whole := Lean.mkAppN (Lean.mkConst ``Eq.trans levels)
      #[eqArgs[0]!, eqArgs[1]!, hh[2]!, eqArgs[2]!, proof, tail]
    g.assign whole
    Lean.Elab.Tactic.replaceMainGoal [tail.mvarId!]
    mark "RR H0 cached theorem applied; only original support-sections rfl remains"

-- No newly defined sections type, function, HasExt witness, or coefficient map.
private theorem arithmeticComplexQuotientH0Sections_apply (N : C.X.Modules)
    (x : HR (baseHom (complexFibreMap C σ))
      (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 0) :
    arithmeticComplexQuotientH0Sections C σ E N x =
      H0AddEquiv (modAb (restrictQuot (arithmeticComplexSupportInclusion C σ E)
        (complexLine C σ N))) ⊤ x := by
  originalQuotientCoercionMarker "RR H0 static application statement elaborated"
  deltaOriginalQuotientH0Wrapper
  normalizeOriginalQuotientCoercionNodes
  applyOriginalQuotientCoercionExplicit
  originalQuotientCoercionMarker "RR H0 original Eq.rec application rewritten"
  rfl
  originalQuotientCoercionMarker "RR H0 original support-sections rfl returned"

run_cmd do
  let err ← IO.getStderr
  err.putStrLn "RR H0 declaration command returned; no inline axiom traversal"
  err.flush
end ArithCoh.Faltings.RiemannRochConstruction
