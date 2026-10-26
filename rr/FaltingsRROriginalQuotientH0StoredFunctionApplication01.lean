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

local macro "supportH0Sections" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.supportH0Sections)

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

-- Computational head-let reduction only; no carrier or instance unfolding.
private partial def originalQuotientMotiveHeadLets (e : Lean.Expr) : Lean.Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => originalQuotientMotiveHeadLets (b.instantiate1 v)
  | e => e

private partial def originalQuotientCompareHead (e : Lean.Expr) : Lean.Expr :=
  let e := e.consumeMData
  match e with
  | .letE _ _ v b _ => originalQuotientCompareHead (b.instantiate1 v)
  | _ =>
    if e.getAppFn.constName? == some ``id && e.getAppArgs.size == 2 then
      originalQuotientCompareHead e.getAppArgs[1]!
    else if e.isHeadBetaTarget then originalQuotientCompareHead e.headBeta
    else e

elab "exactOriginalQuotientStoredFunction" : tactic => do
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
    let originalOwner := Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections
    let some expanded ← Lean.Meta.delta? lhsArgs[4]! (· == originalOwner) | do
      mark "RR H0 DIRECT FAIL original owner application"
      throwError "Expected the unchanged original H0Sections owner"
    let wrapped := originalQuotientMotiveHeadLets expanded
    unless wrapped.getAppFn.constName? == some ``id && wrapped.getAppArgs.size == 2 do
      mark "RR H0 DIRECT FAIL original value id"
      throwError "Expected original value's id wrapper"
    let recExpr := originalQuotientMotiveHeadLets wrapped.getAppArgs[1]!
    let rr := recExpr.getAppArgs
    unless recExpr.getAppFn.constName? == some ``Eq.rec && rr.size == 6 do
      mark "RR H0 EXPLICIT FAIL Eq.rec"
      throwError "Expected original normalized Eq.rec"
    let .lam n d inner bi := rr[2]!.consumeMData | do
      mark "RR H0 EXPLICIT FAIL first binder"
      throwError "Expected original motive index binder"
    let .lam ne de rawBody bie := inner.consumeMData | do
      mark "RR H0 EXPLICIT FAIL second binder"
      throwError "Expected original motive equality binder"
    let rawBody := rawBody.consumeMData
    unless rawBody.isHeadBetaTarget do
      mark "RR H0 DIRECT FAIL original motive beta node"
      throwError "Expected the original motive lambda application"
    let body := originalQuotientMotiveHeadLets rawBody.headBeta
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
    let hh := proofType.consumeMData.getAppArgs
    unless proofType.consumeMData.getAppFn.constName? == some ``Eq && hh.size == 3 do
      throwError "The cached specialization must be an equality"
    let motive' := Lean.Expr.lam n d (Lean.Expr.lam ne de body bie) bi
    let rec' := Lean.mkAppN recExpr.getAppFn (rr.set! 2 motive')
    let cachedLeft := originalQuotientCompareHead hh[1]!
    let cachedRight := originalQuotientCompareHead hh[2]!
    let originalRight := eqArgs[2]!.consumeMData
    let cl := cachedLeft.getAppArgs
    let cr := cachedRight.getAppArgs
    let ar := originalRight.getAppArgs
    unless cachedLeft.getAppFn.constName? == some ``DFunLike.coe && cl.size == 6 &&
        cachedRight.getAppFn.constName? == some ``DFunLike.coe && cr.size == 6 &&
        originalRight.getAppFn.constName? == some ``DFunLike.coe && ar.size == 6 do
      throwError "Expected the existing original and cached equivalence applications"
    unless rec'.consumeMData == cl[4]!.consumeMData &&
        lhsArgs[5]!.consumeMData == cl[5]!.consumeMData &&
        cr[4]!.consumeMData == ar[4]!.consumeMData &&
        cr[5]!.consumeMData == ar[5]!.consumeMData do
      throwError "The original stored equivalence values or evaluation arguments differ"
    mark "Q stored-function route: actual equivalence values and x verified"
    -- Read only the stored function of each existing equivalence, via the
    -- existing Mathlib theorem. No LinearEquiv carrier equality, HEq builder,
    -- target-module comparison, or scalar-instance replacement is generated.
    let readStored (app : Lean.Expr) : Lean.Elab.Tactic.TacticM Lean.Expr := do
      let args := (originalQuotientCompareHead app).getAppArgs
      let h ← Lean.Meta.mkAppM ``LinearEquiv.toFun_eq_coe #[args[4]!]
      Lean.Meta.mkCongrFun h args[5]!
    let hOriginalLeft ← readStored lhs
    mark "Q stored-function route: original left readback obtained"
    let hCachedLeft ← readStored cachedLeft
    let hCachedRight ← readStored cachedRight
    let hOriginalRight ← readStored originalRight
    mark "Q stored-function route: four existing toFun readbacks obtained"
    -- Between the stored-function readbacks, the left differs only by the
    -- single original H0Sections definition and its computational motive;
    -- the right has literally the same stored equivalence and argument.
    let hLeft ← Lean.Meta.mkEqTrans (← Lean.Meta.mkEqSymm hOriginalLeft) hCachedLeft
    let hRight ← Lean.Meta.mkEqTrans (← Lean.Meta.mkEqSymm hCachedRight) hOriginalRight
    let result ← Lean.Meta.mkEqTrans hLeft (← Lean.Meta.mkEqTrans proof hRight)
    g.assign result
    Lean.Elab.Tactic.replaceMainGoal []
    mark "Q stored-function route: opaque rec-value proof assigned through stored functions"

-- No newly defined sections type, function, HasExt witness, or coefficient map.
private theorem arithmeticComplexQuotientH0Sections_support_apply (N : C.X.Modules)
    (x : HR (baseHom (complexFibreMap C σ))
      (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 0) :
    arithmeticComplexQuotientH0Sections C σ E N x =
      supportH0Sections (arithmeticComplexSupportInclusion C σ E)
        (complexFibreMap C σ) (complexLine C σ N) x := by
  exactOriginalQuotientStoredFunction

run_cmd do
  let err ← IO.getStderr
  err.putStrLn "RR H0 declaration command returned; no inline axiom traversal"
  err.flush
end ArithCoh.Faltings.RiemannRochConstruction
