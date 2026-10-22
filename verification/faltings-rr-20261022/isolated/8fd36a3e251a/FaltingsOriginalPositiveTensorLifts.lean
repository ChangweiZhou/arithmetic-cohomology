import FaltingsOriginalTensorCechNaturality
import FaltingsOriginalImageGeneratorCongruence

noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechRes ArithCoh.SerreLambda
open scoped TensorProduct

local macro "arithmeticStandardOpens" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens)
local macro "arithmeticStandardOpens_affine" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_affine)
local macro "embeddingScalarRing" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.embeddingScalarRing)
local macro "embeddingBase" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.embeddingBase)

local macro "arithmeticStandardOpens_quasicoherent" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_quasicoherent)
local macro "arithmeticIntersectionTensor_naturality" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalTensorCechNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticIntersectionTensor_naturality)

private def coefficientAliasHead (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let mut e := (← Lean.instantiateMVars e).consumeMData.headBeta.consumeMData
  if e.isFVar then
    let decl ← e.fvarId!.getDecl
    if let some value := decl.value? then
      if value.getAppFn.isConstOf ``AlgebraicGeometry.Scheme.Hom.sectionsAlgebra then
        e := (← Lean.instantiateMVars value).consumeMData.headBeta.consumeMData
  for _ in [:4] do
    let next ← Lean.Meta.delta? e (fun n => n == Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
        `ArithCoh.Faltings.RiemannRochConstruction.embeddingScalarRing ||
      n == Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
        `ArithCoh.Faltings.RiemannRochConstruction.embeddingBase)
    match next with
    | none => return e
    | some next => e := (← Lean.instantiateMVars next).consumeMData.headBeta.consumeMData
  return e

/- One fixed data node of the ORIGINAL two inferred differential expressions.
No map-level isDefEq, proof-owner equality, or new cochain map is attempted. -/
private def originalScalarNode (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let mut e := e
  for j in #[5, 5, 4, 1] do
    e ← coefficientAliasHead e
    let args := e.getAppArgs
    if j >= args.size then throwError "Original scalar path changed before argument {j}"
    e := args[j]!
  coefficientAliasHead e

local elab "exactOriginalScalarParentRfl" : term => do
  let leftProof ← Lean.Meta.getFVarFromUserName `htMap
  let rightProof ← Lean.Meta.getFVarFromUserName `ht
  let tl := (← Lean.instantiateMVars (← Lean.Meta.inferType leftProof)).consumeMData
  let tr := (← Lean.instantiateMVars (← Lean.Meta.inferType rightProof)).consumeMData
  unless tl.isAppOfArity ``Eq 3 && tr.isAppOfArity ``Eq 3 do
    throwError "Expected original inferred differential equalities"
  let aliasName := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.embeddingScalarRing
  let baseName := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.embeddingBase
  let namedAlias := fun n => n == aliasName || n == baseName
  let l ← Lean.Meta.deltaExpand (← originalScalarNode tl.getAppArgs[1]!) namedAlias
  let r ← Lean.Meta.deltaExpand (← originalScalarNode tr.getAppArgs[1]!) namedAlias
  unless l.isAppOfArity ``NonAssocSemiring.toNonUnitalNonAssocSemiring 2 &&
      r.isAppOfArity ``NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring 2 do
    throwError "Original scalar endpoints do not have the recorded parent-projection heads"
  let err ← IO.getStderr
  let head := fun (e : Lean.Expr) =>
    match e.consumeMData.getAppFn with
    | .const n _ => n.toString ++ "/" ++ toString e.getAppNumArgs
    | .proj n i _ => n.toString ++ "/projection" ++ toString i
    | _ => "nonconstant"
  err.putStrLn ("EXACT SCALAR LEFT PARENT: " ++ head l ++ " via " ++ head l.getAppArgs[1]!)
  err.putStrLn ("EXACT SCALAR RIGHT PARENT: " ++ head r ++ " via " ++ head r.getAppArgs[1]!)
  err.flush
  -- Γ denotes a bundled CommRingCat object; elabType supplies its carrier.
  let scalar ← Lean.Meta.deltaExpand
    (← Lean.Elab.Term.elabType (← `(Γ(embeddingBase, ⊤)))) namedAlias
  unless ← Lean.Meta.withTransparency .reducible
      (Lean.Meta.isDefEq l.getAppArgs[0]! scalar) do
    throwError "Left endpoint is not the original Gamma(Spec Complex,top) scalar"
  unless ← Lean.Meta.withTransparency .reducible
      (Lean.Meta.isDefEq r.getAppArgs[0]! scalar) do
    throwError "Right endpoint is not the original Gamma(Spec Complex,top) scalar"
  err.putStrLn "EXACT SCALAR CARRIER PIN: Gamma(Spec Complex,top)"
  err.flush
  let expected ← Lean.Meta.mkEq l r
  let proof ← Lean.Meta.mkEqRefl l
  let proofType ← Lean.Meta.inferType proof
  let reducible ← Lean.Meta.withTransparency .reducible (Lean.Meta.isDefEq proofType expected)
  err.putStrLn ("EXACT SCALAR REDUCIBLE RFL: " ++ toString reducible)
  err.flush
  unless reducible do
    unless ← Lean.Meta.withTransparency .instances (Lean.Meta.isDefEq proofType expected) do
      throwError "Exact scalar parent projection rfl not established at instance transparency"
    err.putStrLn "EXACT SCALAR INSTANCE RFL: true"
    err.flush
  -- The explicit let type makes the inferred declaration retain l = r,
  -- rather than merely the reflexive l = l type of Eq.refl.
  return Lean.Expr.letE `checkedOriginalScalarParentEquality expected proof (.bvar 0) false

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- One named value of the original concentrated tensor comparison. The
map, pure tensor, affine proof and coefficient instances are exactly the
existing ones; this prevents re-elaboration of a second copy at .property. -/
private def arithmeticPositiveTensorImage
    (L : C.X.Modules) (hL : LocallyRankOne L) (n : ℕ)
    (a : embeddingScalarRing) (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) (n+1) ⟶ modAb L) :
    ArithCoh.PNSerre.concentratedCochains
      (RelativeCech.rectangleSystem C.f (complexArithmeticBaseMap K σ) L
        (arithmeticStandardOpens C) ⊤) (n+1) := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  let cc : ArithCoh.PNSerre.concentratedCochains
      (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C)) (n+1) :=
    ⟨toCoch (arithmeticStandardOpens C) (n+1) c,
      toCoch_conc (arithmeticStandardOpens C) (n+1) c⟩
  exact RelativeCech.cochainTensorEquiv C.f (complexArithmeticBaseMap K σ) L
    (arithmeticStandardOpens C) (arithmeticStandardOpens_affine C)
    (arithmeticStandardOpens_quasicoherent C L hL) ⊤
    (isAffineOpen_top embeddingBase) n (a ⊗ₜ[𝓞 K] cc)

private def arithmeticPositiveTensorCochain
    (L : C.X.Modules) (hL : LocallyRankOne L) (n : ℕ)
    (a : embeddingScalarRing) (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) (n+1) ⟶ modAb L) :
    (sys (modAb (directComplexLine C σ L))
      (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
        (arithmeticStandardOpens C) ⊤)).Cochain :=
  (arithmeticPositiveTensorImage C σ L hL n a c).val

private theorem arithmeticPositiveTensorCochain_conc
    (L : C.X.Modules) (hL : LocallyRankOne L) (n : ℕ)
    (a : embeddingScalarRing) (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) (n+1) ⟶ modAb L) :
    (sys (modAb (directComplexLine C σ L))
      (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
        (arithmeticStandardOpens C) ⊤)).Conc (n+1)
      (arithmeticPositiveTensorCochain C σ L hL n a c) := by
  intro I hI
  exact (arithmeticPositiveTensorImage C σ L hL n a c).property I hI


local macro "positiveProofOwnerHEq%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalImageGeneratorCongruence
    `originalImageProofOwnerHEq)

local macro "positiveCloseByProofCongruence%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalImageGeneratorCongruence
    `originalImageCloseByProofCongruence)

local macro "positiveScalarAliasDsimp" h:ident : tactic => do
  let scalar := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.embeddingScalarRing)
  let base := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.embeddingBase)
  `(tactic| dsimp only [$scalar:ident, $base:ident] at $h:ident ⊢)

/-- Only named scalar aliases, head beta, and the same local sectionsAlgebra
let are normalized; no cochain comparison or differential is unfolded. -/
private def positiveNormalizeScalarAliases (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let scalar := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.embeddingScalarRing
  let base := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.embeddingBase
  let e ← Lean.Core.transform (← Lean.instantiateMVars e) fun e => do
    let e' := e.consumeMData.headBeta.consumeMData
    if e' != e then return .visit e'
    if e.isFVar then
      let decl ← e.fvarId!.getDecl
      if let some value := decl.value? then
        if value.getAppFn.isConstOf ``AlgebraicGeometry.Scheme.Hom.sectionsAlgebra then
          return .visit (← Lean.instantiateMVars value)
    return .continue
  Lean.Meta.deltaExpand e (fun n => n == scalar || n == base)

local elab "composeOriginalPositiveDifferential" : term => do
  let hm ← Lean.Meta.getFVarFromUserName `htMap
  let ht ← Lean.Meta.getFVarFromUserName `ht
  let hs ← Lean.Meta.getFVarFromUserName `hScalar
  let tm := (← Lean.instantiateMVars (← Lean.Meta.inferType hm)).consumeMData
  let tt := (← Lean.instantiateMVars (← Lean.Meta.inferType ht)).consumeMData
  let ts := (← Lean.instantiateMVars (← Lean.Meta.inferType hs)).consumeMData
  unless tm.isAppOfArity ``Eq 3 && tt.isAppOfArity ``Eq 3 && ts.isAppOfArity ``Eq 3 do
    throwError "Expected the original two differential equations and checked scalar equality"
  let left ← positiveNormalizeScalarAliases tm.getAppArgs[1]!
  let right ← positiveNormalizeScalarAliases tt.getAppArgs[1]!
  let sl ← positiveNormalizeScalarAliases ts.getAppArgs[1]!
  let sr ← positiveNormalizeScalarAliases ts.getAppArgs[2]!
  let hsheq ← Lean.Meta.mkAppM ``heq_of_eq #[hs]
  let memo := ({} : Std.HashMap (Lean.Expr × Lean.Expr) Lean.Expr).insert (sl,sr) hsheq
  let hmidHEq ← (positiveProofOwnerHEq% left right).run' memo
  let hmid ← Lean.Meta.mkEqOfHEq hmidHEq (check := false)
  let alpha := tm.getAppArgs[0]!
  let u ← Lean.Meta.getLevel alpha
  let hsymm := Lean.mkAppN (Lean.mkConst ``Eq.symm [u])
    #[alpha,tm.getAppArgs[1]!,tm.getAppArgs[2]!,hm]
  let hright := Lean.mkAppN (Lean.mkConst ``Eq.trans [u])
    #[alpha,tm.getAppArgs[1]!,tt.getAppArgs[1]!,tt.getAppArgs[2]!,hmid,ht]
  let result := Lean.mkAppN (Lean.mkConst ``Eq.trans [u])
    #[alpha,tm.getAppArgs[2]!,tm.getAppArgs[1]!,tt.getAppArgs[2]!,hsymm,hright]
  let err ← IO.getStderr
  err.putStrLn "POSITIVE DIFFERENTIAL: exact scalar leaf applied to original middle expression"
  err.flush
  return result

/-- The free-Yoneda inverse of that fixed cochain. Its value is uniquely fixed
by `toCoch_injective`, not by an extra comparison or a scalar choice. -/
private def arithmeticPositiveTensorLift
    (L : C.X.Modules) (hL : LocallyRankOne L) (n : ℕ)
    (a : embeddingScalarRing) (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) (n+1) ⟶ modAb L) :
    ArithCoh.CechRes.K (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
      (arithmeticStandardOpens C) ⊤) (n+1) ⟶ modAb (directComplexLine C σ L) :=
  Classical.choose (toCoch_surjective _ (n+1)
    (arithmeticPositiveTensorCochain C σ L hL n a c)
    (arithmeticPositiveTensorCochain_conc C σ L hL n a c))

private theorem arithmeticPositiveTensorLift_toCoch
    (L : C.X.Modules) (hL : LocallyRankOne L) (n : ℕ)
    (a : embeddingScalarRing) (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) (n+1) ⟶ modAb L) :
    toCoch (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
      (arithmeticStandardOpens C) ⊤) (n+1)
      (arithmeticPositiveTensorLift C σ L hL n a c) =
        arithmeticPositiveTensorCochain C σ L hL n a c :=
  Classical.choose_spec (toCoch_surjective _ (n+1)
    (arithmeticPositiveTensorCochain C σ L hL n a c)
    (arithmeticPositiveTensorCochain_conc C σ L hL n a c))

/-- The positive resolution differential is preserved by the SAME original
cochain tensor map, using its existing differential theorem. -/
private theorem arithmeticPositiveTensorLift_d
    (L : C.X.Modules) (hL : LocallyRankOne L) (n : ℕ)
    (a : embeddingScalarRing) (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) (n+1) ⟶ modAb L) :
    arithmeticPositiveTensorLift C σ L hL (n+1) a
        (dK (arithmeticStandardOpens C) (n+1) ≫ c) =
      dK (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
        (arithmeticStandardOpens C) ⊤) (n+1) ≫
          arithmeticPositiveTensorLift C σ L hL n a c := by
  letI originalSectionsAlgebra :=
    (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  let O := arithmeticStandardOpens C
  let cc : ArithCoh.PNSerre.concentratedCochains (RelativeCech.curveSystem C.f L O) (n+1) :=
    ⟨toCoch O (n+1) c, toCoch_conc O (n+1) c⟩
  have hd : ArithCoh.PNSerre.concentratedDifferential (RelativeCech.curveSystem C.f L O) (n+1) cc =
      ⟨toCoch O ((n+1)+1) (dK O (n+1) ≫ c),
        toCoch_conc O ((n+1)+1) (dK O (n+1) ≫ c)⟩ := by
    apply Subtype.ext
    exact (toCoch_d O (n+1) c).symm
  have ht := RelativeCech.cochainTensorEquiv_d C.f (complexArithmeticBaseMap K σ) L
    O (arithmeticStandardOpens_affine C) (arithmeticStandardOpens_quasicoherent C L hL)
    ⊤ (isAffineOpen_top embeddingBase) n (a ⊗ₜ[𝓞 K] cc)
  have hb := LinearMap.baseChange_tmul (A := embeddingScalarRing)
    (f := ArithCoh.PNSerre.concentratedDifferential
      (RelativeCech.curveSystem C.f L O) (n+1)) a cc
  have harg := hb.trans (congrArg (fun y => a ⊗ₜ[𝓞 K] y) hd)
  have htMap := congrArg
    (fun y => RelativeCech.cochainTensorEquiv C.f (complexArithmeticBaseMap K σ) L
      O (arithmeticStandardOpens_affine C) (arithmeticStandardOpens_quasicoherent C L hL)
      ⊤ (isAffineOpen_top embeddingBase) (n+1) y) harg
  have hScalar := exactOriginalScalarParentRfl
  have ht' := composeOriginalPositiveDifferential
  let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ) O ⊤
  let forgetAll : (RelativeCech.rectangleSystem C.f (complexArithmeticBaseMap K σ) L O ⊤).Cochain →
      (sys (modAb (directComplexLine C σ L)) O').Cochain := fun q => q
  let forget : ArithCoh.PNSerre.concentratedCochains
      (RelativeCech.rectangleSystem C.f (complexArithmeticBaseMap K σ) L O ⊤) ((n+1)+1) →
      (sys (modAb (directComplexLine C σ L)) O').Cochain :=
    fun q => forgetAll q.val
  have hval := congrArg forget ht'
  let ρ := baseAction
    (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
    (RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L)
  have hforget_d (q : ArithCoh.PNSerre.concentratedCochains
      (RelativeCech.rectangleSystem C.f (complexArithmeticBaseMap K σ) L O ⊤) (n+1)) :
      forget (ArithCoh.PNSerre.concentratedDifferential
        (RelativeCech.rectangleSystem C.f (complexArithmeticBaseMap K σ) L O ⊤) (n+1) q) =
      (sys (modAb (directComplexLine C σ L)) O').d q.val := by
    change (ArithCoh.PNSerre.baseCechSystem ρ O').d q.val = _
    exact ArithCoh.PNSerre.baseCechSystem_d ρ O' q.val
  have hval' := hval.trans (hforget_d _)
  apply toCoch_injective _ ((n+1)+1)
  rw [arithmeticPositiveTensorLift_toCoch, toCoch_d, arithmeticPositiveTensorLift_toCoch]
  have he := hval'
  dsimp only [forget, forgetAll, O, O', cc,
    arithmeticPositiveTensorCochain, arithmeticPositiveTensorImage,
    directComplexFibre, RelativeRectangle.total,
    AlgebraicGeometry.LocallyRingedSpace.toTopCat] at he ⊢
  positiveScalarAliasDsimp he
  dsimp only [originalSectionsAlgebra] at he ⊢
  run_tac Lean.Elab.Tactic.withMainContext (α := Unit) do
    let he ← Lean.Meta.getFVarFromUserName `he
    let goal ← Lean.Elab.Tactic.getMainGoal
    let source ← positiveNormalizeScalarAliases (← Lean.Meta.inferType he)
    let target ← positiveNormalizeScalarAliases (← goal.getType)
    let namedCarrierAlias := fun n => n == ``directComplexFibre ||
      n == ``RelativeRectangle.total || n == ``AlgebraicGeometry.LocallyRingedSpace.toTopCat
    let source ← Lean.Meta.deltaExpand source namedCarrierAlias
    let target ← Lean.Meta.deltaExpand target namedCarrierAlias
    if source.hasExprMVar || source.hasLevelMVar || target.hasExprMVar || target.hasLevelMVar then
      throwError "Final original receiver still has unassigned expression or universe metavariables"
    -- The imported closer's unchanged proof algorithm, with only its two
    -- actual input types instantiated and the diagnosed aliases exposed.
    let hHEq ← (positiveProofOwnerHEq% source target).run' {}
    let hEq ← Lean.Meta.mkEqOfHEq hHEq (check := false)
    goal.assign <| Lean.mkApp4 (Lean.mkConst ``Eq.mp [Lean.Level.zero])
      source target hEq he


local macro "positiveOriginalSystemMap%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalTensorCechNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalSystemMap)
local macro "positiveRectangleSystemMap%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalTensorCechNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticRectangleSystemMap)

/-- Seed only the diagnosed two DecidableEq instances on the same Fin carrier.
This is an ordinary typed Subsingleton.elim proof, not equality of algebra data.
The imported proof-owner congruence procedure is left unchanged. -/
private def positiveOriginalFinDecidableEqSeed (left right : Lean.Expr) :
    Lean.MetaM (Std.HashMap (Lean.Expr × Lean.Expr) Lean.Expr) := do
  let isOrderedFinDecEq := fun (e : Lean.Expr) =>
    e.isLambda && e.bindingDomain!.isAppOfArity ``Fin 1 &&
      e.bindingBody!.isLambda &&
      e.bindingBody!.bindingBody!.getAppFn.isConstOf ``LinearOrder.toDecidableEq
  let some dl := left.find? isOrderedFinDecEq | return {}
  let some dr := right.find? (fun e => e.isAppOfArity ``instDecidableEqFin 1) | return {}
  let tl ← Lean.instantiateMVars (← Lean.Meta.inferType dl)
  let tr ← Lean.instantiateMVars (← Lean.Meta.inferType dr)
  unless ← Lean.Meta.withTransparency .reducible (Lean.Meta.isDefEq tl tr) do
    throwError "Diagnosed Fin DecidableEq instances have different carrier types"
  let h ← Lean.Meta.mkAppM ``Subsingleton.elim #[dl, dr]
  let hHEq ← Lean.Meta.mkAppM ``heq_of_eq #[h]
  let hsymm ← Lean.Meta.mkAppM ``Eq.symm #[h]
  let hsymmHEq ← Lean.Meta.mkAppM ``heq_of_eq #[hsymm]
  return ({} : Std.HashMap (Lean.Expr × Lean.Expr) Lean.Expr).insert
    (dl,dr) hHEq |>.insert (dr,dl) hsymmHEq

/- Only the existing two equality middle terms are aligned before transitivity.
The imported proof-owner algorithm and the original maps are unchanged. -/
local elab "composeOriginalPositiveNaturality" : term => do
  let he ← Lean.Meta.getFVarFromUserName `he
  let hn ← Lean.Meta.getFVarFromUserName `hn
  let te := (← Lean.instantiateMVars (← Lean.Meta.inferType he)).consumeMData
  let tn := (← Lean.instantiateMVars (← Lean.Meta.inferType hn)).consumeMData
  unless te.isAppOfArity ``Eq 3 && tn.isAppOfArity ``Eq 3 do
    throwError "Expected original cochain and intersection naturality equalities"
  let left ← positiveNormalizeScalarAliases te.getAppArgs[2]!
  let right ← positiveNormalizeScalarAliases tn.getAppArgs[2]!
  let namedCarrierAlias := fun n => n == ``directComplexFibre ||
    n == ``RelativeRectangle.total || n == ``AlgebraicGeometry.LocallyRingedSpace.toTopCat ||
    n == ``ArithCoh.Curves.modAb
  let left ← Lean.Meta.deltaExpand left namedCarrierAlias
  let right ← Lean.Meta.deltaExpand right namedCarrierAlias
  if left.hasExprMVar || left.hasLevelMVar || right.hasExprMVar || right.hasLevelMVar then
    throwError "Original naturality middle still has unassigned metavariables"
  let memo ← positiveOriginalFinDecidableEqSeed left right
  let hmidHEq ← (positiveProofOwnerHEq% left right).run' memo
  let hmid ← Lean.Meta.mkEqOfHEq hmidHEq (check := false)
  let alpha := te.getAppArgs[0]!
  let u ← Lean.Meta.getLevel alpha
  let hright := Lean.mkAppN (Lean.mkConst ``Eq.symm [u])
    #[alpha,tn.getAppArgs[1]!,tn.getAppArgs[2]!,hn]
  let htail := Lean.mkAppN (Lean.mkConst ``Eq.trans [u])
    #[alpha,te.getAppArgs[2]!,tn.getAppArgs[2]!,tn.getAppArgs[1]!,hmid,hright]
  return Lean.mkAppN (Lean.mkConst ``Eq.trans [u])
    #[alpha,te.getAppArgs[1]!,te.getAppArgs[2]!,tn.getAppArgs[1]!,he,htail]

/-- The literal original coefficient map commutes with the positive tensor
lift. This uses the already fixed intersection unit formula, not an assumed
cohomology square. -/
private theorem arithmeticPositiveTensorLift_naturality
    {L L' : C.X.Modules} (u : L ⟶ L')
    (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (n : ℕ)
    (a : embeddingScalarRing)
    (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) (n+1) ⟶ modAb L) :
    arithmeticPositiveTensorLift C σ L' hL' n a
        (c ≫ (SheafOfModules.toSheaf _).map u) =
      arithmeticPositiveTensorLift C σ L hL n a c ≫
        (SheafOfModules.toSheaf _).map
          ((Scheme.Modules.pullback (RelativeRectangle.first C.f
            (complexArithmeticBaseMap K σ))).map u) := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  let O := arithmeticStandardOpens C
  let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ) O ⊤
  let v := (SheafOfModules.toSheaf _).map
    ((Scheme.Modules.pullback (RelativeRectangle.first C.f
      (complexArithmeticBaseMap K σ))).map u)
  apply toCoch_injective O' (n+1)
  rw [arithmeticPositiveTensorLift_toCoch, toCoch_comp,
    arithmeticPositiveTensorLift_toCoch]
  funext I
  by_cases hI : I.card = n+1
  · dsimp only [arithmeticPositiveTensorCochain, arithmeticPositiveTensorImage, mapCochain]
    rw [RelativeCech.cochainTensorEquiv_tmul_apply C.f (complexArithmeticBaseMap K σ) L'
      O (arithmeticStandardOpens_affine C) (arithmeticStandardOpens_quasicoherent C L' hL')
      ⊤ (isAffineOpen_top embeddingBase) n a _ I hI,
      RelativeCech.cochainTensorEquiv_tmul_apply C.f (complexArithmeticBaseMap K σ) L
      O (arithmeticStandardOpens_affine C) (arithmeticStandardOpens_quasicoherent C L hL)
      ⊤ (isAffineOpen_top embeddingBase) n a _ I hI]
    have hx := congrFun (toCoch_comp O (n+1) c
      ((SheafOfModules.toSheaf _).map u)) I
    have he := congrArg
      (fun x : (RelativeCech.curveSystem C.f L' O).M I =>
        RelativeCech.intersectionTensorEquiv C.f (complexArithmeticBaseMap K σ) L'
          O (arithmeticStandardOpens_affine C) (arithmeticStandardOpens_quasicoherent C L' hL')
          ⊤ (isAffineOpen_top embeddingBase) I (Finset.card_pos.mp (by omega))
          (a ⊗ₜ[𝓞 K] x)) hx
    have hn := arithmeticIntersectionTensor_naturality C σ u hL hL' I
      (Finset.card_pos.mp (by omega)) a (toCoch O (n+1) c I)
    -- These two values are literally the original module morphism after
    -- forgetting scalars. No tensor/cohomology comparison is unfolded.
    have hsource (x : (RelativeCech.curveSystem C.f L O).M I) :
        (positiveOriginalSystemMap% C u).app I x =
          ((SheafOfModules.toSheaf _).map u).val.app (op (O.O I)) x := by
      rfl
    have htarget (x : (RelativeCech.rectangleSystem C.f
        (complexArithmeticBaseMap K σ) L O ⊤).M I) :
        (positiveRectangleSystemMap% C σ u).app I x = v.val.app (op (O'.O I)) x := by
      rfl
    rw [hsource, htarget] at hn
    dsimp only [O, O', v, mapCochain] at he hn
    have hcomp := composeOriginalPositiveNaturality
    -- The scalar rings are genuinely different. Only the underlying section
    -- carrier is forgotten, exactly as in the accepted differential receiver.
    let forgetSection :
        (RelativeCech.rectangleSystem C.f (complexArithmeticBaseMap K σ) L' O ⊤).M I →
          (sys (modAb (directComplexLine C σ L')) O').M I := fun x => x
    have he := congrArg forgetSection hcomp
    dsimp only [forgetSection, O, O', mapCochain] at he ⊢
    run_tac Lean.Elab.Tactic.withMainContext (α := Unit) do
      let he ← Lean.Meta.getFVarFromUserName `he
      let goal ← Lean.Elab.Tactic.getMainGoal
      let source ← positiveNormalizeScalarAliases (← Lean.Meta.inferType he)
      let target ← positiveNormalizeScalarAliases (← goal.getType)
      let namedCarrierAlias := fun n => n == ``directComplexFibre ||
        n == ``RelativeRectangle.total || n == ``AlgebraicGeometry.LocallyRingedSpace.toTopCat ||
    n == ``ArithCoh.Curves.modAb || n == ``directComplexLine ||
        n == ``RelativeRectangle.coefficient || n == ``RelativeRectangle.first ||
        n == ``RelativeRectangle.projection
      let source ← Lean.Meta.deltaExpand source namedCarrierAlias
      let target ← Lean.Meta.deltaExpand target namedCarrierAlias
      if source.hasExprMVar || source.hasLevelMVar || target.hasExprMVar || target.hasLevelMVar then
        throwError "Original naturality receiver still has unassigned metavariables"
      let memo ← positiveOriginalFinDecidableEqSeed source target
      let hHEq ← (positiveProofOwnerHEq% source target).run' memo
      let hEq ← Lean.Meta.mkEqOfHEq hHEq (check := false)
      goal.assign <| Lean.mkApp4 (Lean.mkConst ``Eq.mp [Lean.Level.zero])
        source target hEq he
  · rw [arithmeticPositiveTensorCochain_conc C σ L' hL' n a _ I hI]
    change 0 = v.val.app (op (O'.O I))
      (arithmeticPositiveTensorCochain C σ L hL n a c I)
    rw [arithmeticPositiveTensorCochain_conc C σ L hL n a c I hI, map_zero]

#print axioms arithmeticPositiveTensorLift_toCoch
#print axioms arithmeticPositiveTensorLift_d
#print axioms arithmeticPositiveTensorLift_naturality
end ArithCoh.Faltings.RiemannRochConstruction
