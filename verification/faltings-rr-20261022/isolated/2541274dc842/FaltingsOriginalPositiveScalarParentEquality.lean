import FaltingsOriginalTensorCechNaturality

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

/-- Only equality of the two actual scalar-parent structures at the fixed
first differential conversion. No positive-lift or delta endpoint asserted. -/
private def arithmeticPositiveDifferential_scalarParentEquality
    (L : C.X.Modules) (hL : LocallyRankOne L) (n : ℕ)
    (a : embeddingScalarRing)
    (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) (n+1) ⟶ modAb L) := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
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
  exact exactOriginalScalarParentRfl

#print axioms arithmeticPositiveDifferential_scalarParentEquality
end ArithCoh.Faltings.RiemannRochConstruction
