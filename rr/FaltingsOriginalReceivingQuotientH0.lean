import FaltingsOriginalClosedH0SectionsReadback
import FaltingsOriginalReceivingQuotientSectionApplication

/-! CHECKED COMPONENT SOURCE exact original QH0 receiver. Requires caches of the accepted
closed-H0 readback and the separately checked actual receiving quotient section.
No replacement H0 comparison, κ-isomorphism premise, or δ-square assertion. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion ArithCoh.DRR.Divisor
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange ArithCoh.SheafCoh
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
local instance (Z : Type) [TopologicalSpace Z] :
    HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := Opens.grothendieckTopology Z) (D := AddCommGrpCat.{0})
local instance (Z : Type) [TopologicalSpace Z] :
    HasWeakSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance (Z : TopCat.{0}) : Abelian (Z.Sheaf AddCommGrpCat.{0}) :=
  CategoryTheory.sheafIsAbelian (J := Opens.grothendieckTopology Z)
    (D := AddCommGrpCat.{0})
local instance (Z : TopCat.{0}) : HasExt.{0} (Z.Sheaf AddCommGrpCat.{0}) :=
  inferInstanceAs (HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology Z) AddCommGrpCat.{0}))
local instance (Z : Type) [TopologicalSpace Z] :
    HasDerivedCategory.{1} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology Z) AddCommGrpCat.{0}) :=
  HasDerivedCategory.standard _


local macro "actualOriginalClosedH0Sections%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalClosedH0SectionsReadback
    `ArithCoh.Faltings.RiemannRochConstruction.actualOriginalQuotientClosedH0_sections)
local macro "actualOriginalReceivingQuotientSection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientSectionApplication
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingQuotientSection)
local macro "originalDirectRow%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalConnectingDirectRow
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticDirectInsertionRowMorphism)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The literal receiving τ₃ H0 input is the retained original QH0 pure tensor
under the retained closed-embedding H0 comparison. This consumes the checked
sections readback rather than reconstructing either cohomology map. -/
private theorem arithmeticOriginalReceivingQuotientH0
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (z : ℂ) (x : HR (baseHom C.f) (restrictQuot E.ι N) 0) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    let Q := restrictQuot E.ι N
    let Q' := restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)
    let i := (complexFibreDirectIso C σ).hom
    let p := pullback.snd C.f (complexArithmeticBaseMap K σ)
    let s := H0AddEquiv (modAb Q) ⊤ x
    let sT := (originalDirectRow% C σ E N).τ₃.app ⊤
      (baseHom p z •
        (show Γ(directComplexLine C σ Q, ⊤) from
          ((Scheme.Modules.pullbackPushforwardAdjunction
            (pullback.fst C.f (complexArithmeticBaseMap K σ))).unit.app Q).app ⊤ s))
    closedEmbedding_sheafH'_equiv i.base i.isClosedEmbedding (modAb Q') 0 ⊤
      ((H0AddEquiv (modAb (pushforward i Q')) ⊤).symm sT) =
        arithmeticOriginalQuotientH0 C σ E N hN (z ⊗ₜ[𝓞 K] x) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  dsimp only
  apply (H0AddEquiv (modAb (restrictQuot (arithmeticComplexSupportInclusion C σ E)
    (complexLine C σ N))) ⊤).injective
  rw [actualOriginalClosedH0Sections% C σ E N, AddEquiv.apply_symm_apply]
  have hsection := actualOriginalReceivingQuotientSection% C σ E N hN z x
  dsimp only at hsection
  run_tac Lean.Elab.Tactic.withMainContext (α := Unit) do
      let goal ← Lean.Elab.Tactic.getMainGoal
      let hs ← Lean.Meta.getFVarFromUserName `hsection
      let head := fun (e : Lean.Expr) =>
        match e.consumeMData.getAppFn with
        | .const n _ => n.toString ++ "/" ++ toString e.getAppNumArgs
        | .proj n i _ => n.toString ++ "/proj" ++ toString i
        | .fvar _ => "fvar/" ++ toString e.getAppNumArgs
        | .lam .. => "lambda/" ++ toString e.getAppNumArgs
        | .letE .. => "outer-let/" ++ toString e.getAppNumArgs
        | _ => "other/" ++ toString e.getAppNumArgs
      let peel := fun (input : Lean.Expr) => Id.run do
        let mut e := input.consumeMData
        for _ in [:64] do
          match e with
          | .letE _ _ v body _ => e := (body.instantiate1 v).consumeMData
          | _ =>
            let next := e.headBeta.consumeMData
            if next == e then break
            e := next
        return e
      let ts := peel (← Lean.instantiateMVars (← Lean.Meta.inferType hs))
      let target := peel (← Lean.instantiateMVars (← goal.getType))
      unless ts.isAppOfArity ``Eq 3 && target.isAppOfArity ``Eq 3 do
        throwError "Expected the literal accepted quotient-section and H0 receiver equalities"
      for (label, l, r) in [
          ("QH0-receiver-carrier", ts.getAppArgs[0]!, target.getAppArgs[0]!),
          ("QH0-receiver-left", ts.getAppArgs[1]!, target.getAppArgs[1]!),
          ("QH0-receiver-right", ts.getAppArgs[2]!, target.getAppArgs[2]!)] do
        Lean.logInfo m!"EXACT {label}: structural identity {l == r}; {head l}/{head r}"
        let mut todo : Array (String × Lean.Expr × Lean.Expr × Nat) := #[(label,l,r,14)]
        let mut count := 0
        for _ in [:160] do
          if todo.isEmpty || count >= 4 then break
          let (path,l,r,fuel) := todo.back!
          todo := todo.pop
          if l == r then continue
          if fuel == 0 || l.getAppFn != r.getAppFn || l.getAppNumArgs != r.getAppNumArgs then
            count := count + 1
            Lean.logInfo m!"DIFF {path}: LEFT {head l}; RIGHT {head r}"
          else
            let la := l.getAppArgs
            let ra := r.getAppArgs
            for k in [:la.size] do
              todo := todo.push (path ++ "." ++ toString k, la[k]!, ra[k]!, fuel - 1)
      goal.assign hs
      Lean.Elab.Tactic.replaceMainGoal []

#print axioms arithmeticOriginalReceivingQuotientH0
end ArithCoh.Faltings.RiemannRochConstruction
