import FaltingsOriginalReceivingQuotientSection
import FaltingsOriginalConnectingDirectRow
import FaltingsRROriginalQuotientH0TmulOriginal07Check

/-! Private checked component application to the original receiving quotient section.
The original Q, direct coefficient, row τ₃, quotient map, and QH0 comparison are
retained. This is not a replacement quotient comparison or a proof of hba′. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

local macro "originalDirectCoefficient%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalConnectingDirectRow
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticDirectOriginalCoefficient)
local macro "originalDirectRow%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalConnectingDirectRow
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticDirectInsertionRowMorphism)
local macro "originalPullbackCongrUnitTop%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientCoefficientUnitComposite02Check
    `ArithCoh.Faltings.RiemannRochConstruction.pullbackCongr_unit_top)
local macro "originalIsoInvHomTop%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientCoefficientUnitComposite02Check
    `ArithCoh.Faltings.RiemannRochConstruction.originalModuleIso_inv_hom_top)

-- Pass the private declaration as an identifier, not its term macro's
-- function value, to the existing definitional simplifier.
local macro "originalDirectCoefficientDsimp" : tactic => do
  let coefficient := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalConnectingDirectRow
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticDirectOriginalCoefficient)
  `(tactic| dsimp only [$coefficient:ident, Iso.trans_hom, Iso.app_hom])

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (E : RelEffCartierDivisor C.f)

local macro "originalQuotientUnitInferred%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientSection
    `ArithCoh.Faltings.RiemannRochConstruction.originalQuotientUnitInferred)
local macro "originalReceivingPushforward_comp%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientSection
    `ArithCoh.Faltings.RiemannRochConstruction.originalReceivingPushforward_comp)

/-- Retain the accepted unit producer's section-equivalence endpoint. -/
private theorem originalReceivingPushforward_global {X Y : Scheme}
    (i : X ⟶ Y) {L : Y.Modules} {M N : X.Modules}
    (α : L ⟶ pushforward i M) (β : M ⟶ N) (t : Γ(L, ⊤)) :
    globalSectionsEquiv i N ((α ≫ (Scheme.Modules.pushforward i).map β).app ⊤ t) =
      β.app ⊤ (globalSectionsEquiv i M (α.app ⊤ t)) := by
  exact originalReceivingPushforward_comp% i α β t

/-- Lift the accepted unit equality through its literal stored receiving
context, rather than searching through the entire scalar/map receiver. -/
local elab "originalStoredQuotientUnit" : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let target := (← Lean.instantiateMVars (← goal.getType)).consumeMData
    unless target.isAppOfArity ``Eq 3 do throwError "Expected exact quotient receiver"
    let lhs := target.getAppArgs[1]!
    let some receiver := lhs.find? (fun e =>
      e.isAppOfArity ``DFunLike.coe 6 &&
        e.getAppArgs[4]!.getAppFn.isConstOf ``globalSectionsEquiv) |
      throwError "Stored original globalSectionsEquiv receiver not found"
    let type ← Lean.Meta.inferType receiver
    let context ← Lean.Meta.withLocalDeclD `unitSection type fun s => do
      let body := lhs.replace (fun e => if e == receiver then some s else none)
      Lean.Meta.mkLambdaFVars #[s] body
    let hu ← Lean.Meta.getFVarFromUserName `hu
    let proof ← Lean.Meta.mkAppM ``congrArg #[context, hu]
    let (_, next) ← goal.note `huMapped proof
    Lean.Elab.Tactic.replaceMainGoal [next]

/-- The actual receiving τ₃ section is exactly the checked QH0 pure-tensor
section. The section identification is the pre-existing pushforward readback. -/
private theorem arithmeticOriginalReceivingQuotientSection
    (N : C.X.Modules) (hN : LocallyRankOne N) (z : ℂ)
    (x : HR (baseHom C.f) (restrictQuot E.ι N) 0) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    let Q := restrictQuot E.ι N
    let Q' := restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)
    let i := (complexFibreDirectIso C σ).hom
    let p := pullback.snd C.f (complexArithmeticBaseMap K σ)
    let s := H0AddEquiv (modAb Q) ⊤ x
    globalSectionsEquiv i Q'
      ((originalDirectRow% C σ E N).τ₃.app ⊤
        (baseHom p z •
          (show Γ(directComplexLine C σ Q, ⊤) from
            ((Scheme.Modules.pullbackPushforwardAdjunction
              (pullback.fst C.f (complexArithmeticBaseMap K σ))).unit.app Q).app ⊤ s))) =
      H0AddEquiv (modAb Q') ⊤
        (arithmeticOriginalQuotientH0 C σ E N hN (z ⊗ₜ[𝓞 K] x)) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  let Q := restrictQuot E.ι N
  let Q' := restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)
  let i := (complexFibreDirectIso C σ).hom
  let p := pullback.snd C.f (complexArithmeticBaseMap K σ)
  let s := H0AddEquiv (modAb Q) ⊤ x
  have hτ₃ : (originalDirectRow% C σ E N).τ₃ =
      originalDirectCoefficient% C σ Q ≫
        (Scheme.Modules.pushforward i).map (arithmeticOriginalQuotientSheafMap C σ E N) := by
    rfl
  have hτ₃Section (t : Γ(directComplexLine C σ Q, ⊤)) :
      globalSectionsEquiv i Q' ((originalDirectRow% C σ E N).τ₃.app ⊤ t) =
        (arithmeticOriginalQuotientSheafMap C σ E N).app ⊤
          (globalSectionsEquiv i (complexLine C σ Q)
            ((originalDirectCoefficient% C σ Q).app ⊤ t)) := by
    rw [hτ₃]
    have hcomp := originalReceivingPushforward_global i
      (originalDirectCoefficient% C σ Q) (arithmeticOriginalQuotientSheafMap C σ E N) t
    dsimp only [i, Q, Q', ArithCoh.ClosedImmersion.pushforward, directComplexLine,
      directComplexFibre, RelativeRectangle.total, Functor.id_obj,
      Functor.comp_obj, Scheme.Opens,
      AlgebraicGeometry.SheafedSpace.instTopologicalSpaceCarrierCarrier] at hcomp ⊢
    -- Submit the existing literal proof; the ordinary kernel checks its
    -- type against this exact declared receiver, without elaborator search.
    run_tac Lean.Elab.Tactic.withMainContext (α := Unit) do
      let goal ← Lean.Elab.Tactic.getMainGoal
      let proof ← Lean.Meta.getFVarFromUserName `hcomp
      goal.assign proof
      Lean.Elab.Tactic.replaceMainGoal []
  have hu := originalQuotientUnitInferred% C σ Q s
  dsimp only
  rw [Scheme.Modules.Hom.app_smul, globalSectionsEquiv_smul, hτ₃Section]
  dsimp only [i, Q, Q', p, s, Scheme.Opens,
    AlgebraicGeometry.SheafedSpace.instTopologicalSpaceCarrierCarrier] at hu ⊢
  originalStoredQuotientUnit
  -- Build transitivity from the inferred literal proof endpoints. The
  -- remaining target and final declaration still receive normal kernel checks.
  run_tac Lean.Elab.Tactic.withMainContext (α := Unit) do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let huMapped ← Lean.Meta.getFVarFromUserName `huMapped
    let ht := (← Lean.instantiateMVars (← Lean.Meta.inferType huMapped)).consumeMData
    let target := (← Lean.instantiateMVars (← goal.getType)).consumeMData
    unless ht.isAppOfArity ``Eq 3 && target.isAppOfArity ``Eq 3 do
      throwError "Expected exact mapped unit and receiving equalities"
    let remainingType ← Lean.Meta.mkEq ht.getAppArgs[2]! target.getAppArgs[2]!
    let remaining ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar remainingType
    let proof ← Lean.Meta.mkAppM ``Eq.trans #[huMapped, remaining]
    goal.assign proof
    Lean.Elab.Tactic.replaceMainGoal [remaining.mvarId!]
  have hscalar : i.appTop (baseHom p z) = baseHom (complexFibreMap C σ) z := by
    change (i.appTop.hom.comp (baseHom p)) z = _
    rw [← baseHom_comp]
    exact congrArg (fun f => baseHom f z) (complexFibreDirectIso_hom_snd C σ)
  dsimp only [i, p] at hscalar
  rw [hscalar]
  have hfinal := (arithmeticOriginalQuotientH0_tmul_original C σ E N hN z x).symm
  run_tac Lean.Elab.Tactic.withMainContext (α := Unit) do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let proof ← Lean.Meta.getFVarFromUserName `hfinal
    goal.assign proof
    Lean.Elab.Tactic.replaceMainGoal []

#print axioms arithmeticOriginalReceivingQuotientSection
end ArithCoh.Faltings.RiemannRochConstruction
