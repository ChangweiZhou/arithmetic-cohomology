import FaltingsOriginalPositiveTensorLifts
import FaltingsOriginalConnectingDirectRow

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechRes ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.PNSerre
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
local macro "arithmeticDirectInsertionRowMorphism" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalConnectingDirectRow
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticDirectInsertionRowMorphism)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
/- CHECKED COMPONENT SOURCE: append after the actual arithmeticDirectInsertionRowMorphism
owner, importing the original positive tensor lift cache. This constructs the
literal receiving positive lifts; it does not assert the augmented q equation
or the final arithmetic connecting square. -/

local macro "originalPositiveQuasicoherent%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_quasicoherent)
local macro "originalPositiveLift%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorLift)
local macro "originalPositiveCochain%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorCochain)
local macro "originalPositiveLift_toCoch%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorLift_toCoch)
local macro "originalPositiveLift_d%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorLift_d)
local macro "originalPositiveLift_naturality%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorLift_naturality)

/-- Small typed section receiver for the original pullback unit and restriction.
No Čech, tensor equivalence, or concrete fibre data is unfolded here. -/
private theorem originalPulledUnitRestriction_smul {X Y : Scheme}
    (j : X ⟶ Y) (N Q : Y.Modules) (g : N ⟶ Q)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ j ⁻¹ᵁ U)
    (a : Γ(X, V)) (x : Γ(N, U)) :
    ((Scheme.Modules.pullback j).map g).app V
      (a • ((Scheme.Modules.pullback j).obj N).presheaf.map (homOfLE h).op
        (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app N).app U x)) =
    a • ((Scheme.Modules.pullback j).obj Q).presheaf.map (homOfLE h).op
      (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app Q).app U (g.app U x)) := by
  rw [Scheme.Modules.Hom.app_smul]
  have hu := congrArg
    (fun z : N ⟶ pushforward j ((Scheme.Modules.pullback j).obj Q) => z.app U x)
    ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.naturality g)
  dsimp only [Functor.id_map, Functor.comp_map] at hu
  simp only [Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply,
    Scheme.Modules.pushforward_map_app] at hu
  have hr := congrArg
    (fun z : Γ((Scheme.Modules.pullback j).obj N, j ⁻¹ᵁ U) ⟶
        Γ((Scheme.Modules.pullback j).obj Q, V) =>
      z (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app N).app U x))
    (((Scheme.Modules.pullback j).map g).mapPresheaf.naturality (homOfLE h).op)
  simp only [AddCommGrpCat.comp_apply] at hr
  exact congrArg (fun t : Γ((Scheme.Modules.pullback j).obj Q, V) => a • t)
    (hr.trans (congrArg (((Scheme.Modules.pullback j).obj Q).presheaf.map
      (homOfLE h).op) hu.symm))
#print axioms originalPulledUnitRestriction_smul

/-- Apply the existing tensor-unit theorem to the exact stored target node.
This preserves its section-system instances and original owner arguments. -/
local elab "originalStoredTensorUnit" : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let target := (← Lean.instantiateMVars (← goal.getType)).consumeMData
    unless target.isAppOfArity ``Eq 3 do throwError "Expected exact augmented equality"
    let lhs := target.getAppArgs[1]!
    let some app := lhs.find? (fun e =>
      e.isAppOfArity ``DFunLike.coe 6 &&
        e.getAppArgs[4]!.getAppFn.isConstOf ``RelativeRectangle.tensorModuleEquiv &&
        e.getAppArgs[5]!.getAppFn.isConstOf ``TensorProduct.tmul) |
      throwError "Exact stored tensorModuleEquiv pure-tensor application not found"
    let equiv := app.getAppArgs[4]!
    let tensor := app.getAppArgs[5]!
    let .const _ levels := equiv.getAppFn | throwError "Expected tensor equivalence constant"
    let ta := tensor.getAppArgs
    let proof := Lean.mkAppN (Lean.mkConst ``RelativeRectangle.tensorModuleEquiv_tmul levels)
      (equiv.getAppArgs ++ #[ta[ta.size - 2]!, ta.back!])
    unless lhs.getAppArgs.back! == app do
      throwError "Stored tensor value is not the exact outer module-map argument"
    let mapped ← Lean.Meta.mkAppM ``congrArg #[lhs.appFn!, proof]
    let (_, next) ← goal.note `hTensorMappedExact mapped
    Lean.Elab.Tactic.replaceMainGoal [next]

/-- The exact remaining data mismatch located by node16 is one
DecidableEq Fin argument. Its canonical equality uses subsingleton elimination. -/
local elab "originalStoredDecidableEq" : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let hm ← Lean.Meta.getFVarFromUserName `hTensorMappedExact
    let hn ← Lean.Meta.getFVarFromUserName `hnatural
    let tm := (← Lean.instantiateMVars (← Lean.Meta.inferType hm)).consumeMData
    let tn := (← Lean.instantiateMVars (← Lean.Meta.inferType hn)).consumeMData
    unless tm.isAppOfArity ``Eq 3 && tn.isAppOfArity ``Eq 3 do
      throwError "Expected exact mapped tensor and naturality equalities"
    let mut l := tm.getAppArgs[2]!
    let mut r := tn.getAppArgs[1]!
    for k in #[5, 5, 5, 4, 8, 4, 2] do
      unless k < l.getAppNumArgs && k < r.getAppNumArgs do
        throwError "Exact DecidableEq argument path changed"
      l := l.getAppArgs[k]!
      r := r.getAppArgs[k]!
    unless r.getAppFn.isConstOf ``instDecidableEqFin do
      throwError "Expected the diagnosed canonical DecidableEq Fin argument"
    let proof ← Lean.Meta.mkAppM ``Subsingleton.elim #[l, r]
    let (_, next) ← goal.note `hDecidableEqExact proof
    Lean.Elab.Tactic.replaceMainGoal [next]

/-- The singleton value needed for hba′: the actual pulled restriction unit
applied to the original positive tensor section of N. -/
private theorem arithmeticOriginalAugmentedUnitValue
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (I : Finset (Fin (C.dimension + 1))) (hI : I.Nonempty)
    (a : embeddingScalarRing)
    (x : (RelativeCech.curveSystem C.f N (arithmeticStandardOpens C)).M I) :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
    let U := (arithmeticStandardOpens C).O I
    let j := RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)
    let V := RelativeRectangle.rectangle C.f (complexArithmeticBaseMap K σ) U ⊤
    let p := RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)
    let Q := restrictQuot E.ι N
    let g : N ⟶ Q := (insertionSequence E.ι N).g
    ((Scheme.Modules.pullback j).map g).app V
      (RelativeCech.intersectionTensorEquiv C.f (complexArithmeticBaseMap K σ) N
        (arithmeticStandardOpens C) (arithmeticStandardOpens_affine C)
        (originalPositiveQuasicoherent% C N hN) ⊤ (isAffineOpen_top embeddingBase)
        I hI (a ⊗ₜ[𝓞 K] x)) =
      (show Γ(directComplexFibre C σ, V) from p.appLE ⊤ V inf_le_right a) •
        (directComplexLine C σ Q).presheaf.map
          (homOfLE (show V ≤ j ⁻¹ᵁ U from inf_le_left)).op
          (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app Q).app U
            (g.app U x)) := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  let U := (arithmeticStandardOpens C).O I
  let j := RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)
  let p := RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)
  let V := RelativeRectangle.rectangle C.f (complexArithmeticBaseMap K σ) U ⊤
  let Q := restrictQuot E.ι N
  let g : N ⟶ Q := (insertionSequence E.ι N).g
  letI := C.f.sectionsAlgebra U
  letI : Module (𝓞 K) Γ(N,U) := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X,U))
  letI := originalPositiveQuasicoherent% C N hN I hI
  dsimp only [RelativeCech.intersectionTensorEquiv, RelativeCech.curveSystem]
  originalStoredTensorUnit
  have hnatural := originalPulledUnitRestriction_smul j N Q g U V inf_le_left
    (p.appLE ⊤ V inf_le_right a) x
  dsimp only [directComplexLine, RelativeRectangle.coefficient,
    RelativeRectangle.first, RelativeRectangle.projection, U, V, Q, g, j, p,
    RelativeRectangle.total, directComplexFibre, RelativeCech.curveSystem,
    Functor.id_obj, Functor.comp_obj] at hTensorMappedExact hnatural ⊢
  originalStoredDecidableEq
  simp only [hDecidableEqExact] at hTensorMappedExact hnatural ⊢
  dsimp only [inferInstance, RelativeCech.rectangleSystem] at hTensorMappedExact hnatural ⊢
  exact hTensorMappedExact.trans hnatural
#print axioms arithmeticOriginalAugmentedUnitValue

/-- A typed module-section receiver for the existing sheaf restriction law. -/
private theorem originalModuleRestriction_comp {X : Scheme} (M : X.Modules)
    (U V W : X.Opens) (h₁ : V ≤ U) (h₂ : W ≤ V) (x : Γ(M, U)) :
    M.presheaf.map (homOfLE h₂).op (M.presheaf.map (homOfLE h₁).op x) =
      M.presheaf.map (homOfLE (h₂.trans h₁)).op x := by
  exact ArithCoh.SheafCoh.sres_sres (modAb M) h₁ h₂ x

/-- The underlying additive map has the same section value before the
actual original-row term is substituted into the morphism argument. -/
private theorem originalModuleSheafToAb_app {X : Scheme} {M N : X.Modules}
    (f : M ⟶ N) (U : X.Opens) (s : Γ(M, U)) :
    ((ArithCoh.TwistGeneration.moduleSheafToAb X).map f).val.app (op U) s =
      f.app U s := rfl

/-- Read the literal stored cochain-tensor argument of the accepted lift and
apply only the existing singleton evaluation theorem to those same arguments. -/
local elab "originalStoredCochainSingleton" : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let hp ← Lean.Meta.getFVarFromUserName `hp
    let target := (← Lean.instantiateMVars (← Lean.Meta.inferType hp)).consumeMData
    unless target.isAppOfArity ``Eq 3 do throwError "Expected literal positive-lift equality"
    let rhs := target.getAppArgs[2]!
    let some app := rhs.find? (fun e =>
      e.isAppOfArity ``DFunLike.coe 6 &&
        e.getAppArgs[4]!.getAppFn.isConstOf ``RelativeCech.cochainTensorEquiv &&
        e.getAppArgs[5]!.getAppFn.isConstOf ``TensorProduct.tmul) |
      throwError "Stored cochainTensorEquiv pure-tensor application not found"
    let equiv := app.getAppArgs[4]!
    let tensor := app.getAppArgs[5]!
    let .const _ levels := equiv.getAppFn | throwError "Expected cochain equivalence constant"
    let ta := tensor.getAppArgs
    let singleton := rhs.getAppArgs.back!
    let instantiated := Lean.mkAppN (Lean.mkConst ``RelativeCech.cochainTensorEquiv_tmul_apply levels)
      (equiv.getAppArgs ++ #[ta[ta.size - 2]!, ta.back!, singleton])
    let type ← Lean.Meta.inferType instantiated
    let .forallE _ cardType _ _ := type.consumeMData |
      throwError "Expected exact singleton cardinality argument"
    let hcard ← Lean.Elab.Term.elabTermEnsuringType (← `(by simp)) cardType
    let proof ← Lean.Meta.mkAppM ``Eq.trans #[hp, Lean.mkApp instantiated hcard]
    let (_, next) ← goal.note `hpExact proof
    Lean.Elab.Tactic.replaceMainGoal [next]

local macro "originalPositiveImageDsimp" h:ident : tactic => do
  let cochain := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorCochain)
  let value := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorImage)
  `(tactic| dsimp only [$cochain:ident, $value:ident] at $h:ident)

/-- The augmented equation for the SAME receiving b′ and actual τ₃ unit
section. The quotient Q is not asserted locally free and has no tensor
comparison; only N's existing positive tensor comparison is used. -/
private theorem arithmeticOriginalReceivingAugmented
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (aσ : embeddingScalarRing)
    (q : ArithCoh.CechRes.K (arithmeticStandardOpens C) 0 ⟶ modAb (restrictQuot E.ι N))
    (b : ArithCoh.CechRes.K (arithmeticStandardOpens C) 1 ⟶ modAb N)
    (hbq : b ≫ (SheafOfModules.toSheaf _).map (insertionSequence E.ι N).g =
      ArithCoh.CechRes.dK (arithmeticStandardOpens C) 0 ≫ q) :
    let O := arithmeticStandardOpens C
    let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ) O ⊤
    let j := RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)
    let p := RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)
    let Q := restrictQuot E.ι N
    let D := (insertionSequence E.ι N).map (Scheme.Modules.pullback j)
    let T := (insertionSequence (arithmeticComplexSupportInclusion C σ E)
      (complexLine C σ N)).map (Scheme.Modules.pushforward (complexFibreDirectIso C σ).hom)
    let F := ArithCoh.TwistGeneration.moduleSheafToAb (directComplexFibre C σ)
    let φ : D ⟶ T := arithmeticDirectInsertionRowMorphism C σ E N
    let s := ArithCoh.CechRes.sec (O.O ∅) (modAb Q) ((ArithCoh.CechRes.k0Iso O).hom ≫ q)
    letI : Module Γ(directComplexFibre C σ, O'.O ∅)
        Γ(directComplexLine C σ Q, O'.O ∅) :=
      ((directComplexLine C σ Q).val.obj (op (O'.O ∅))).isModule
    let sD : Γ(directComplexLine C σ Q, O'.O ∅) :=
      (show Γ(directComplexFibre C σ, O'.O ∅) from
        p.appLE ⊤ (O'.O ∅) inf_le_right aσ) •
        (directComplexLine C σ Q).presheaf.map
          (homOfLE (show O'.O ∅ ≤ j ⁻¹ᵁ O.O ∅ from inf_le_left)).op
          (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app Q).app (O.O ∅) s)
    let sT := φ.τ₃.app (O'.O ∅) sD
    let a : ArithCoh.CechRes.K O' 0 ⟶ (T.map F).X₃ :=
      (ArithCoh.CechRes.k0Iso O').inv ≫
        (ArithCoh.CechRes.sec (O'.O ∅) ((T.map F).X₃)).symm sT
    let b' := originalPositiveLift% C σ N hN 0 aσ b ≫ F.map φ.τ₂
    b' ≫ (T.map F).g = ArithCoh.CechRes.dK O' 0 ≫ a := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  let O := arithmeticStandardOpens C
  let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ) O ⊤
  let j := RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)
  let p := RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)
  let Q := restrictQuot E.ι N
  let g : N ⟶ Q := (insertionSequence E.ι N).g
  let D := (insertionSequence E.ι N).map (Scheme.Modules.pullback j)
  let T := (insertionSequence (arithmeticComplexSupportInclusion C σ E)
    (complexLine C σ N)).map (Scheme.Modules.pushforward (complexFibreDirectIso C σ).hom)
  let F := ArithCoh.TwistGeneration.moduleSheafToAb (directComplexFibre C σ)
  let φ : D ⟶ T := arithmeticDirectInsertionRowMorphism C σ E N
  let s := ArithCoh.CechRes.sec (O.O ∅) (modAb Q) ((ArithCoh.CechRes.k0Iso O).hom ≫ q)
  let ηQ := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app Q
  letI : Module Γ(directComplexFibre C σ, O'.O ∅)
      Γ(directComplexLine C σ Q, O'.O ∅) :=
    ((directComplexLine C σ Q).val.obj (op (O'.O ∅))).isModule
  let sD : Γ(directComplexLine C σ Q, O'.O ∅) :=
    (show Γ(directComplexFibre C σ, O'.O ∅) from
        p.appLE ⊤ (O'.O ∅) inf_le_right aσ) •
      (directComplexLine C σ Q).presheaf.map
        (homOfLE (show O'.O ∅ ≤ j ⁻¹ᵁ O.O ∅ from inf_le_left)).op
        (ηQ.app (O.O ∅) s)
  let sT := φ.τ₃.app (O'.O ∅) sD
  let aD : ArithCoh.CechRes.K O' 0 ⟶ (D.map F).X₃ :=
    (ArithCoh.CechRes.k0Iso O').inv ≫
      (ArithCoh.CechRes.sec (O'.O ∅) ((D.map F).X₃)).symm sD
  let aT : ArithCoh.CechRes.K O' 0 ⟶ (T.map F).X₃ :=
    (ArithCoh.CechRes.k0Iso O').inv ≫
      (ArithCoh.CechRes.sec (O'.O ∅) ((T.map F).X₃)).symm sT
  let bD := originalPositiveLift% C σ N hN 0 aσ b
  have hq0 : ArithCoh.CechRes.toCoch O 0 q = at0 (modAb Q) O s := by
    funext I
    by_cases hI : I = ∅
    · subst I
      rw [ArithCoh.CechRes.toCoch_pos O 0 q ∅ (by simp)]
      change s = (sys (modAb Q) O).ρ (Finset.empty_subset ∅) s
      exact (ArithCoh.SheafCoh.sres_refl (modAb Q) _ s).symm
    · rw [ArithCoh.CechRes.toCoch_conc O 0 q I
        (fun h => hI (Finset.card_eq_zero.mp h))]
      simp only [at0, hI, if_false]
  have hbSingleton (i : Fin (C.dimension + 1)) :
      g.app (O.O {i}) (ArithCoh.CechRes.toCoch O 1 b {i}) =
        Q.presheaf.map (homOfLE (O.anti (Finset.empty_subset {i}))).op s := by
    have h := congrFun (congrArg (ArithCoh.CechRes.toCoch O 1) hbq) {i}
    rw [ArithCoh.CechRes.toCoch_comp, ArithCoh.CechRes.toCoch_d, hq0] at h
    change g.app (O.O {i}) (ArithCoh.CechRes.toCoch O 1 b {i}) =
      (sys (modAb Q) O).d (at0 (modAb Q) O s) {i} at h
    exact h.trans (d_at0_singleton (modAb Q) O s i)
  have haD0 : ArithCoh.CechRes.toCoch O' 0 aD = at0 ((D.map F).X₃) O' sD := by
    funext I
    by_cases hI : I = ∅
    · subst I
      rw [ArithCoh.CechRes.toCoch_pos O' 0 aD ∅ (by simp)]
      change ArithCoh.CechRes.sec (O'.O ∅) ((D.map F).X₃)
        ((ArithCoh.CechRes.k0Iso O').hom ≫
          ((ArithCoh.CechRes.k0Iso O').inv ≫
            (ArithCoh.CechRes.sec (O'.O ∅) ((D.map F).X₃)).symm sD)) =
          (sys ((D.map F).X₃) O').ρ (Finset.empty_subset ∅) sD
      rw [Iso.hom_inv_id_assoc, AddEquiv.apply_symm_apply]
      exact (ArithCoh.SheafCoh.sres_refl ((D.map F).X₃) _ sD).symm
    · rw [ArithCoh.CechRes.toCoch_conc O' 0 aD I
        (fun h => hI (Finset.card_eq_zero.mp h))]
      simp only [at0, hI, if_false]
  have hUnitRestriction (I : Finset (Fin (C.dimension + 1))) :
      letI : Module Γ(directComplexFibre C σ, O'.O I)
          Γ(directComplexLine C σ Q, O'.O I) :=
        ((directComplexLine C σ Q).val.obj (op (O'.O I))).isModule
      (show Γ(directComplexFibre C σ, O'.O I) from
        p.appLE ⊤ (O'.O I) inf_le_right aσ) •
        (directComplexLine C σ Q).presheaf.map
          (homOfLE (show O'.O I ≤ j ⁻¹ᵁ O.O I from inf_le_left)).op
          (ηQ.app (O.O I)
            (Q.presheaf.map (homOfLE (O.anti (Finset.empty_subset I))).op s)) =
      (directComplexLine C σ Q).presheaf.map
        (homOfLE (O'.anti (Finset.empty_subset I))).op sD := by
    letI : Module Γ(directComplexFibre C σ, O'.O I)
        Γ(directComplexLine C σ Q, O'.O I) :=
      ((directComplexLine C σ Q).val.obj (op (O'.O I))).isModule
    dsimp only [sD]
    rw [Scheme.Modules.map_smul]
    have hs := congrArg
      (fun z : Γ(embeddingBase, ⊤) ⟶ Γ(directComplexFibre C σ, O'.O I) => z aσ)
      (p.appLE_map (U := ⊤) (V := O'.O ∅) inf_le_right
        (homOfLE (O'.anti (Finset.empty_subset I))).op)
    simp only [CommRingCat.comp_apply] at hs
    dsimp only [RelativeRectangle.total, directComplexFibre] at hs ⊢
    rw [← hs]
    congr 1
    have hn := congrArg
      (fun z : Γ(Q, O.O ∅) ⟶ Γ(directComplexLine C σ Q, j ⁻¹ᵁ O.O I) => z s)
      (ηQ.mapPresheaf.naturality (homOfLE (O.anti (Finset.empty_subset I))).op)
    change (directComplexLine C σ Q).presheaf.map _
        (ηQ.app (O.O I) (Q.presheaf.map _ s)) =
      (directComplexLine C σ Q).presheaf.map _
        ((directComplexLine C σ Q).presheaf.map _ (ηQ.app (O.O ∅) s))
    rw [show ηQ.app (O.O I) (Q.presheaf.map
        (homOfLE (O.anti (Finset.empty_subset I))).op s) =
      (directComplexLine C σ Q).presheaf.map
        (homOfLE (j.preimage_mono (O.anti (Finset.empty_subset I)))).op
        (ηQ.app (O.O ∅) s) from hn]
    have hl := originalModuleRestriction_comp (directComplexLine C σ Q)
      (j ⁻¹ᵁ O.O ∅) (j ⁻¹ᵁ O.O I) (O'.O I)
      (j.preimage_mono (O.anti (Finset.empty_subset I))) inf_le_left
      (ηQ.app (O.O ∅) s)
    have hr := originalModuleRestriction_comp (directComplexLine C σ Q)
      (j ⁻¹ᵁ O.O ∅) (O'.O ∅) (O'.O I) inf_le_left
      (O'.anti (Finset.empty_subset I)) (ηQ.app (O.O ∅) s)
    exact hl.trans hr.symm
  have hbaD : bD ≫ F.map D.g = ArithCoh.CechRes.dK O' 0 ≫ aD := by
    apply ArithCoh.CechRes.toCoch_injective O' 1
    rw [ArithCoh.CechRes.toCoch_comp, ArithCoh.CechRes.toCoch_d, haD0]
    funext I
    by_cases hI : I.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI
      change mapCochain (F.map D.g) O' (ArithCoh.CechRes.toCoch O' 1 bD) {i} =
        (sys ((D.map F).X₃) O').d (at0 ((D.map F).X₃) O' sD) {i}
      rw [d_at0_singleton ((D.map F).X₃) O' sD i]
      have hp := congrFun (originalPositiveLift_toCoch% C σ N hN 0 aσ b) {i}
      originalPositiveImageDsimp hp
      originalStoredCochainSingleton
      change D.g.app (O'.O {i}) (ArithCoh.CechRes.toCoch O' 1 bD {i}) = _
      rw [hpExact]
      have hm := arithmeticOriginalAugmentedUnitValue C σ E N hN {i} (by simp)
        aσ (ArithCoh.CechRes.toCoch O 1 b {i})
      have hb := hbSingleton i
      dsimp only [g, O] at hb
      dsimp only [O] at hm
      rw [hb] at hm
      have hu := hUnitRestriction {i}
      dsimp only [D, ShortComplex.map, j, O', RelativeCech.rectangleOpenSys, O] at hm hu ⊢
      run_tac Lean.Elab.Tactic.withMainContext (α := Unit) do
          let goal ← Lean.Elab.Tactic.getMainGoal
          let hm ← Lean.Meta.getFVarFromUserName `hm
          let hu ← Lean.Meta.getFVarFromUserName `hu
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
          let tm := peel (← Lean.instantiateMVars (← Lean.Meta.inferType hm))
          let tu := peel (← Lean.instantiateMVars (← Lean.Meta.inferType hu))
          let target := peel (← Lean.instantiateMVars (← goal.getType))
          unless tm.isAppOfArity ``Eq 3 && tu.isAppOfArity ``Eq 3 && target.isAppOfArity ``Eq 3 do
            throwError "Expected the literal singleton unit, restriction and receiver equalities"
          for (label, l, r) in [
              ("singleton-middle", tm.getAppArgs[2]!, tu.getAppArgs[1]!),
              ("singleton-middle-carrier", tm.getAppArgs[0]!, tu.getAppArgs[0]!),
              ("singleton-receiver-left", tm.getAppArgs[1]!, target.getAppArgs[1]!),
              ("singleton-receiver-right", tu.getAppArgs[2]!, target.getAppArgs[2]!)] do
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
          let .const _ levels := tm.getAppFn | throwError "Expected exact Eq constant"
          let proof := Lean.mkAppN (Lean.mkConst ``Eq.trans levels)
            #[tm.getAppArgs[0]!, tm.getAppArgs[1]!, tm.getAppArgs[2]!, tu.getAppArgs[2]!, hm, hu]
          goal.assign proof
          Lean.Elab.Tactic.replaceMainGoal []
    · change mapCochain (F.map D.g) O' (ArithCoh.CechRes.toCoch O' 1 bD) I =
        (sys ((D.map F).X₃) O').d (at0 ((D.map F).X₃) O' sD) I
      rw [ArithCoh.CechSys.System.Conc.d (at0_conc ((D.map F).X₃) O' sD) I hI]
      change (F.map D.g).val.app (op (O'.O I))
        (ArithCoh.CechRes.toCoch O' 1 bD I) = 0
      rw [ArithCoh.CechRes.toCoch_conc O' 1 bD I hI, map_zero]
  have ha : aD ≫ F.map φ.τ₃ = aT := by
    apply (cancel_epi (ArithCoh.CechRes.k0Iso O').hom).1
    dsimp only [aD, aT]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    apply (ArithCoh.CechRes.sec (O'.O ∅) ((T.map F).X₃)).injective
    rw [ArithCoh.CechRes.sec_comp, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply]
    have hvalue := originalModuleSheafToAb_app φ.τ₃ (O'.O ∅) sD
    run_tac Lean.Elab.Tactic.withMainContext (α := Unit) do
        let goal ← Lean.Elab.Tactic.getMainGoal
        let hv ← Lean.Meta.getFVarFromUserName `hvalue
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
        let tv := peel (← Lean.instantiateMVars (← Lean.Meta.inferType hv))
        let target := peel (← Lean.instantiateMVars (← goal.getType))
        unless tv.isAppOfArity ``Eq 3 && target.isAppOfArity ``Eq 3 do
          throwError "Expected the literal additive-map value and sec receiver equalities"
        for (label, l, r) in [
            ("sec-receiver-carrier", tv.getAppArgs[0]!, target.getAppArgs[0]!),
            ("sec-receiver-left", tv.getAppArgs[1]!, target.getAppArgs[1]!),
            ("sec-receiver-right", tv.getAppArgs[2]!, target.getAppArgs[2]!)] do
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
        goal.assign hv
        Lean.Elab.Tactic.replaceMainGoal []
  have hfinal : (bD ≫ F.map φ.τ₂) ≫ F.map T.g = ArithCoh.CechRes.dK O' 0 ≫ aT := by
    rw [Category.assoc, ← F.map_comp, φ.comm₂₃, F.map_comp,
      ← Category.assoc, hbaD, Category.assoc, ha]
  run_tac Lean.Elab.Tactic.withMainContext (α := Unit) do
      let goal ← Lean.Elab.Tactic.getMainGoal
      let hf ← Lean.Meta.getFVarFromUserName `hfinal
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
      let tf := peel (← Lean.instantiateMVars (← Lean.Meta.inferType hf))
      let target := peel (← Lean.instantiateMVars (← goal.getType))
      unless tf.isAppOfArity ``Eq 3 && target.isAppOfArity ``Eq 3 do
        throwError "Expected exact final original-row equation and original receiving target"
      for (label, l, r) in [
          ("augmented-final-carrier", tf.getAppArgs[0]!, target.getAppArgs[0]!),
          ("augmented-final-left", tf.getAppArgs[1]!, target.getAppArgs[1]!),
          ("augmented-final-right", tf.getAppArgs[2]!, target.getAppArgs[2]!)] do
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
      goal.assign hf
      Lean.Elab.Tactic.replaceMainGoal []

#print axioms arithmeticOriginalAugmentedUnitValue
#print axioms arithmeticOriginalReceivingAugmented
end ArithCoh.Faltings.RiemannRochConstruction
