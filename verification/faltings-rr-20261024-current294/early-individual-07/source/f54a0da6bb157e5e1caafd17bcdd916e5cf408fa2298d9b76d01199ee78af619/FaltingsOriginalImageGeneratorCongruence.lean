import FaltingsImageInsertionDensity
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointNormTransport
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionBridge
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-- Construct a kernel proof of HEq by ordinary heterogeneous congruence.
The only non-reflexive leaves allowed are proofs, discharged by proof_irrel_heq.
Original data, maps, and typeclass structures are never unfolded or identified
by an assumption. The cache only shares already constructed proof terms. -/
private partial def originalImageProofOwnerHEq (a b : Lean.Expr) :
    StateRefT (Std.HashMap (Lean.Expr × Lean.Expr) Lean.Expr) Lean.MetaM Lean.Expr := do
  let a := a.consumeMData
  let b := b.consumeMData
  if let some h := (← get).get? (a, b) then return h
  let h ← if a == b then
      Lean.Meta.mkHEqRefl a
    else if (← Lean.Meta.isProof a) && (← Lean.Meta.isProof b) then
      pure <| Lean.mkApp4 (Lean.mkConst ``proof_irrel_heq)
        (← Lean.Meta.inferType a) (← Lean.Meta.inferType b) a b
    else if a.isLambda && b.isLambda then do
      let ta := a.bindingDomain!
      let tb := b.bindingDomain!
      let hDom ← originalImageProofOwnerHEq ta tb
      let hDom ← Lean.Meta.mkEqOfHEq hDom (check := false)
      let typeA ← Lean.Meta.inferType a
      let typeB ← Lean.Meta.inferType b
      let betaA := Lean.Expr.lam a.bindingName! ta typeA.bindingBody! .default
      let betaB := Lean.Expr.lam b.bindingName! tb typeB.bindingBody! .default
      let u ← Lean.Meta.getLevel ta
      let v ← Lean.Meta.withLocalDeclD a.bindingName! ta fun x =>
        Lean.Meta.getLevel (typeA.bindingBody!.instantiate1 x)
      let uB ← Lean.Meta.getLevel tb
      let vB ← Lean.Meta.withLocalDeclD b.bindingName! tb fun y =>
        Lean.Meta.getLevel (typeB.bindingBody!.instantiate1 y)
      unless u == uB && v == vB do
        throwError "proof-only conversion lambda universe mismatch: child={typeA}; target={typeB}"
      let memo ← get
      let hBody ← Lean.Meta.withLocalDeclD a.bindingName! ta fun x =>
        Lean.Meta.withLocalDeclD b.bindingName! tb fun y => do
          let hxyType ← Lean.Meta.mkHEq x y
          Lean.Meta.withLocalDeclD `hxy hxyType fun hxy => do
            let hBody ← (originalImageProofOwnerHEq
              (a.bindingBody!.instantiate1 x) (b.bindingBody!.instantiate1 y)).run'
                (memo.insert (x, y) hxy)
            Lean.Meta.mkLambdaFVars #[x, y, hxy] hBody
      pure <| Lean.mkAppN (Lean.mkConst ``Function.hfunext [u, v])
        #[ta, tb, betaA, betaB, a, b, hDom, hBody]
    else do
      let fa := a.getAppFn
      let fb := b.getAppFn
      let aa := a.getAppArgs
      let bb := b.getAppArgs
      unless fa == fb && aa.size == bb.size && !aa.isEmpty do
        throwError "proof-only conversion found unsupported data heads: {fa} and {fb}"
      let c ← Lean.Meta.mkHCongrWithArity fa aa.size
      let mut args := #[]
      for i in [:aa.size] do
        let hi ← originalImageProofOwnerHEq aa[i]! bb[i]!
        let hi ← match c.argKinds[i]! with
          | .heq => pure hi
          | .eq => Lean.Meta.mkEqOfHEq hi (check := false)
          | _ => throwError "unexpected heterogeneous congruence argument kind"
        args := args.push aa[i]! |>.push bb[i]! |>.push hi
      pure <| Lean.mkAppN c.proof args
  modify (·.insert (a, b) h)
  return h

/-- Explicit equality of the two proposition types, followed by Eq.mp.
The resulting ordinary proof term is checked by Lean's kernel. -/
private def originalImageCloseByProofCongruence : Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    let he ← Lean.Meta.getFVarFromUserName `he
    let heType ← Lean.Meta.inferType he
    let goal ← Lean.Elab.Tactic.getMainGoal
    let target ← goal.getType
    let hHEq ← (originalImageProofOwnerHEq heType target).run' {}
    let hEq ← Lean.Meta.mkEqOfHEq hHEq (check := false)
    goal.assign <| Lean.mkApp4 (Lean.mkConst ``Eq.mp [Lean.Level.zero])
      heType target hEq he

/-! Direct Faltings Haar-density increment on the original point insertion.
The determinant scalar is computed from the actual three image rows. The norm
identity is the existing pointDownNorm theorem, not an isometry premise. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open ArithCoh.FiniteHermitian ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
  [FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 0)]
  [FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 1)]
  [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]
  [FiniteDimensional ℂ (pointH C σ (restrictQuot p.val N) 0)]
  (bA0 : Module.Basis (Fin (Module.finrank ℂ (pointH C σ (twistDown p.val N) 0))) ℂ
    (pointH C σ (twistDown p.val N) 0))
  (bB0 : Module.Basis (Fin (Module.finrank ℂ (pointH C σ N 0))) ℂ (pointH C σ N 0))
  (bQ : Module.Basis (Fin (Module.finrank ℂ (pointH C σ (restrictQuot p.val N) 0))) ℂ
    (pointH C σ (restrictQuot p.val N) 0))
  (bA1 : Module.Basis (Fin (Module.finrank ℂ (pointH C σ (twistDown p.val N) 1))) ℂ
    (pointH C σ (twistDown p.val N) 1))
  (bB1 : Module.Basis (Fin (Module.finrank ℂ (pointH C σ N 1))) ℂ (pointH C σ N 1))

/-- The actual finite density scalar, retaining the original Ext connecting map. -/
def originalPointHaarTransitionScalar : ℂ :=
  imageFiveTermInsertionScalar
    (pointInclusion C σ p N 0) (pointRestriction C σ p N 0)
    (pointConnecting C σ p N hN) (pointInclusion C σ p N 1)
    (pointInclusion_zero_injective C σ p N hN)
    (pointInclusion_restriction_exact C σ p N hN 0)
    (pointRestriction_connecting_exact C σ p N hN)
    (pointConnecting_inclusion_exact C σ p N hN)
    (pointInclusion_one_surjective C σ p N hN) bA0 bB0 bQ bA1 bB1

theorem originalPointHaarTransitionScalar_ne_zero :
    originalPointHaarTransitionScalar C σ p N hN bA0 bB0 bQ bA1 bB1 ≠ 0 :=
  imageFiveTermInsertionScalar_ne_zero
    (pointInclusion C σ p N 0) (pointRestriction C σ p N 0)
    (pointConnecting C σ p N hN) (pointInclusion C σ p N 1)
    (pointInclusion_zero_injective C σ p N hN)
    (pointInclusion_restriction_exact C σ p N hN 0)
    (pointRestriction_connecting_exact C σ p N hN)
    (pointConnecting_inclusion_exact C σ p N hN)
    (pointInclusion_one_surjective C σ p N hN) bA0 bB0 bQ bA1 bB1

/-- The two generated smallness witnesses are proofs, not module data. -/
private theorem originalPointHaarSmallProof_eq :
    @HR._proof_4.{0} (complexFibre C σ) =
      @pointLambda._proof_4 K _ _ C σ :=
  Subsingleton.elim _ _

/-- Direct specialization of the checked generic generator, with inferred type. -/
private def originalPointHaarTransition_image_generator :=
  imageFiveTermInsertion_scalar_generator
    (pointInclusion C σ p N 0) (pointRestriction C σ p N 0)
    (pointConnecting C σ p N hN) (pointInclusion C σ p N 1)
    (pointInclusion_zero_injective C σ p N hN)
    (pointInclusion_restriction_exact C σ p N hN 0)
    (pointRestriction_connecting_exact C σ p N hN)
    (pointConnecting_inclusion_exact C σ p N hN)
    (pointInclusion_one_surjective C σ p N hN) bA0 bB0 bQ bA1 bB1

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
/-- Exact evaluation of the original cohomological point insertion. -/
theorem originalPointHaarTransition_generator :
    complexPointCohomologyInsertion C σ p N hN
        (detLineVector bA0 bA1 ⊗ₜ[ℂ] detVector bQ) =
      originalPointHaarTransitionScalar C σ p N hN bA0 bB0 bQ bA1 bB1 •
        detLineVector bB0 bB1 := by
  rw [PointPair.pointInsertion_eq_image C σ p N hN]
  unfold originalPointHaarTransitionScalar
  have he := originalPointHaarTransition_image_generator C σ p N hN bA0 bB0 bQ bA1 bB1
  dsimp only [pointLambda, CohomologyLine, TopExterior, DetLine] at he ⊢
  rw [originalPointHaarSmallProof_eq C σ] at he
  run_tac originalImageCloseByProofCongruence

end ArithCoh.Faltings.RiemannRochConstruction

#check ArithCoh.Faltings.RiemannRochConstruction.originalPointHaarTransition_generator
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalPointHaarTransition_generator
