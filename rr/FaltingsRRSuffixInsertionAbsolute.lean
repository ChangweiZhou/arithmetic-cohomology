import FaltingsRROriginalSupportEmptyInsertion
import FaltingsRRActualUnitOrderedGreenFactor
import Mathlib.Tactic.LinearCombination

/-! Absolute suffix insertion along the original supported filtration.
The recursively adapted bases are the row-adapted generators; the evaluated
determinant is the actual support evaluation; the ordered Green factor is
recorded, not cancelled against a second line. (Short route: no paired
N-vs-unit theorem.) -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open scoped Classical TensorProduct
local macro "pairedNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
attribute [local instance] primeNormHasExt primeNormPointHasExt primeNormPointInjectives
local notation "f" => complexFibreMap C σ
local notation "φ" => baseHom f
local notation "Pt" => ComplexRationalPoint C σ
local instance : IsProper f := complexFibreMap_isProper C σ
local instance : SmoothOfRelativeDimension 1 f :=
  complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth

/-- The SAME row-adapted generators, starting with the actual empty quotient.
Only equality of the two natural-number sums is used to reindex. -/
def actualRRAdaptedSuffixBasis (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N) :
    (ss : List Pt) → Module.Basis (Fin ss.length) ℂ
      (HR φ (cokernel (iteratedInclusion f N ss)) 0)
  | [] => actualRRSuffixEmptyH0Basis C σ N
  | p :: ss =>
      let a := actualRRSuffixHeadBasis C σ hSmooth N hN p ss
      let b := actualRRAdaptedSuffixBasis N hN ss
      let R := actualRRSuffixH0Row C σ hSmooth N hN p ss
      ((orderedSumBasis a b).map (R.split R.chooseSection)).reindex
        (finCongr (Nat.add_comm 1 ss.length))

local instance (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N) (ss : List Pt) :
    FiniteDimensional ℂ (HR φ (cokernel (iteratedInclusion f N ss)) 0) :=
  (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss).finiteDimensional_of_finite

/-- This is the determinant of the literal support evaluations, not a norm
chosen on the quotient exterior line. -/
def actualRREvaluatedSuffixForm (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (l : ∀ p : Pt, GeometricComplexPointFibre N p.val →ₗ[ℂ] ℂ) (ss : List Pt) :
    TopExterior (HR φ (cokernel (iteratedInclusion f N ss)) 0) →ₗ[ℂ] ℂ :=
  actualRRSuffixTopEvaluation C σ N ss (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss)
    (fun j => l ss[j.val])

/-- The recursively adapted vector is the existing rowExterior value. -/
theorem actualRRAdaptedSuffixBasis_vector_cons
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N) (p : Pt) (ss : List Pt) :
    letI := (actualRRSuffixHeadBasis C σ hSmooth N hN p ss).finiteDimensional_of_finite
    letI := (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss).finiteDimensional_of_finite
    letI := (actualRRAdaptedSuffixBasis C σ hSmooth N hN (p :: ss)).finiteDimensional_of_finite
    topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN (p :: ss)) =
      rowExterior (actualRRSuffixH0Row C σ hSmooth N hN p ss)
        (topDetVector (actualRRSuffixHeadBasis C σ hSmooth N hN p ss) ⊗ₜ[ℂ]
          topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss)) := by
  exact (topDetVector_reindex_finCongr _ _).trans
    (actualRRSuffixRowExterior_topDetVector C σ hSmooth N hN p ss _ _).symm

/-- The exact triangular determinant calculation, now on the SAME suffix
basis and list-indexed evaluation used at every stage of the recursion. -/
theorem actualRREvaluatedSuffixForm_cons
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (l : ∀ p : Pt, GeometricComplexPointFibre N p.val →ₗ[ℂ] ℂ) (p : Pt) (ss : List Pt) :
    ‖actualRREvaluatedSuffixForm C σ hSmooth N hN l (p :: ss)
      (topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN (p :: ss)))‖ =
    ‖l p (actualRRSuffixFibreInclusion C σ N ss p
      (supportedH0PointFibre f p.val p.property (iteratedKernel f N ss)
        (actualRRSuffixHeadBasis C σ hSmooth N hN p ss 0)))‖ *
    ‖actualRREvaluatedSuffixForm C σ hSmooth N hN l ss
      (topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss))‖ := by
  let a := actualRRSuffixHeadBasis C σ hSmooth N hN p ss
  let b := actualRRAdaptedSuffixBasis C σ hSmooth N hN ss
  let b' := actualRRAdaptedSuffixBasis C σ hSmooth N hN (p :: ss)
  let e := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 ss.length))
  let T : Matrix (Fin (p :: ss).length) (Fin (p :: ss).length) ℂ := fun j k =>
    l ((p :: ss)[j.val]) (actualRRSuffixPointEvaluation C σ N (p :: ss)
      ((p :: ss)[j.val]) (List.getElem_mem j.isLt) (b' k))
  have hT : T.submatrix e e =
      actualRRSuffixAdaptedEvaluationMatrix C σ hSmooth N hN p ss a b
        (l p) (fun j => l ss[j.val]) := by
    ext j k
    rcases j with j | j
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp only [T, e, Matrix.submatrix_apply, Equiv.trans_apply,
        finSumFinEquiv_apply_left, finCongr_apply, b', actualRRAdaptedSuffixBasis,
        Module.Basis.reindex_apply, finCongr_symm, Fin.cast_cast, Fin.cast_eq_self,
        actualRRSuffixAdaptedEvaluationMatrix, Fin.val_cast, Fin.val_castAdd, Fin.val_zero,
        List.getElem_cons_zero, a, b]
    · have hidx : ∀ i : Fin ss.length, (p :: ss)[1 + i.val]'(by simp; omega) = ss[i.val] := by
        intro i; simp only [Nat.add_comm 1 i.val, List.getElem_cons_succ]
      simp only [T, e, Matrix.submatrix_apply, Equiv.trans_apply,
        finSumFinEquiv_apply_right, finCongr_apply, b', actualRRAdaptedSuffixBasis,
        Module.Basis.reindex_apply, finCongr_symm, Fin.cast_cast, Fin.cast_eq_self,
        actualRRSuffixAdaptedEvaluationMatrix, Fin.val_cast, Fin.val_natAdd, a, b]
      have key : ∀ (q q' : Pt) (hqq : q = q') (hq : q ∈ p :: ss) (hq' : q' ∈ p :: ss)
          (v : HR φ (cokernel (iteratedInclusion f N (p :: ss))) 0),
          l q (actualRRSuffixPointEvaluation C σ N (p :: ss) q hq v) =
            l q' (actualRRSuffixPointEvaluation C σ N (p :: ss) q' hq' v) := by
        intro q q' hqq _ _ v; subst hqq; rfl
      exact key _ _ (hidx j) _ _ _
  have hd := Matrix.det_submatrix_equiv_self e T
  rw [hT] at hd
  change ‖originalEvaluatedTopForm b' _ (topDetVector b')‖ = _
  rw [originalEvaluatedTopForm_topDetVector]
  change ‖T.det‖ = _
  rw [← hd, actualRRSuffixAdaptedEvaluationMatrix_det_norm]
  congr 2
  rw [actualRREvaluatedSuffixForm, actualRRSuffixTopEvaluation_topDetVector]

/-- Stored coordinate/coefficient data evaluated as a linear coordinate. -/
def actualRRWeightedPointCoordinate
    {N : (complexFibre C σ).Modules} (p : Pt)
    (c : GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ) (w : ℝ) :
    GeometricComplexPointFibre N p.val →ₗ[ℂ] ℂ :=
  (w : ℂ)⁻¹ • c.toLinearMap

/-- Literal existing weighted-core norm, not a metric compatibility premise. -/
theorem actualRRWeightedPointCoordinate_norm
    {N : (complexFibre C σ).Modules} (p : Pt)
    (c : GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (w : ℝ) (hw : 0 < w) (x : GeometricComplexPointFibre N p.val) :
    coreNorm (geometricFibreWeightedHermitianCore N p.val c w hw) x =
      ‖actualRRWeightedPointCoordinate C σ p c w x‖ := by
  have hn := geometricFibreWeightedHermitianCore_norm N p.val c w hw x
  change coreNorm (geometricFibreWeightedHermitianCore N p.val c w hw) x = ‖c x‖ / w at hn
  rw [hn]
  simp only [actualRRWeightedPointCoordinate, LinearMap.smul_apply,
    LinearEquiv.coe_coe, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hw, div_eq_mul_inv, mul_comm]

local instance : TopologicalSpace Pt := complexRationalPointTopology C σ
variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

open Lean Meta in
/-- First-order matching that only assigns still-unassigned metavariables and
never unfolds anything; mismatches are ignored (the kernel checks the result). -/
partial def siaMatchAssign (pat e : Expr) : MetaM Unit := do
  let pat ← instantiateMVars pat
  unless pat.hasExprMVar do return
  let e := e.headBeta.consumeMData
  match pat with
  | .mvar m =>
      unless ← m.isAssigned do m.assign e
  | .app .. =>
      let pf := pat.getAppFn
      let ef := e.getAppFn
      if pf.isConst && ef.isConst && pf.constName! == ef.constName! &&
          pat.getAppNumArgs == e.getAppNumArgs then
        for (x, y) in pat.getAppArgs.zip e.getAppArgs do
          siaMatchAssign x y
  | _ => pure ()

/-- Strip leading `let`s and metadata (instantiating the bound values). -/
partial def siaTopZeta : Lean.Expr → Lean.Expr
  | .letE _ _ v b _ => siaTopZeta (b.instantiate1 v)
  | .mdata _ e => siaTopZeta e
  | e => e

open Lean Elab Tactic Meta in
/-- `sia_close lem h₁ … hₙ` closes the goal by `lem h₁ … hₙ`, reading the implicit
arguments of `lem` off the hypothesis and goal types by syntactic matching
only. The elaborator's unifier is skipped; the kernel checks the term. -/
elab "sia_close " lem:ident hs:(ppSpace colGt term:max)* : tactic => withMainContext do
  let g ← getMainGoal
  let c ← realizeGlobalConstNoOverloadWithInfo lem
  let ci ← getConstInfo c
  let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
  let fn := mkConst c us
  let (ms, _, concl) ← forallMetaTelescopeReducing (← inferType fn)
  let hes ← hs.mapM fun t => do
    let e ← Term.elabTerm t none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let nImp := ms.size - hes.size
  for i in [0:hes.size] do
    let m := ms[nImp + i]!
    m.mvarId!.assign hes[i]!
    siaMatchAssign (← inferType m)
      (siaTopZeta (← zetaReduce (← instantiateMVars (← inferType hes[i]!))))
  siaMatchAssign concl (siaTopZeta (← zetaReduce (← instantiateMVars (← g.getType))))
  let e ← instantiateMVars (mkAppN fn ms)
  if e.hasExprMVar then
    let bad ← (List.range nImp).filterM fun i => do
      return (← instantiateMVars ms[i]!).hasExprMVar
    throwError "sia_close: unassigned implicit arguments {bad} in {e}"
  g.assign e
  replaceMainGoal []

open Lean Elab Tactic Meta in
/-- Close the goal with a term whose agreement with the goal is checked by the
kernel only (the elaborator's unifier is skipped for the final comparison). -/
elab "sia_kernel_exact " t:term : tactic => withMainContext do
  let g ← getMainGoal
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "sia_kernel_exact: term has metavariables"
  g.assign e
  replaceMainGoal []

private theorem sia_nil_algebra {X Y G : ℝ} {F : ℂ} (h : X = Y) (hF : F = 1) (hG : G = 1) :
    X = Y * ‖F‖ * G := by
  rw [h, hF, hG, norm_one, mul_one, mul_one]

theorem sia_smul_algebra {X0 X1 X2 X3 r D F G F' F'' : ℝ}
    (e1 : X0 = X1) (e2 : X1 = X2) (e3 : X2 = r * X3) (h : X3 = D * F * G) (e4 : F' = F'')
    (e5 : F'' = r * F) : X0 = D * F' * G := by
  rw [e1, e2, e3, h, e4, e5]
  ring

theorem sia_cons_algebra {X0 X1 X2 X3 Y F G D κ l q F' G' : ℝ}
    (e1 : X0 = X1) (e2 : X1 = X2) (e3 : X2 = X3) (h : X3 = Y * F * G) (hn : Y = D * κ)
    (hg : κ = l * q) (hF : F' = l * F) (hG : G' = q * G) : X0 = D * F' * G' := by
  rw [e1, e2, e3, h, hn, hg, hF, hG]
  ring

set_option maxHeartbeats 1000000 in
/-- Absolute original insertion on the recursively adapted generator, for any
suffix core family whose point norms are read by the linear coordinates `L`. -/
theorem actualRRSuffixInsertion_absolute_core
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (cN : ∀ q : Pt, InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val))
    (L : ∀ q : Pt, GeometricComplexPointFibre N q.val →ₗ[ℂ] ℂ)
    (hL : ∀ q x, coreNorm (cN q) x = ‖L q x‖)
    (η : (pairedNorm% actualRRNormPacket) C σ N)
    (ss : List Pt) (hss : ss.Nodup)
    (z : pointLambda C σ (iteratedKernel f N ss)) :
    η.val (actualRRSuffixInsertion C σ hSmooth N hN ss
        (z ⊗ₜ[ℂ] topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss))) =
      ((pairedNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected N hN cN η ss hss).val z *
        ‖actualRREvaluatedSuffixForm C σ hSmooth N hN L ss
          (topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss))‖ *
        actualRRUnitOrderedGreenFactor C σ hSmooth P A hConnected ss := by
  letI : SmoothOfRelativeDimension 1 f := complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  induction ss with
  | nil =>
      have h0 := congrArg η.val (actualRRSuffixInsertion_empty C σ N hSmooth hN z)
      have h1 : actualRREvaluatedSuffixForm C σ hSmooth N hN L []
          (topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN [])) = 1 := by
        rw [actualRREvaluatedSuffixForm, actualRRSuffixTopEvaluation_topDetVector]
        exact Matrix.det_fin_zero
      have hg0 := actualRRUnitOrderedGreenFactor_nil C σ hSmooth P A hConnected
      sia_close sia_nil_algebra h0 h1 hg0
  | cons p ss ih =>
      have hs := (List.nodup_cons.mp hss).2
      have hp := (List.nodup_cons.mp hss).1
      let NN := iteratedKernel f N ss
      let hNN := iteratedKernel_locallyRankOne f N hN ss
      letI : FiniteDimensional ℂ (pointH C σ NN 0) :=
        complexFibre_line_cohomology_finite C σ NN hNN 0
      letI : FiniteDimensional ℂ (pointH C σ NN 1) :=
        complexFibre_line_cohomology_finite C σ NN hNN 1
      let v := supportedH0PointFibre f p.val p.property NN
        (actualRRSuffixHeadBasis C σ hSmooth N hN p ss 0)
      let κc := (pairedNorm% actualRRDistinctSuffixPointCore)
        C σ hSmooth P A hConnected N cN ss p hp
      let ηT := (pairedNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected N hN cN η ss hs
      let z' := complexPointGeometricInsertion C σ p NN hNN (z ⊗ₜ[ℂ] v)
      have h := ih hs z'
      have hn := pointDownNorm_isometry C σ p NN hNN ηT.val (coreNorm κc) ηT.property.1
        (coreNorm_smul _) (ActualDoubleDownNorm.coreNorm_pos _) z v
      have hg := (actualRRSuffixGreenAbsolute C σ hSmooth P A hConnected N cN ss p hp v).trans
        (congrArg (· * _) (hL p _))
      have hvec := actualRRAdaptedSuffixBasis_vector_cons C σ hSmooth N hN p ss
      have hcons := actualRRSuffixInsertion_norm_cons C σ hSmooth N hN p ss η.val η.property.1 z
        (topDetVector (actualRRSuffixHeadBasis C σ hSmooth N hN p ss))
        (topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss))
      have hfib := actualRRSuffixHeadBasis_fibre C σ hSmooth N hN p ss
        (actualRRSuffixHeadBasis C σ hSmooth N hN p ss)
      have hform := actualRREvaluatedSuffixForm_cons C σ hSmooth N hN L p ss
      have hG := actualRRUnitOrderedGreenFactor_cons C σ hSmooth P A hConnected p ss
      have e1 := congrArg (fun t => η.val (actualRRSuffixInsertion C σ hSmooth N hN (p :: ss)
        (z ⊗ₜ[ℂ] t))) hvec
      have e3 := congrArg (fun t => η.val (actualRRSuffixInsertion C σ hSmooth N hN ss
        (complexPointGeometricInsertion C σ p NN hNN (z ⊗ₜ[ℂ] t) ⊗ₜ[ℂ]
          topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss)))) hfib
      sia_close sia_cons_algebra e1 hcons e3 h hn hg hform hG

/-- Absolute original insertion on the same recursively adapted generator. -/
theorem actualRRSuffixInsertion_absolute_basis
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (c : ∀ p : Pt, GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (w : Pt → ℝ) (hw : ∀ p, 0 < w p)
    (η : (pairedNorm% actualRRNormPacket) C σ N)
    (ss : List Pt) (hss : ss.Nodup)
    (z : pointLambda C σ (iteratedKernel f N ss)) :
    let CN := fun p : Pt => geometricFibreWeightedHermitianCore N p.val (c p) (w p) (hw p)
    let L := fun p : Pt => actualRRWeightedPointCoordinate C σ p (c p) (w p)
    let down := (pairedNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected N hN CN η ss hss
    let u := topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss)
    η.val (actualRRSuffixInsertion C σ hSmooth N hN ss (z ⊗ₜ[ℂ] u)) =
      down.val z * ‖actualRREvaluatedSuffixForm C σ hSmooth N hN L ss u‖ *
        actualRRUnitOrderedGreenFactor C σ hSmooth P A hConnected ss := by
  intro CN L down u
  sia_kernel_exact actualRRSuffixInsertion_absolute_core C σ hSmooth P A hConnected N hN CN L
    (fun q x => actualRRWeightedPointCoordinate_norm C σ q (c q) (w q) (hw q) x) η ss hss z

/-- Arbitrary quotient exterior vector, including each retained original
arithmetic frame. Only exterior linearity extends the same generator proof. -/
theorem actualRRSuffixInsertion_absolute
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (c : ∀ p : Pt, GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (w : Pt → ℝ) (hw : ∀ p, 0 < w p)
    (η : (pairedNorm% actualRRNormPacket) C σ N)
    (ss : List Pt) (hss : ss.Nodup)
    (z : pointLambda C σ (iteratedKernel f N ss))
    (u : TopExterior (HR φ (cokernel (iteratedInclusion f N ss)) 0)) :
    let CN := fun p : Pt => geometricFibreWeightedHermitianCore N p.val (c p) (w p) (hw p)
    let L := fun p : Pt => actualRRWeightedPointCoordinate C σ p (c p) (w p)
    let down := (pairedNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected N hN CN η ss hss
    η.val (actualRRSuffixInsertion C σ hSmooth N hN ss (z ⊗ₜ[ℂ] u)) =
      down.val z * ‖actualRREvaluatedSuffixForm C σ hSmooth N hN L ss u‖ *
        actualRRUnitOrderedGreenFactor C σ hSmooth P A hConnected ss := by
  intro CN L down
  obtain ⟨a, rfl⟩ := topDetVector_spans (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss) u
  let t := topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss)
  let ins := actualRRSuffixInsertion C σ hSmooth N hN ss
  let form := actualRREvaluatedSuffixForm C σ hSmooth N hN L ss
  have h := actualRRSuffixInsertion_absolute_basis C σ hSmooth P A hConnected N hN c w hw η ss hss z
  have e1 := congrArg (fun x => η.val (ins x)) (TensorProduct.tmul_smul a z t)
  have e2 := congrArg η.val (ins.map_smul a (z ⊗ₜ[ℂ] t))
  have e3 := η.property.1 a (ins (z ⊗ₜ[ℂ] t))
  have e4 := congrArg norm (form.map_smul a t)
  have e5 := norm_smul a (form t)
  sia_close sia_smul_algebra e1 e2 e3 h e4 e5

end ArithCoh.Faltings.RiemannRochConstruction
