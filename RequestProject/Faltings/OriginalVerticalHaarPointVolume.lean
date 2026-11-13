import RequestProject.Faltings.OriginalVerticalHaarPointVolumePrefix

/-! Source-only continuation of the exact original vertical determinant action.
Both H0 and inverse-dual H1 are retained. The original complex sheaf-arrow
comparison and common admissible norm are NOT hypotheses or conclusions here. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped TensorProduct Classical
local macro "verticalFrameCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameGeneric%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalGenericOriginalIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameMatrix%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateDeterminant
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameMap%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalGenericMapReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameChange%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsImageRowBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.imageDensity_topDetVector_change)
local macro "unfoldVerticalHaarLowerBasis" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateDeterminant
    `ArithCoh.Faltings.RiemannRochConstruction.verticalOwnLowerBasis)
  `(tactic| delta $n)
local macro "unfoldVerticalPointVolumeElement" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    `ArithCoh.Faltings.RiemannRochConstruction.originalPointVolumeElement)
  `(tactic| delta $n)
local macro "closeVerticalTensorDegreeTransport" : tactic => do
  let owner := Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsOriginalImageGeneratorCongruence `originalImageProofOwnerHEq)
  `(tactic| run_tac Lean.Elab.Tactic.withMainContext do
    let he ← Lean.Meta.getFVarFromUserName `he
    let heType ← Lean.instantiateMVars (← Lean.Meta.whnf (← Lean.Meta.inferType he))
    let heArgs := heType.getAppArgs
    unless heArgs.size == 3 do throwError "Expected exact tensor equality"
    let rhs := heArgs[2]!
    let rhsArgs := rhs.getAppArgs
    unless rhs.getAppFn.isConstOf ``HSMul.hSMul && rhsArgs.size ≥ 2 do
      throwError "Expected the existing scalar tensor RHS"
    let scalarIndex := rhsArgs.size - 2
    let hs ← Lean.Meta.getFVarFromUserName `scalarEquality
    let scalarCongruence ← Lean.Meta.withLocalDeclD `c
        (← Lean.Meta.inferType rhsArgs[scalarIndex]!) fun c => do
      let f ← Lean.Meta.mkLambdaFVars #[c]
        (Lean.mkAppN rhs.getAppFn (rhsArgs.set! scalarIndex c))
      Lean.Meta.mkCongrArg f hs
    let he ← Lean.Meta.mkEqTrans he scalarCongruence
    let ht ← Lean.instantiateMVars (← Lean.Meta.whnf (← Lean.Meta.inferType he))
    let goal ← Lean.Elab.Tactic.getMainGoal
    let target ← Lean.instantiateMVars (← Lean.Meta.whnf (← goal.getType))
    let mut memo : Std.HashMap (Lean.Expr × Lean.Expr) Lean.Expr := {}
    for name in [`degreeZero, `degreeOne, `complexSemiring] do
      let hd ← Lean.Meta.getFVarFromUserName name
      let dt ← Lean.instantiateMVars (← Lean.Meta.whnf (← Lean.Meta.inferType hd))
      let da := dt.getAppArgs
      unless da.size == 3 do throwError "Expected exact literal data equality"
      let forward ← Lean.Meta.mkHEqOfEq hd
      let backward ← Lean.Meta.mkHEqOfEq (← Lean.Meta.mkEqSymm hd)
      memo := memo.insert (da[1]!, da[2]!) forward
      memo := memo.insert (da[2]!, da[1]!) backward
    let ha := ht.getAppArgs
    let ga := target.getAppArgs
    unless ha.size == 3 && ga.size == 3 do
      throwError "Expected exact tensor equality propositions"
    let aliases := #[``ArithCoh.Archimedean.ComplexPointInsertion.CohomologyLine,
      ``ArithCoh.Archimedean.ComplexPointInsertion.pointLambda,
      ``ArithCoh.Archimedean.ComplexPointInsertion.TopExterior,
      ``ArithCoh.FiniteHermitian.DetLine]
    let hc ← Lean.Meta.deltaExpand ha[0]! aliases.contains
    let gc ← Lean.Meta.deltaExpand ga[0]! aliases.contains
    let ht' ← Lean.instantiateMVars (← Lean.Meta.deltaExpand
      (Lean.mkAppN ht.getAppFn #[hc, ha[1]!.headBeta, ha[2]!.headBeta]) aliases.contains)
    let gt' ← Lean.instantiateMVars (← Lean.Meta.deltaExpand
      (Lean.mkAppN target.getAppFn #[gc, ga[1]!, ga[2]!]) aliases.contains)
    let hh ← ($owner:ident ht' gt').run' memo
    let hh ← Lean.Meta.mkEqOfHEq hh (check := false)
    goal.assign <| Lean.mkApp4 (Lean.mkConst ``Eq.mp [Lean.Level.zero])
      ht target hh he)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)
  (N : C.X.Modules) (hN : LocallyRankOne N) (σ : K →+* ℂ)
local notation "M" => originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN
local notation "hM" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim x v hx N hN
local notation "g" q:arg => (verticalFrameGeneric% verticalOriginalGenericIso)
  C hregular hdim x v hx N hN q
local notation "bA" q:arg => (verticalFrameMatrix% verticalOwnLowerBasis)
  C hregular hdim x v hx N hN q
local notation "bB" q:arg => (verticalFrameCoordinates% originalHRBasis) C M hM q
local notation "D" q:arg => (verticalFrameMatrix% verticalOwnMatrix)
  C hregular hdim x v hx N hN q
local notation "eA" q:arg => originalHaarPointScalarExtension C N hN σ q
local notation "eB" q:arg => originalHaarPointScalarExtension C M hM σ q

/-- Actual chi-frame action, with both degrees and the same matrix scalars.
Original sheaf-arrow naturality is the separate identification of this map. -/
theorem originalVerticalHaarPointLambda_volume :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalVerticalHaarPointLambda C hregular hdim x v hx N hN σ
      ((verticalFrameDensity% originalPointVolumeElement) C N hN σ) =
      σ ((D 0).det / (D 1).det) •
        (verticalFrameDensity% originalPointVolumeElement) C M hM σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have htop := originalVerticalHaarPoint_top C hregular hdim x v hx N hN σ 0
  have hdual := originalVerticalHaarPoint_dual C hregular hdim x v hx N hN σ
  unfoldVerticalPointVolumeElement
  dsimp only [originalVerticalHaarPointLambda, detLineVector]
  rw [cohomologyExteriorTransport_tmul]
  simp only [Fin.val_zero, Fin.val_one] at htop hdual ⊢
  have degreeZero : (0 : Fin 2).val = (0 : ℕ) := rfl
  have degreeOne : (1 : Fin 2).val = (1 : ℕ) := rfl
  have complexSemiring : Complex.instSemiring =
      @CommSemiring.toSemiring ℂ Complex.instCommSemiring := rfl
  have he := congrArg₂ (fun a b => TensorProduct.tmul.{0, 0, 0} ℂ a b) htop hdual
  dsimp only at he
  rw [TensorProduct.smul_tmul_smul] at he
  have scalarEquality : σ (D 0).det * (σ (D 1).det)⁻¹ =
      σ ((D 0).det / (D 1).det) := by
    let a : K := (D 0).det
    let b : K := (D 1).det
    exact ((map_div₀ σ a b).trans (div_eq_mul_inv (σ a) (σ b))).symm
  closeVerticalTensorDegreeTransport

#print axioms originalVerticalHaarPointLambda_volume
end ArithCoh.Faltings.RiemannRochConstruction
