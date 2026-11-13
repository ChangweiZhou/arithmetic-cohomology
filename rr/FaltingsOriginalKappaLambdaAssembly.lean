import FaltingsOriginalProjectionSquareContinuation
import FaltingsOriginalDeltaSquareContinuation
import RequestProject.Faltings.OriginalInsertionLastKernel
import FaltingsRRActualInsertionPointInclusions
import FaltingsRROriginalQuotientH0TmulOriginal07Check
import FaltingsRROriginalCechNaturality
import FaltingsPrimeHorizontalOrderedKernelIso
import RequestProject.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality
import Mathlib.Algebra.FiveLemma
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability

/-! Checked component complete original κ0/κ1 and ordered-kernel λ assembly.
The two original squares are proved in their exact application owners, not
supplied as hypotheses. This exact source passed current486, with its application dependencies bound
by artifact hashes and the mandatory six-name importing audit488. No global κ isomorphism. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.TwistGeneration ArithCoh.SheafCech
open scoped TensorProduct nonZeroDivisors

namespace ArithCoh.Faltings.RiemannRochConstruction
local instance (Z : Type) [TopologicalSpace Z] :
    HasSheafify (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology Z) (D := AddCommGrpCat.{0})
local instance (Z : Type) [TopologicalSpace Z] :
    HasWeakSheafify (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance (Z : TopCat.{0}) : Abelian (Z.Sheaf AddCommGrpCat.{0}) :=
  CategoryTheory.sheafIsAbelian (J := _root_.Opens.grothendieckTopology Z)
    (D := AddCommGrpCat.{0})
local instance (Z : TopCat.{0}) : HasExt.{0} (Z.Sheaf AddCommGrpCat.{0}) :=
  inferInstanceAs (HasExt.{0} (CategoryTheory.Sheaf
    (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0}))

/-- Instantiate the existing standard localization on the actual sheaf category,
including the concrete carrier spelling produced by `abelianKernelSequence`. -/
local instance (Z : Type) [TopologicalSpace Z] :
    HasDerivedCategory.{1} (CategoryTheory.Sheaf
      (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0}) :=
  HasDerivedCategory.standard _


local elab "originalPointH0%" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPointH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "originalPointH1%" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPointH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local macro "originalPointInclusion0%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionPointInclusions
    `ArithCoh.Faltings.RiemannRochConstruction.actualArithmeticPointH0_inclusion)
local macro "originalPointInclusion1%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionPointInclusions
    `ArithCoh.Faltings.RiemannRochConstruction.actualArithmeticPointH1_inclusion)
local macro "originalZeroSections%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCechNaturality
    `ArithCoh.SerreLambda.fullCechZeroHomologyEquiv_sections)
local macro "originalZeroCycles%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCechNaturality
    `ArithCoh.SerreLambda.fullCechZeroHomologyCycles_π)
local macro "originalFullCycle%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCechNaturality
    `ArithCoh.SerreLambda.fullCechOriginalCycle)
local macro "originalH0Exact%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalImageGenericRows
    `ArithCoh.Faltings.RiemannRochConstruction.originalImageH0_exact)
local macro "originalH0Injective%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalImageGenericRows
    `ArithCoh.Faltings.RiemannRochConstruction.originalImageH0_injective)
local macro "originalQDeltaExact%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    `ArithCoh.Faltings.RiemannRochConstruction.actualMiddle_restriction_connecting_exact)
local macro "originalDeltaH1Exact%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionLastKernel
    `ArithCoh.Faltings.RiemannRochConstruction.originalLastH1_exact)
local macro "originalH1Surjective%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionLastKernel
    `ArithCoh.Faltings.RiemannRochConstruction.originalLastH1_surjective)

local macro "originalProjectionSquare%" : term =>
  return Lean.mkIdent
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalProjectionSquare
local macro "originalDeltaSquare_tmul%" : term =>
  return Lean.mkIdent
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalDeltaSquare_tmul

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

private theorem arithmeticOriginalConnectingSquare
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    let S := insertionSequence (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)
    letI := closedImmersion_unit_epi (arithmeticComplexSupportInclusion C σ E)
      (complexLine C σ N) (complexLine_locallyRankOne C σ N hN)
    let hS : S.ShortExact := kernelSequence_shortExact _
    (PointPair.seqδ (baseHom (complexFibreMap C σ)) S hS).comp
      (arithmeticOriginalQuotientH0 C σ E N hN).toLinearMap =
    ((cohomologyLinearMap (baseHom (complexFibreMap C σ))
      (arithmeticOriginalKernelSheafMap C σ E N) 1).comp
      (originalPointH1% C σ (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN)).toLinearMap).comp
      ((originalImageConnecting C E N hN).baseChange ℂ) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI := closedImmersion_unit_epi E.ι N hN
  letI := closedImmersion_unit_epi (arithmeticComplexSupportInclusion C σ E)
    (complexLine C σ N) (complexLine_locallyRankOne C σ N hN)
  dsimp only
  ext t
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearMap.comp_apply, map_zero]
  | add x y hx hy => simp only [LinearMap.comp_apply, map_add, hx, hy]
  | tmul z x =>
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul]
    exact (originalDeltaSquare_tmul% C σ E N hN z x).symm

/-- The induced maps of the actual κ, in degrees zero and one, are bijective
by the two original rows and their actual squares. No global IsIso κ premise. -/
theorem arithmeticOriginalKernelCohomology_bijective
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N) :
    Function.Bijective (cohomologyLinearMap (baseHom (complexFibreMap C σ))
      (arithmeticOriginalKernelSheafMap C σ E N) 0) ∧
    Function.Bijective (cohomologyLinearMap (baseHom (complexFibreMap C σ))
      (arithmeticOriginalKernelSheafMap C σ E N) 1) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  letI : Module.Flat (𝓞 K) ℂ := Module.Flat.trans (𝓞 K) K ℂ
  let A := twistDown E.ι N
  let hA := locallyRankOne_twistDown E.ι N E.cartier hN
  let φ := baseHom (complexFibreMap C σ)
  let q := arithmeticComplexSupportInclusion C σ E
  let M := complexLine C σ N
  letI := closedImmersion_unit_epi q M (complexLine_locallyRankOne C σ N hN)
  let S := insertionSequence q M
  let hS : S.ShortExact := kernelSequence_shortExact _
  letI : Subsingleton (HR φ S.X₃ 1) := arithmeticComplexQuotientH1_subsingleton C σ E N hN
  let eA0 := originalPointH0% C σ A hA
  let eA1 := originalPointH1% C σ A hA
  let eB0 := originalPointH0% C σ N hN
  let eB1 := originalPointH1% C σ N hN
  let eQ := arithmeticOriginalQuotientH0 C σ E N hN
  let κ := arithmeticOriginalKernelSheafMap C σ E N
  let k0 := cohomologyLinearMap φ κ 0
  let k1 := cohomologyLinearMap φ κ 1
  let i0 := k0.comp eA0.toLinearMap
  let i1 := k1.comp eA1.toLinearMap
  let f0 := (originalImageInclusion C E N 0).baseChange ℂ
  let fq := (originalImageRestriction C E N).baseChange ℂ
  let fδ := (originalImageConnecting C E N hN).baseChange ℂ
  let f1 := (originalImageInclusion C E N 1).baseChange ℂ
  let g0 := PointPair.seqF φ S 0
  let gq := PointPair.seqG φ S 0
  let gδ := PointPair.seqδ φ S hS
  let g1 := PointPair.seqF φ S 1
  have sf : g0.comp i0 = eB0.toLinearMap.comp f0 := by
    simpa only [LinearMap.comp_assoc] using (originalPointInclusion0% C σ E N hN).symm
  have sq : gq.comp eB0.toLinearMap = eQ.toLinearMap.comp fq :=
    originalProjectionSquare% C σ E N hN
  have sδ : gδ.comp eQ.toLinearMap = i1.comp fδ :=
    arithmeticOriginalConnectingSquare C σ E N hN
  have sh : g1.comp i1 = eB1.toLinearMap.comp f1 := by
    simpa only [LinearMap.comp_assoc] using (originalPointInclusion1% C σ E N hN).symm
  have hf0 : Function.Exact f0 fq :=
    Module.Flat.lTensor_exact ℂ (originalH0Exact% C E N hN)
  have hfq : Function.Exact fq fδ :=
    Module.Flat.lTensor_exact ℂ (originalQDeltaExact% C E N hN)
  have hfδ : Function.Exact fδ f1 :=
    Module.Flat.lTensor_exact ℂ (originalDeltaH1Exact% C E N hN)
  have hf0inj : Function.Injective f0 :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ)
      (originalImageInclusion C E N 0) (originalH0Injective% C E N hN)
  have hf1surj : Function.Surjective f1 :=
    LinearMap.lTensor_surjective ℂ (originalH1Surjective% C E N hN)
  have hg0 := PointPair.seqFG_exact φ S hS 0
  have hgq := PointPair.seqGδ_exact φ S hS
  have hgδ := PointPair.seqδF_exact φ S hS
  have hg1surj := PointPair.seqF_one_surjective φ S hS
  have hi0 : Function.Bijective i0 :=
    LinearMap.bijective_of_bijective_of_injective_of_left_exact
      f0 fq g0 gq i0 eB0.toLinearMap eQ.toLinearMap sf sq hf0 hg0
      eB0.bijective eQ.injective hf0inj (PointPair.seqF_zero_injective φ S hS)
  have hi1 : Function.Bijective i1 :=
    LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      fq fδ f1 (0 : _ →ₗ[ℂ] Unit) gq gδ g1 (0 : _ →ₗ[ℂ] Unit)
      eB0.toLinearMap eQ.toLinearMap i1 eB1.toLinearMap (0 : Unit →ₗ[ℂ] Unit)
      sq sδ sh (by ext x)
      hfq hfδ (fun y => by simpa using hf1surj y)
      hgq hgδ (fun y => by simpa using hg1surj y)
      eB0.surjective eQ.bijective eB1.bijective (fun _ _ _ => Subsingleton.elim _ _)
  have hk0 : Function.Bijective k0 := by
    constructor
    · intro x y h
      apply eA0.symm.injective
      apply hi0.1
      have hix : i0 (eA0.symm x) = k0 x :=
        congrArg k0 (eA0.apply_symm_apply x)
      have hiy : i0 (eA0.symm y) = k0 y :=
        congrArg k0 (eA0.apply_symm_apply y)
      exact hix.trans (h.trans hiy.symm)
    · intro y
      obtain ⟨x, hx⟩ := hi0.2 y
      exact ⟨eA0 x, hx⟩
  have hk1 : Function.Bijective k1 := by
    constructor
    · intro x y h
      apply eA1.symm.injective
      apply hi1.1
      have hix : i1 (eA1.symm x) = k1 x :=
        congrArg k1 (eA1.apply_symm_apply x)
      have hiy : i1 (eA1.symm y) = k1 y :=
        congrArg k1 (eA1.apply_symm_apply y)
      exact hix.trans (h.trans hiy.symm)
    · intro y
      obtain ⟨x, hx⟩ := hi1.2 y
      exact ⟨eA1 x, hx⟩
  exact ⟨hk0, hk1⟩

/-- The single original bridge required by the finite signed norm constructor,
with the fixed ordered-kernel orientation. No free compatibility hypothesis. -/
def arithmeticOriginalTwistDownOrderedPointLambdaEquiv
    (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    pointLambda C σ (complexLine C σ (twistDown E.ι N)) ≃ₗ[ℂ]
      pointLambda C σ (iteratedKernel (complexFibreMap C σ) (complexLine C σ N)
        (primeHorizontalOrderedPoints C E σ)) := by
  let φ := baseHom (complexFibreMap C σ)
  let κ := arithmeticOriginalKernelSheafMap C σ E N
  let hκ := arithmeticOriginalKernelCohomology_bijective C σ E N hN
  let J := primeHorizontalOrderedKernelIso C E σ (complexLine C σ N)
  exact cohomologyExteriorTransport
    ((LinearEquiv.ofBijective (cohomologyLinearMap φ κ 0) hκ.1).trans
      (cohomologyEquiv φ J 0).symm)
    ((LinearEquiv.ofBijective (cohomologyLinearMap φ κ 1) hκ.2).trans
      (cohomologyEquiv φ J 1).symm)

#print axioms arithmeticOriginalConnectingSquare
#print axioms arithmeticOriginalKernelCohomology_bijective
#print axioms arithmeticOriginalTwistDownOrderedPointLambdaEquiv
#check @arithmeticOriginalKernelCohomology_bijective
#check @arithmeticOriginalTwistDownOrderedPointLambdaEquiv
end ArithCoh.Faltings.RiemannRochConstruction
