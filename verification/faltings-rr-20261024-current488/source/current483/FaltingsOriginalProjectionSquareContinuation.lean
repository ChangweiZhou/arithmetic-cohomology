import FaltingsOriginalProjectionSquare
import FaltingsOriginalImageGenericRows

/-! Checked component actual original B0-to-Q0 square. Uses the retained zero-homology
readback, exact augmented24 equation and original quotient H0 consumer.
No replacement cohomology map or compatibility hypothesis is introduced. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open ArithCoh.DRR.Divisor ArithCoh.CechRes CategoryTheory.Abelian
open ArithCoh.TwistGeneration ArithCoh.Archimedean.ComplexPointInsertion
open scoped TensorProduct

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

/-- Use the existing injective-presentation theorem on the literal sheaf category.
This registers the already constructed instance; it assumes no new resolution. -/
local instance (Z : TopCat.{0}) : EnoughInjectives (Z.Sheaf AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_enoughInjectives Z

/-- Instantiate the existing standard localization on the actual sheaf category,
including the concrete carrier spelling produced by `abelianKernelSequence`. -/
local instance (Z : Type) [TopologicalSpace Z] :
    HasDerivedCategory.{1} (CategoryTheory.Sheaf
      (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0}) :=
  HasDerivedCategory.standard _


local elab "arithmeticStandardOpens" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticStandardOpens_cov" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_cov
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticStandardOpens_affine" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_affine
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticStandardOpens_empty" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_empty
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticSheafCechIso" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSheafCechIso
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticCechH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "embeddingScalarRing" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.embeddingScalarRing
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "embeddingBase" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.embeddingBase
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "embeddingExtension_additive" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.embeddingExtension_additive
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "embeddingExtension_preservesHomology" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.embeddingExtension_preservesHomology
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticEmbeddingCechIso" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechIso
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticEmbeddingCechHomologyIso" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticEmbeddingCech_augmentation" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCech_augmentation
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "complexFibreSheafCechIso" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.complexFibreSheafCechIso
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "complexFibreCechH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticEmbeddingH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticComplexH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticPointH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPointH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "directToOriginalComplexH" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.directToOriginalComplexH
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local macro "arithmeticCechH1_original_cycle_class" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCompleteArithmeticH1Readback
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH1_original_cycle_class)
local macro "arithmeticOriginalInsertionCechClass" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalArithmeticInsertionRepresentative
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalInsertionCechClass)
local macro "originalEmbeddingCycle%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCompleteEmbeddingCycleReadback
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso_original_cycle)
local macro "originalEmbeddingCochain%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCompleteEmbeddingCycleReadback
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso_original_cycle_cochain)
local macro "originalRectangleCycle%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCompleteRectangleH1Readback
    `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH1_original_cycle_class)
local macro "originalPositiveLift%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorLift)
local macro "originalPositiveCochain%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorCochain)
local macro "originalPositiveLift_toCoch%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorLift_toCoch)
local macro "originalDirectRow%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalConnectingDirectRow
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticDirectInsertionRowMorphism)
local macro "originalDirectCoefficient%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalConnectingDirectRow
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticDirectOriginalCoefficient)
local macro "originalSingleApply%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsDirectSingleApply
    `ArithCoh.Faltings.RiemannRochConstruction.originalDirectH_single_apply)
local macro "originalPushforwardAb%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsDirectOriginalChain
    `ArithCoh.Faltings.RiemannRochConstruction.originalModulePushforwardToAb)
local macro "originalFullCycle%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCechNaturality
    `ArithCoh.SerreLambda.fullCechOriginalCycle)

local elab "arithmeticCechH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "complexFibreCechH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticEmbeddingH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticComplexH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticPointH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPointH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local macro "originalZeroSections%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCechNaturality
    `ArithCoh.SerreLambda.fullCechZeroHomologyEquiv_sections)
local macro "originalZeroCycles%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCechNaturality
    `ArithCoh.SerreLambda.fullCechZeroHomologyCycles_π)
local macro "originalCechEqMp_apply%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCompleteRectangleH1Readback
    `ArithCoh.Faltings.RiemannRochConstruction.originalCechEqMp_apply)
local macro "originalReceivingAugmented%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingAugmented
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingAugmented)
local macro "originalReceivingQuotientH0%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientH0
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingQuotientH0)
local macro "deltaOriginalArithmeticCechH0" : tactic => do
  let n := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH0
  `(tactic| delta $(Lean.mkIdent n))
local macro "deltaOriginalComplexCechH0" : tactic => do
  let n := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH0
  `(tactic| delta $(Lean.mkIdent n))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local macro "originalReceivingQuotientH0Class%" : term =>
  return Lean.mkIdent
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingQuotientH0Class
local macro "originalRectangleA%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
    `ArithCoh.Faltings.RiemannRochConstruction.originalRectangleReceivingA)


/- These resolve only the original prefix declarations; no proof is copied. -/
local macro "originalToCoch_zero_section" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
    `ArithCoh.Faltings.RiemannRochConstruction.originalToCoch_zero_section)
local macro "originalH0_section_cycle" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
    `ArithCoh.Faltings.RiemannRochConstruction.originalH0_section_cycle)
local macro "originalH0_mappedCycle_of_augmented" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
    `ArithCoh.Faltings.RiemannRochConstruction.originalH0_mappedCycle_of_augmented)
local macro "originalH0_coefficient_top_cast" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
    `ArithCoh.Faltings.RiemannRochConstruction.originalH0_coefficient_top_cast)
local macro "arithmeticCechH0_original_cycle" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH0_original_cycle)
local macro "complexFibreCechH0_original_cycle" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
    `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH0_original_cycle)
local macro "arithmeticEmbeddingCechHomologyIso_original_zero_cycle" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso_original_zero_cycle)
local macro "arithmeticEmbeddingCechHomologyIso_original_zero_cycle_cochain" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso_original_zero_cycle_cochain)
local macro "arithmeticOriginalProjection_direct_value" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalProjection_direct_value)

/-- The original B0→Q0 square on an arbitrary pure tensor, with augmentation
obtained from qN, dK₀ qN and qN followed by the original restriction. -/
theorem arithmeticOriginalProjectionSquare_tmul
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (z : ℂ) (x : HR (baseHom C.f) N 0) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    PointPair.seqG (baseHom (complexFibreMap C σ))
      (insertionSequence (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 0
      (arithmeticPointH0 C σ N hN (z ⊗ₜ[𝓞 K] x)) =
    arithmeticOriginalQuotientH0 C σ E N hN
      (z ⊗ₜ[𝓞 K] originalImageRestriction C E N x) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  letI := embeddingExtension_additive σ
  letI := embeddingExtension_preservesHomology σ
  let O := arithmeticStandardOpens C
  let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ) O ⊤
  let hcov := RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
    O (arithmeticStandardOpens_cov C) ⊤
  let P := systemCechComplex (RelativeCech.curveSystem C.f N O)
  let B := systemCechComplex (RelativeCech.rectangleSystem C.f
    (complexArithmeticBaseMap K σ) N O ⊤)
  let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
  let ρ := baseAction (baseHom C.f) N
  let ρ' := baseAction
    (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
    (directComplexLine C σ N)
  obtain ⟨y, rfl⟩ := (arithmeticCechH0 C N).surjective x
  obtain ⟨s, rfl⟩ := (ModuleCat.epi_iff_surjective (P.homologyπ 0)).mp inferInstance y
  let sc := HomologicalComplex.cyclesMap (arithmeticSheafCechIso C N).hom 0 s
  let xO := fullCechZeroHomologyEquiv ρ O (arithmeticStandardOpens_cov C)
    ((sheafCechComplex ρ O).homologyπ 0 sc)
  let qN : ArithCoh.CechRes.K O 0 ⟶ modAb N :=
    (k0Iso O).inv ≫ (sec (O.O ∅) (modAb N)).symm (H0AddEquiv (modAb N) (O.O ∅) xO)
  let b := dK O 0 ≫ qN
  let g₀ := (SheafOfModules.toSheaf _).map (insertionSequence E.ι N).g
  let q := qN ≫ g₀
  have hqN : Ext.mk₀ ((k0Iso O).hom ≫ qN) = xO := by
    apply (H0AddEquiv (modAb N) (O.O ∅)).injective
    rw [H0AddEquiv_mk₀]
    dsimp only [qN]
    rw [Iso.hom_inv_id_assoc, ← sec_apply]
    exact (sec (O.O ∅) (modAb N)).apply_symm_apply
      (H0AddEquiv (modAb N) (O.O ∅) xO)
  have hqNco : toCoch O 0 qN = at0 (modAb N) O
      (H0AddEquiv (modAb N) (O.O ∅) xO) := by
    rw [originalToCoch_zero_section]
    dsimp only [qN]
    rw [Iso.hom_inv_id_assoc]
    exact congrArg (at0 (modAb N) O)
      ((sec (O.O ∅) (modAb N)).apply_symm_apply
        (H0AddEquiv (modAb N) (O.O ∅) xO))
  have hbq : b ≫ g₀ = dK O 0 ≫ q := Category.assoc _ _ _
  have hsvalue : (P.iCycles 0 s).val = toCoch O 1 b := by
    have h := congrArg (fun f => (f s).val)
      (HomologicalComplex.cyclesMap_i (arithmeticSheafCechIso C N).hom 0)
    have hid : (originalFullCycle% ρ O 0 sc).val.val = (P.iCycles 0 s).val := h
    have hz := congrArg (fun v : baseCechCycles ρ O 1 => v.val.val)
      (originalH0_section_cycle ρ O (arithmeticStandardOpens_cov C) sc)
    refine hid.symm.trans (hz.symm.trans ?_)
    change (sys (modAb N) O).d (at0 (modAb N) O
      (H0AddEquiv (modAb N) (O.O ∅) xO)) = toCoch O 1 (dK O 0 ≫ qN)
    rw [toCoch_d, hqNco]
  let aσ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z
  let k : (P.sc 0).moduleCatLeftHomologyData.K := (P.sc 0).moduleCatCyclesIso.hom s
  let r : B.cycles 0 :=
    HomologicalComplex.cyclesMap (arithmeticEmbeddingCechIso C σ N hN).hom 0
      (((P.sc 0).moduleCatLeftHomologyData.map F).cyclesIso.inv (aσ ⊗ₜ[𝓞 K] k))
  let sr := HomologicalComplex.cyclesMap (complexFibreSheafCechIso C σ N).hom 0 r
  let rc := originalFullCycle% ρ' O' 0 sr
  have hπk : (P.sc 0).moduleCatHomologyIso.inv
      ((P.sc 0).moduleCatLeftHomologyData.π k) = P.homologyπ 0 s := by
    have h := congrArg (fun f => f k) (P.sc 0).moduleCatCyclesIso_inv_π
    simpa only [ModuleCat.comp_apply, k, Iso.hom_inv_id_apply] using h.symm
  have hkvalue : (P.sc 0).moduleCatLeftHomologyData.i k =
      (⟨toCoch O 1 b, toCoch_conc O 1 b⟩ :
        concentratedCochains (RelativeCech.curveSystem C.f N O) 1) := by
    apply Subtype.ext
    have h := congrArg (fun f => (f s).val) (P.sc 0).moduleCatCyclesIso_hom_i
    exact h.trans hsvalue
  have hrvalue : rc.val.val = originalPositiveCochain% C σ N hN 0 aσ b := by
    have h := congrArg (fun f => (f r).val)
      (HomologicalComplex.cyclesMap_i (complexFibreSheafCechIso C σ N).hom 0)
    have hid : rc.val.val = (B.iCycles 0 r).val := h
    have hi := arithmeticEmbeddingCechHomologyIso_original_zero_cycle_cochain C σ N hN aσ k
    calc
      rc.val.val = (B.iCycles 0 r).val := hid
      _ = ((arithmeticEmbeddingCechIso C σ N hN).hom.f 0
        (aσ ⊗ₜ[𝓞 K] (P.sc 0).moduleCatLeftHomologyData.i k)).val :=
          congrArg Subtype.val hi
      _ = originalPositiveCochain% C σ N hN 0 aσ b := by
        rw [hkvalue]
        rfl
  have hembed := arithmeticEmbeddingCechHomologyIso_original_zero_cycle C σ N hN aσ k
  rw [hπk] at hembed
  have hcomplex : arithmeticComplexH0 C σ N hN
      (z ⊗ₜ[𝓞 K] arithmeticCechH0 C N (P.homologyπ 0 s)) =
      complexFibreCechH0 C σ N (B.homologyπ 0 r) := by
    change complexFibreCechH0 C σ N
      ((arithmeticEmbeddingCechHomologyIso C σ N hN 0).hom
        (aσ ⊗ₜ[𝓞 K] (arithmeticCechH0 C N).symm
          (arithmeticCechH0 C N (P.homologyπ 0 s)))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact congrArg (complexFibreCechH0 C σ N) hembed
  let i := (complexFibreDirectIso C σ).hom
  let Q' := restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)
  let φ := originalDirectRow% C σ E N
  let g := (moduleSheafToAb (directComplexFibre C σ)).map
    ((Scheme.Modules.pushforward i).map
      (insertionSequence (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)).g)
  let f₂ := (moduleSheafToAb (directComplexFibre C σ)).map φ.τ₂
  let f := f₂ ≫ g
  let bp := originalPositiveLift% C σ N hN 0 aσ b
  let aT := originalRectangleA% C σ E N hN aσ q
  have hba : bp ≫ f = dK O' 0 ≫ aT := by
    dsimp only [f]
    rw [← Category.assoc]
    exact originalReceivingAugmented% C σ E N hN aσ q b hbq
  have hr : (originalFullCycle% ρ' O' 0 sr).val.val = toCoch O' 1 bp := by
    rw [originalPositiveLift_toCoch%]
    exact hrvalue
  have hclass := originalH0_mappedCycle_of_augmented ρ'
    (baseAction (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
      (pushforward i Q')) O' hcov sr bp f aT hr hba
  have hrectangle := complexFibreCechH0_original_cycle C σ N r
  have hreceiving : H'map f 0 ⊤
      (arithmeticComplexH0 C σ N hN
        (z ⊗ₜ[𝓞 K] arithmeticCechH0 C N (P.homologyπ 0 s))) =
      (show (modAb (pushforward i Q')).H' 0 ⊤ from
        (arithmeticEmbeddingCech_augmentation C σ) ▸ Ext.mk₀ ((k0Iso O').hom ≫ aT)) := by
    rw [hcomplex, hrectangle]
    exact (originalH0_coefficient_top_cast (arithmeticEmbeddingCech_augmentation C σ) f _).trans
      (congrArg (fun v : (modAb (pushforward i Q')).H' 0 (O'.O ∅) =>
        (show (modAb (pushforward i Q')).H' 0 ⊤ from
          (arithmeticEmbeddingCech_augmentation C σ) ▸ v)) hclass)
  have hx := arithmeticCechH0_original_cycle C N s
  have hq : (show (modAb (restrictQuot E.ι N)).H' 0 ⊤ from
      (arithmeticStandardOpens_empty C) ▸ Ext.mk₀ ((k0Iso O).hom ≫ q)) =
      originalImageRestriction C E N (arithmeticCechH0 C N (P.homologyπ 0 s)) := by
    have hl : H'map g₀ 0 (O.O ∅) xO = Ext.mk₀ ((k0Iso O).hom ≫ q) := by
      rw [← hqN, H'map_apply, Ext.mk₀_comp_mk₀]
      exact congrArg Ext.mk₀ (Category.assoc _ _ _)
    change _ = H'map g₀ 0 ⊤ (arithmeticCechH0 C N (P.homologyπ 0 s))
    have htop : H'map g₀ 0 ⊤
        (show (modAb N).H' 0 ⊤ from (arithmeticStandardOpens_empty C) ▸ xO) =
        (show (modAb (restrictQuot E.ι N)).H' 0 ⊤ from
          (arithmeticStandardOpens_empty C) ▸ H'map g₀ 0 (O.O ∅) xO) :=
      originalH0_coefficient_top_cast (arithmeticStandardOpens_empty C) g₀ xO
    have hlcast := congrArg
      (fun v : (modAb (restrictQuot E.ι N)).H' 0 (O.O ∅) =>
        (show (modAb (restrictQuot E.ι N)).H' 0 ⊤ from
          (arithmeticStandardOpens_empty C) ▸ v)) hl
    exact hlcast.symm.trans
      (htop.symm.trans (congrArg (H'map g₀ 0 ⊤) hx).symm)
  have hd := arithmeticOriginalProjection_direct_value C σ E N
    (arithmeticComplexH0 C σ N hN
      (z ⊗ₜ[𝓞 K] arithmeticCechH0 C N (P.homologyπ 0 s)))
  have hQ := originalReceivingQuotientH0Class% C σ E N hN z q
  have hc := congrArg (closedEmbedding_sheafH'_equiv i.base i.isClosedEmbedding
    (modAb Q') 0 ⊤) hreceiving
  change cohomologyLinearMap (baseHom (complexFibreMap C σ))
    (insertionSequence (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)).g 0
    (directToOriginalComplexH C σ N 0
      (arithmeticComplexH0 C σ N hN
        (z ⊗ₜ[𝓞 K] arithmeticCechH0 C N (P.homologyπ 0 s)))) = _
  exact hd.trans (hc.trans (hQ.trans
    (congrArg (fun v => arithmeticOriginalQuotientH0 C σ E N hN (z ⊗ₜ[𝓞 K] v)) hq)))

theorem arithmeticOriginalProjectionSquare
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    (PointPair.seqG (baseHom (complexFibreMap C σ))
      (insertionSequence (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 0).comp
        (arithmeticPointH0 C σ N hN).toLinearMap =
    (arithmeticOriginalQuotientH0 C σ E N hN).toLinearMap.comp
      ((originalImageRestriction C E N).baseChange ℂ) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  ext t
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearMap.comp_apply, map_zero]
  | add x y hx hy => simp only [LinearMap.comp_apply, map_add, hx, hy]
  | tmul z x =>
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul]
    exact arithmeticOriginalProjectionSquare_tmul C σ E N hN z x

#print axioms arithmeticOriginalProjectionSquare_tmul
#print axioms arithmeticOriginalProjectionSquare
#check @arithmeticOriginalProjectionSquare
end ArithCoh.Faltings.RiemannRochConstruction
