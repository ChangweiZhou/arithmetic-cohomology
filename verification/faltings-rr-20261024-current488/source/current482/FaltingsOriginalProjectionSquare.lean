import FaltingsOriginalDeltaSquareContinuation
import FaltingsOriginalCompleteArithmeticH1Readback
import FaltingsOriginalCompleteEmbeddingCycleReadback
import FaltingsOriginalReceivingAugmented
import FaltingsOriginalReceivingQuotientH0
import FaltingsOriginalPositiveTensorLifts
import FaltingsOriginalConnectingDirectRow
import FaltingsDirectSingleApply
import RequestProject.TwistGeneration.KernelLinearSequencesCore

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

/-- The degree-zero free resolution arrow is its original global section. -/
private theorem originalToCoch_zero_section
    {X : TopCat.{0}} {ι : Type} [LinearOrder ι] [Fintype ι]
    (O : OpenSys X ι) {F : X.Sheaf AddCommGrpCat.{0}}
    (q : ArithCoh.CechRes.K O 0 ⟶ F) :
    toCoch O 0 q = at0 F O (sec (O.O ∅) F ((k0Iso O).hom ≫ q)) := by
  funext I
  by_cases hI : I = ∅
  · subst I
    rw [toCoch_pos O 0 q ∅ (by simp)]
    change sec (O.O ∅) F ((k0Iso O).hom ≫ q) =
      at0 F O (sec (O.O ∅) F ((k0Iso O).hom ≫ q)) ∅
    simpa only [at0, if_pos rfl] using
      ((sys F O).ρ_id ∅ (sec (O.O ∅) F ((k0Iso O).hom ≫ q))).symm
  · rw [toCoch_conc O 0 q I (by simpa using hI)]
    exact (at0_conc F O _ I (by simpa using hI)).symm

/-- Use the accepted original zero-homology sections and cycles formulas. -/
private theorem originalH0_section_cycle
    {X : TopCat.{0}} {ι : Type} [LinearOrder ι] [Fintype ι]
    {R : Type} [CommRing R] {F : X.Sheaf AddCommGrpCat.{0}}
    [EnoughInjectives (X.Sheaf AddCommGrpCat.{0})]
    (ρ : SheafRAction R F) (O : OpenSys X ι)
    (hcov : O.O ∅ ≤ ⨆ k, O.O {k})
    (c : (sheafCechComplex ρ O).cycles 0) :
    fullCechSectionCocycle ρ O
      (H0AddEquiv F (O.O ∅)
        (fullCechZeroHomologyEquiv ρ O hcov ((sheafCechComplex ρ O).homologyπ 0 c))) =
      originalFullCycle% ρ O 0 c := by
  rw [originalZeroSections%]
  change (fullCechSectionsEquiv ρ O hcov)
    ((fullCechSectionsEquiv ρ O hcov).symm _) = _
  rw [LinearEquiv.apply_symm_apply, originalZeroCycles%]

/-- The exact degree-zero receiver: an actual augmented equation identifies
its class under the existing full zero-homology map. -/
private theorem originalH0_mappedCycle_of_augmented
    {X : TopCat.{0}} {ι : Type} [LinearOrder ι] [Fintype ι]
    {R : Type} [CommRing R] {F G : X.Sheaf AddCommGrpCat.{0}}
    [EnoughInjectives (X.Sheaf AddCommGrpCat.{0})]
    (ρ : SheafRAction R F) (ρG : SheafRAction R G) (O : OpenSys X ι)
    (hcov : O.O ∅ ≤ ⨆ k, O.O {k})
    (r : (sheafCechComplex ρ O).cycles 0)
    (b : ArithCoh.CechRes.K O 1 ⟶ F) (f : F ⟶ G)
    (q : ArithCoh.CechRes.K O 0 ⟶ G)
    (hr : (originalFullCycle% ρ O 0 r).val.val = toCoch O 1 b)
    (hba : b ≫ f = dK O 0 ≫ q) :
    H'map f 0 (O.O ∅)
      (fullCechZeroHomologyEquiv ρ O hcov ((sheafCechComplex ρ O).homologyπ 0 r)) =
      Ext.mk₀ ((k0Iso O).hom ≫ q) := by
  apply (H0AddEquiv G (O.O ∅)).injective
  rw [H'map_apply, H0AddEquiv_comp_mk₀, H0AddEquiv_mk₀]
  apply (fullCechSectionsEquiv ρG O hcov).injective
  apply Subtype.ext
  apply Subtype.ext
  change (sys G O).d (at0 G O (f.val.app (op (O.O ∅)) _)) =
    (sys G O).d (at0 G O (sec (O.O ∅) G ((k0Iso O).hom ≫ q)))
  rw [at0_map, d_mapCochain]
  have hc := congrArg (fun v : baseCechCycles ρ O 1 => v.val.val)
    (originalH0_section_cycle ρ O hcov r)
  change (sys F O).d (at0 F O _) = (originalFullCycle% ρ O 0 r).val.val at hc
  rw [hc, hr, ← toCoch_comp, hba, toCoch_d, originalToCoch_zero_section]

/-- Equality transport in degree zero only; no new cohomology comparison. -/
private theorem originalH0_coefficient_top_cast
    {X : TopCat.{0}} {F G : X.Sheaf AddCommGrpCat.{0}}
    {U : TopologicalSpace.Opens X} (h : U = ⊤) (f : F ⟶ G)
    (x : F.H' 0 U) :
    H'map f 0 ⊤ (show F.H' 0 ⊤ from h ▸ x) =
      (show G.H' 0 ⊤ from h ▸ H'map f 0 U x) := by
  cases h
  rfl

private theorem arithmeticCechH0_original_cycle
    (L : C.X.Modules)
    (c : (systemCechComplex (RelativeCech.curveSystem C.f L
      (arithmeticStandardOpens C))).cycles 0) :
    arithmeticCechH0 C L
      ((systemCechComplex (RelativeCech.curveSystem C.f L
        (arithmeticStandardOpens C))).homologyπ 0 c) =
    (show (modAb L).H' 0 ⊤ from (arithmeticStandardOpens_empty C) ▸
      fullCechZeroHomologyEquiv (baseAction (baseHom C.f) L) (arithmeticStandardOpens C)
        (arithmeticStandardOpens_cov C)
        ((sheafCechComplex (baseAction (baseHom C.f) L) (arithmeticStandardOpens C)).homologyπ 0
          (HomologicalComplex.cyclesMap (arithmeticSheafCechIso C L).hom 0 c))) := by
  let O := arithmeticStandardOpens C
  let ρ := baseAction (baseHom C.f) L
  let A := systemCechComplex (RelativeCech.curveSystem C.f L O)
  let B := sheafCechComplex ρ O
  let d := HomologicalComplex.cyclesMap (arithmeticSheafCechIso C L).hom 0 c
  have hπ : (HomologicalComplex.homologyMapIso (arithmeticSheafCechIso C L) 0).toLinearEquiv
      (A.homologyπ 0 c) = B.homologyπ 0 d := by
    simpa only [Iso.toLinearEquiv_apply, HomologicalComplex.homologyMapIso_hom] using
      congrArg (fun v => v c)
        (HomologicalComplex.homologyπ_naturality (arithmeticSheafCechIso C L).hom 0)
  have hcast := originalCechEqMp_apply% ρ 0 (arithmeticStandardOpens_empty C)
    (show ((A.homology 0) ≃ₗ[_] RH ρ 0 (O.O ∅)) =
        ((A.homology 0) ≃ₗ[_] RH ρ 0 ⊤) from
      congrArg (fun U => (A.homology 0) ≃ₗ[_] RH ρ 0 U)
        (arithmeticStandardOpens_empty C))
    ((HomologicalComplex.homologyMapIso (arithmeticSheafCechIso C L) 0).toLinearEquiv.trans
      (fullCechZeroHomologyEquiv ρ O (arithmeticStandardOpens_cov C)))
    (A.homologyπ 0 c)
  dsimp only [LinearEquiv.trans_apply] at hcast
  rw [hπ] at hcast
  deltaOriginalArithmeticCechH0
  exact hcast

private theorem complexFibreCechH0_original_cycle
    (L : C.X.Modules)
    (c : (systemCechComplex (RelativeCech.rectangleSystem C.f
      (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)).cycles 0) :
    complexFibreCechH0 C σ L
      ((systemCechComplex (RelativeCech.rectangleSystem C.f
        (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)).homologyπ 0 c) =
    (show (modAb (directComplexLine C σ L)).H' 0 ⊤ from
      (arithmeticEmbeddingCech_augmentation C σ) ▸
        fullCechZeroHomologyEquiv
          (baseAction (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
            (directComplexLine C σ L))
          (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
            (arithmeticStandardOpens C) ⊤)
          (RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
            (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) ⊤)
          ((sheafCechComplex
            (baseAction (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
              (directComplexLine C σ L))
            (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
              (arithmeticStandardOpens C) ⊤)).homologyπ 0
            (HomologicalComplex.cyclesMap (complexFibreSheafCechIso C σ L).hom 0 c))) := by
  let M := directComplexLine C σ L
  let O := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
    (arithmeticStandardOpens C) ⊤
  let ρ := baseAction
    (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom M
  let hcov := RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
    (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) ⊤
  let A := systemCechComplex (RelativeCech.rectangleSystem C.f
    (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)
  let B := sheafCechComplex ρ O
  let d := HomologicalComplex.cyclesMap (complexFibreSheafCechIso C σ L).hom 0 c
  have hπ : (HomologicalComplex.homologyMapIso (complexFibreSheafCechIso C σ L) 0).toLinearEquiv
      (A.homologyπ 0 c) = B.homologyπ 0 d := by
    simpa only [Iso.toLinearEquiv_apply, HomologicalComplex.homologyMapIso_hom] using
      congrArg (fun v => v c)
        (HomologicalComplex.homologyπ_naturality (complexFibreSheafCechIso C σ L).hom 0)
  have hcast := originalCechEqMp_apply% ρ 0
    (arithmeticEmbeddingCech_augmentation C σ)
    (show ((A.homology 0) ≃ₗ[_] RH ρ 0 (O.O ∅)) =
        ((A.homology 0) ≃ₗ[_] RH ρ 0 ⊤) from
      congrArg (fun U => (A.homology 0) ≃ₗ[_] RH ρ 0 U)
        (arithmeticEmbeddingCech_augmentation C σ))
    ((HomologicalComplex.homologyMapIso (complexFibreSheafCechIso C σ L) 0).toLinearEquiv.trans
      (fullCechZeroHomologyEquiv ρ O hcov))
    (A.homologyπ 0 c)
  dsimp only [LinearEquiv.trans_apply] at hcast
  rw [hπ] at hcast
  deltaOriginalComplexCechH0
  exact hcast

/-- The existing scalar-extension comparison on the literal quotient class of
an original Cech cocycle. Its image cycle is built with the SAME preservation
isomorphism used in arithmeticEmbeddingCechHomologyIso, not an extra comparison. -/
private theorem arithmeticEmbeddingCechHomologyIso_original_zero_cycle
    (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
    letI := embeddingExtension_additive σ
    letI := embeddingExtension_preservesHomology σ
    let A := systemCechComplex (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C))
    let B := systemCechComplex (RelativeCech.rectangleSystem C.f
      (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)
    let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
    ∀ (a : embeddingScalarRing) (c : (A.sc 0).moduleCatLeftHomologyData.K),
      (arithmeticEmbeddingCechHomologyIso C σ L hL 0).hom
        (a ⊗ₜ[𝓞 K] (A.sc 0).moduleCatHomologyIso.inv
          ((A.sc 0).moduleCatLeftHomologyData.π c)) =
        B.homologyπ 0
          (HomologicalComplex.cyclesMap (arithmeticEmbeddingCechIso C σ L hL).hom 0
            (((A.sc 0).moduleCatLeftHomologyData.map F).cyclesIso.inv
              (a ⊗ₜ[𝓞 K] c))) := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  letI := embeddingExtension_additive σ
  letI := embeddingExtension_preservesHomology σ
  let A := systemCechComplex (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C))
  let B := systemCechComplex (RelativeCech.rectangleSystem C.f
    (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)
  let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
  let h := (A.sc 0).moduleCatLeftHomologyData
  dsimp only
  intro a c
  have hh : F.map (A.sc 0).moduleCatHomologyIso.inv ≫
      ((A.sc 0).mapHomologyIso F).inv = (h.map F).homologyIso.inv := by
    rw [h.mapHomologyIso_eq F]
    simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv]
    rw [← Category.assoc, ← Functor.map_comp]
    change F.map ((A.sc 0).moduleCatHomologyIso.inv ≫
      (A.sc 0).moduleCatHomologyIso.hom) ≫ _ = _
    rw [Iso.inv_hom_id, CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]
  have hπ := congrArg (fun v => v (a ⊗ₜ[𝓞 K] c))
    (h.map F).π_comp_homologyIso_inv
  change (h.map F).homologyIso.inv (a ⊗ₜ[𝓞 K] h.π c) =
    ((A.sc 0).map F).homologyπ ((h.map F).cyclesIso.inv (a ⊗ₜ[𝓞 K] c)) at hπ
  change HomologicalComplex.homologyMap (arithmeticEmbeddingCechIso C σ L hL).hom 0
    (((F.map (A.sc 0).moduleCatHomologyIso.inv) ≫
      ((A.sc 0).mapHomologyIso F).inv) (a ⊗ₜ[𝓞 K] h.π c)) = _
  rw [hh]
  have hπmap := congrArg
    (fun y => HomologicalComplex.homologyMap (arithmeticEmbeddingCechIso C σ L hL).hom 0 y) hπ
  have hn := congrArg (fun v => v ((h.map F).cyclesIso.inv (a ⊗ₜ[𝓞 K] c)))
    (HomologicalComplex.homologyπ_naturality (arithmeticEmbeddingCechIso C σ L hL).hom 0)
  exact hπmap.trans hn

/-- The same target cycle has exactly the accepted original cochain tensor
image as its underlying cocycle. No scalar or alternative map is inserted. -/
private theorem arithmeticEmbeddingCechHomologyIso_original_zero_cycle_cochain
    (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
    letI := embeddingExtension_additive σ
    letI := embeddingExtension_preservesHomology σ
    let A := systemCechComplex (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C))
    let B := systemCechComplex (RelativeCech.rectangleSystem C.f
      (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)
    let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
    ∀ (a : embeddingScalarRing) (c : (A.sc 0).moduleCatLeftHomologyData.K),
      B.iCycles 0
        (HomologicalComplex.cyclesMap (arithmeticEmbeddingCechIso C σ L hL).hom 0
          (((A.sc 0).moduleCatLeftHomologyData.map F).cyclesIso.inv
            (a ⊗ₜ[𝓞 K] c))) =
      (arithmeticEmbeddingCechIso C σ L hL).hom.f 0
        (a ⊗ₜ[𝓞 K] (A.sc 0).moduleCatLeftHomologyData.i c) := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  letI := embeddingExtension_additive σ
  letI := embeddingExtension_preservesHomology σ
  let A := systemCechComplex (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C))
  let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
  let h := (A.sc 0).moduleCatLeftHomologyData
  dsimp only
  intro a c
  have hi := congrArg (fun v => v (a ⊗ₜ[𝓞 K] c))
    (h.map F).cyclesIso_inv_comp_iCycles
  have hn := congrArg (fun v => v ((h.map F).cyclesIso.inv (a ⊗ₜ[𝓞 K] c)))
    (HomologicalComplex.cyclesMap_i (arithmeticEmbeddingCechIso C σ L hL).hom 0)
  exact hn.trans (congrArg ((arithmeticEmbeddingCechIso C σ L hL).hom.f 0) hi)


/-- Exact projection after the retained direct-to-original comparison. -/
private theorem arithmeticOriginalProjection_direct_value
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules)
    (x : HR (baseHom (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)))
      (directComplexLine C σ N) 0) :
    cohomologyLinearMap (baseHom (complexFibreMap C σ))
      (insertionSequence (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)).g 0
      (directToOriginalComplexH C σ N 0 x) =
    closedEmbedding_sheafH'_equiv (complexFibreDirectIso C σ).hom.base
      (complexFibreDirectIso C σ).hom.isClosedEmbedding
      (modAb (restrictQuot (arithmeticComplexSupportInclusion C σ E)
        (complexLine C σ N))) 0 ⊤
      (H'map (((moduleSheafToAb (directComplexFibre C σ)).map
        (originalDirectRow% C σ E N).τ₂) ≫
          (moduleSheafToAb (directComplexFibre C σ)).map
            ((Scheme.Modules.pushforward (complexFibreDirectIso C σ).hom).map
              (insertionSequence (arithmeticComplexSupportInclusion C σ E)
                (complexLine C σ N)).g)) 0 ⊤ x) := by
  let i := (complexFibreDirectIso C σ).hom
  let a := ((Scheme.Modules.restrictFunctorIsoPullback i).app
    (directComplexLine C σ N) ≪≫ complexLineDirectBaseChangeIso C σ N).hom
  let g := (insertionSequence (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)).g
  let η := (Scheme.Modules.restrictAdjunction i).unit.app (directComplexLine C σ N)
  have hn := closedEmbedding_sheafH'_equiv_naturality i.base i.isClosedEmbedding
    ((SheafOfModules.toSheaf _).map (a ≫ g)) 0 ⊤
    (H'map ((SheafOfModules.toSheaf _).map η) 0 ⊤ x)
  rw [← originalPushforwardAb% i (a ≫ g)] at hn
  change H'map ((SheafOfModules.toSheaf _).map g) 0 ⊤
    (directToOriginalComplexH C σ N 0 x) = _
  rw [originalSingleApply% C σ N 0 x]
  change H'map ((SheafOfModules.toSheaf _).map g) 0 ⊤
      (H'map ((SheafOfModules.toSheaf _).map a) 0 ⊤
        (closedImmersion_sheafH_equiv i ((directComplexLine C σ N).restrict i) 0
          (H'map ((SheafOfModules.toSheaf _).map η) 0 ⊤ x))) =
    closedEmbedding_sheafH'_equiv i.base i.isClosedEmbedding
      (modAb (restrictQuot (arithmeticComplexSupportInclusion C σ E)
        (complexLine C σ N))) 0 ⊤
      (H'map ((SheafOfModules.toSheaf _).map
        ((η ≫ (Scheme.Modules.pushforward i).map a) ≫
          (Scheme.Modules.pushforward i).map g)) 0 ⊤ x)
  simpa only [Functor.map_comp, H'map_comp, closedImmersion_sheafH_equiv] using hn.symm

local macro "originalReceivingQuotientH0Class%" : term =>
  return Lean.mkIdent
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingQuotientH0Class
local macro "originalRectangleA%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
    `ArithCoh.Faltings.RiemannRochConstruction.originalRectangleReceivingA)

#print axioms originalToCoch_zero_section
#print axioms originalH0_section_cycle
#print axioms originalH0_mappedCycle_of_augmented
#print axioms originalH0_coefficient_top_cast
#print axioms arithmeticCechH0_original_cycle
#print axioms complexFibreCechH0_original_cycle
#print axioms arithmeticEmbeddingCechHomologyIso_original_zero_cycle
#print axioms arithmeticEmbeddingCechHomologyIso_original_zero_cycle_cochain
#print axioms arithmeticOriginalProjection_direct_value
end ArithCoh.Faltings.RiemannRochConstruction
