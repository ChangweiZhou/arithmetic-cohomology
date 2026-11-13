import FaltingsOriginalReceivingQuotientH0
import FaltingsOriginalReceivingRectangleClass
import FaltingsOriginalConnectingIsoTransport
import FaltingsOriginalCompleteArithmeticH1Readback
import FaltingsOriginalCompleteEmbeddingCycleReadback
import FaltingsOriginalArithmeticInsertionRepresentative
import FaltingsOriginalPositiveTensorLifts
import FaltingsOriginalConnectingDirectRow
import FaltingsDirectSingleApply
import RequestProject.TwistGeneration.KernelLinearSequencesCore

/-! CHECKED COMPONENT SOURCE complete original delta square. The original arithmetic
representative, accepted receiving rectangle, original H1 readback, and quotient
H0 readback are composed below. The final theorem has no supplied receiving
square or closedness premise and assumes no global kappa isomorphism.
This checked prefix ends at the receiving quotient H0 class; the final delta square is in the separately checked continuation. -/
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
open ArithCoh.TwistGeneration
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

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
/-- An actual arithmetic insertion lift gives an actual cycle of the retained
arithmetic complex. Its cochain is precisely the original `toCoch c`, and its
class is the original connecting Ext product. -/
private theorem arithmeticOriginalInsertionCycle_of_lifts
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (q : ArithCoh.CechRes.K (arithmeticStandardOpens C) 0 ⟶
      (ArithCoh.TwistGeneration.abelianKernelSequence
        ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).X₃)
    (b : ArithCoh.CechRes.K (arithmeticStandardOpens C) 1 ⟶ modAb N)
    (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) 2 ⟶ modAb (twistDown E.ι N))
    (hc : dK (arithmeticStandardOpens C) 2 ≫ c = 0)
    (hcb : c ≫ (ArithCoh.TwistGeneration.abelianKernelSequence
        ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).f =
      dK (arithmeticStandardOpens C) 1 ≫ b)
    (hbq : b ≫ (ArithCoh.TwistGeneration.abelianKernelSequence
        ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).g =
      dK (arithmeticStandardOpens C) 0 ≫ q) :
    letI := closedImmersion_unit_epi E.ι N hN
    let A := twistDown E.ι N
    let hA := locallyRankOne_twistDown E.ι N E.cartier hN
    let O := arithmeticStandardOpens C
    let P := systemCechComplex (RelativeCech.curveSystem C.f A O)
    ∃ z : P.cycles 1,
      (originalFullCycle% (baseAction (baseHom C.f) A) O 1
        (HomologicalComplex.cyclesMap (arithmeticSheafCechIso C A).hom 1 z)).val.val =
          ArithCoh.CechRes.toCoch O 2 c ∧
      arithmeticCechH1 C A hA (P.homologyπ 1 z) =
        (show (modAb A).H' 1 ⊤ from (arithmeticStandardOpens_empty C) ▸
          (Ext.mk₀ ((k0Iso O).hom ≫ q)).comp
            (ArithCoh.TwistGeneration.abelianKernelSequence_shortExact
              ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).extClass
            (zero_add 1)) := by
  letI := closedImmersion_unit_epi E.ι N hN
  let A := twistDown E.ι N
  let hA := locallyRankOne_twistDown E.ι N E.cartier hN
  let O := arithmeticStandardOpens C
  let ρ := baseAction (baseHom C.f) A
  let P := systemCechComplex (RelativeCech.curveSystem C.f A O)
  let B := sheafCechComplex ρ O
  have hclosed : (ArithCoh.SheafCech.sys (modAb A) O).d
      (ArithCoh.CechRes.toCoch O 2 c) = 0 := by
    rw [← ArithCoh.CechRes.toCoch_d, hc]
    funext I
    simp [ArithCoh.CechRes.toCoch]
  let cc : baseCechCycles ρ O 2 :=
    ⟨⟨ArithCoh.CechRes.toCoch O 2 c, ArithCoh.CechRes.toCoch_conc O 2 c⟩,
      Subtype.ext hclosed⟩
  let bc : (B.sc 1).moduleCatLeftHomologyData.K := by
    change LinearMap.ker ((B.sc 1).g.hom)
    refine ⟨cc.val, ?_⟩
    change (B.d 1 ((ComplexShape.up ℕ).next 1)) cc.val = 0
    have hn : (ComplexShape.up ℕ).next 1 = 2 :=
      (ComplexShape.up ℕ).next_eq' rfl
    rw [hn]
    change concentratedDifferential (baseCechSystem ρ O) 2 cc.val = 0
    exact cc.property
  let zB : B.cycles 1 := (B.sc 1).moduleCatCyclesIso.inv bc
  let z : P.cycles 1 := (HomologicalComplex.cyclesMapIso
    (arithmeticSheafCechIso C A) 1).inv zB
  have hzB : HomologicalComplex.cyclesMap (arithmeticSheafCechIso C A).hom 1 z = zB :=
    (HomologicalComplex.cyclesMapIso (arithmeticSheafCechIso C A) 1).inv_hom_id_apply zB
  have hdata : originalFullCycle% ρ O 1
      (HomologicalComplex.cyclesMap (arithmeticSheafCechIso C A).hom 1 z) = cc := by
    rw [hzB]
    apply Subtype.ext
    change B.iCycles 1 ((B.sc 1).moduleCatCyclesIso.inv bc) = cc.val
    exact congrArg (fun f => f bc) (B.sc 1).moduleCatCyclesIso_inv_iCycles
  refine ⟨z, congrArg (fun x : baseCechCycles ρ O 2 => x.val.val) hdata, ?_⟩
  rw [arithmeticCechH1_original_cycle_class C A hA z]
  have he : baseCechClass ρ O (arithmeticStandardOpens_cov C) 0
      (originalFullCycle% ρ O 1
        (HomologicalComplex.cyclesMap (arithmeticSheafCechIso C A).hom 1 z)) =
      (Ext.mk₀ ((k0Iso O).hom ≫ q)).comp
        (ArithCoh.TwistGeneration.abelianKernelSequence_shortExact
          ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).extClass
        (zero_add 1) := by
    rw [hdata]
    change cechClass O (arithmeticStandardOpens_cov C) 0
      (ArithCoh.CechRes.toCoch O 2 c) (ArithCoh.CechRes.toCoch_conc O 2 c) hclosed = _
    rw [cechClass_toCoch]
    exact arithmeticOriginalInsertionCechClass C E N hN q b c hc hcb hbq
  exact congrArg
    (fun y : (modAb A).H' 1 (O.O ∅) =>
      (show (modAb A).H' 1 ⊤ from (arithmeticStandardOpens_empty C) ▸ y)) he

/-- Evaluation of the actual direct comparison followed by κ on the original
row's literal first coefficient component. This is coefficient naturality of
the retained closed-embedding equivalence, not an IsIso κ assumption. -/
private theorem arithmeticOriginalKernel_direct_value
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules)
    (x : HR (baseHom (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)))
      (directComplexLine C σ (twistDown E.ι N)) 1) :
    cohomologyLinearMap (baseHom (complexFibreMap C σ))
      (arithmeticOriginalKernelSheafMap C σ E N) 1
      (directToOriginalComplexH C σ (twistDown E.ι N) 1 x) =
    closedEmbedding_sheafH'_equiv (complexFibreDirectIso C σ).hom.base
      (complexFibreDirectIso C σ).hom.isClosedEmbedding
      (modAb (twistDown (arithmeticComplexSupportInclusion C σ E)
        (complexLine C σ N))) 1 ⊤
      (H'map ((moduleSheafToAb (directComplexFibre C σ)).map
        (originalDirectRow% C σ E N).τ₁) 1 ⊤ x) := by
  let i := (complexFibreDirectIso C σ).hom
  let A := twistDown E.ι N
  let a := ((Scheme.Modules.restrictFunctorIsoPullback i).app
    (directComplexLine C σ A) ≪≫ complexLineDirectBaseChangeIso C σ A).hom
  let κ := arithmeticOriginalKernelSheafMap C σ E N
  let η := (Scheme.Modules.restrictAdjunction i).unit.app (directComplexLine C σ A)
  have hn := closedEmbedding_sheafH'_equiv_naturality i.base i.isClosedEmbedding
    ((SheafOfModules.toSheaf _).map (a ≫ κ)) 1 ⊤
    (H'map ((SheafOfModules.toSheaf _).map η) 1 ⊤ x)
  rw [← originalPushforwardAb% i (a ≫ κ)] at hn
  change H'map ((SheafOfModules.toSheaf _).map κ) 1 ⊤
    (directToOriginalComplexH C σ A 1 x) = _
  rw [originalSingleApply% C σ A 1 x]
  change H'map ((SheafOfModules.toSheaf _).map κ) 1 ⊤
      (H'map ((SheafOfModules.toSheaf _).map a) 1 ⊤
        (closedImmersion_sheafH_equiv i ((directComplexLine C σ A).restrict i) 1
          (H'map ((SheafOfModules.toSheaf _).map η) 1 ⊤ x))) =
    closedEmbedding_sheafH'_equiv i.base i.isClosedEmbedding
      (modAb (twistDown (arithmeticComplexSupportInclusion C σ E)
        (complexLine C σ N))) 1 ⊤
      (H'map ((SheafOfModules.toSheaf _).map
        ((η ≫ (Scheme.Modules.pushforward i).map a) ≫
          (Scheme.Modules.pushforward i).map κ)) 1 ⊤ x)
  simpa only [Functor.map_comp, H'map_comp, closedImmersion_sheafH_equiv] using hn.symm

/-- The original augmentation cast commutes with the original coefficient map.
Only equality elimination on the original open is used. -/
private theorem originalH1_coefficient_top_cast
    {X : TopCat.{0}} {F G : X.Sheaf AddCommGrpCat.{0}}
    {U : TopologicalSpace.Opens X} (h : U = ⊤) (f : F ⟶ G)
    (x : F.H' 1 U) :
    H'map f 1 ⊤ (show F.H' 1 ⊤ from h ▸ x) =
      (show G.H' 1 ⊤ from h ▸ H'map f 1 U x) := by
  cases h
  rfl

/-- Eliminate only equality of the actual underlying cochain; its
concentration and closedness proofs are proposition-valued. -/
private theorem originalCechClass_eq_of_cochain
    {X : TopCat.{0}} {ι : Type} [LinearOrder ι] [Fintype ι]
    [EnoughInjectives (X.Sheaf AddCommGrpCat.{0})]
    {G : X.Sheaf AddCommGrpCat.{0}}
    (O : OpenSys X ι) (hcov : O.O ∅ ≤ ⨆ k, O.O {k}) (m : ℕ)
    (c : (sys G O).Cochain) (hc : (sys G O).Conc (m + 2) c)
    (hdc : (sys G O).d c = 0)
    (g : ArithCoh.CechRes.K O (m + 2) ⟶ G) (hg : dK O (m + 2) ≫ g = 0)
    (h : c = toCoch O (m + 2) g) :
    cechClass O hcov m c hc hdc = cechClassHom O hcov m g hg := by
  subst c
  exact cechClass_toCoch O hcov m g hc hdc

/- Checked component declaration split of the original H1 left readback.
   No map, scalar-extension instance, representative or public premise changes.
   The three intermediate equalities are the corresponding portions of the
   original proof, placed at separate declaration boundaries instead of one.
   This fragment is included in the exact whole source accepted at current479
   and covered by importing audit481. -/

/-- The exact scalar-extended original cycle has the original positive
cochain. This is the cochain portion of the retained H1 readback. -/
private theorem arithmeticOriginalInsertionH1_tensor_cochain
    (A : C.X.Modules) (hA : LocallyRankOne A) (z : ℂ)
    (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) 2 ⟶ modAb A) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
    letI := embeddingExtension_additive σ
    letI := embeddingExtension_preservesHomology σ
    let O := arithmeticStandardOpens C
    let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ) O ⊤
    let P := systemCechComplex (RelativeCech.curveSystem C.f A O)
    let B := systemCechComplex (RelativeCech.rectangleSystem C.f
      (complexArithmeticBaseMap K σ) A O ⊤)
    let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
    let ρ := baseAction (baseHom C.f) A
    let ρ' := baseAction
      (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
      (directComplexLine C σ A)
    let aσ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z
    ∀ (s : P.cycles 1),
      (originalFullCycle% ρ O 1
        (HomologicalComplex.cyclesMap (arithmeticSheafCechIso C A).hom 1 s)).val.val =
          toCoch O 2 c →
      let k : (P.sc 1).moduleCatLeftHomologyData.K :=
        (P.sc 1).moduleCatCyclesIso.hom s
      let r : B.cycles 1 :=
        HomologicalComplex.cyclesMap (arithmeticEmbeddingCechIso C σ A hA).hom 1
          (((P.sc 1).moduleCatLeftHomologyData.map F).cyclesIso.inv (aσ ⊗ₜ[𝓞 K] k))
      let rc := originalFullCycle% ρ' O' 1
        (HomologicalComplex.cyclesMap (complexFibreSheafCechIso C σ A).hom 1 r)
      rc.val.val = originalPositiveCochain% C σ A hA 1 aσ c := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  letI := embeddingExtension_additive σ
  letI := embeddingExtension_preservesHomology σ
  let O := arithmeticStandardOpens C
  let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ) O ⊤
  let P := systemCechComplex (RelativeCech.curveSystem C.f A O)
  let B := systemCechComplex (RelativeCech.rectangleSystem C.f
    (complexArithmeticBaseMap K σ) A O ⊤)
  let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
  let ρ := baseAction (baseHom C.f) A
  let ρ' := baseAction
    (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
    (directComplexLine C σ A)
  let aσ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z
  dsimp only
  intro s hsco
  let k : (P.sc 1).moduleCatLeftHomologyData.K :=
    (P.sc 1).moduleCatCyclesIso.hom s
  let r : B.cycles 1 :=
    HomologicalComplex.cyclesMap (arithmeticEmbeddingCechIso C σ A hA).hom 1
      (((P.sc 1).moduleCatLeftHomologyData.map F).cyclesIso.inv (aσ ⊗ₜ[𝓞 K] k))
  let rc := originalFullCycle% ρ' O' 1
    (HomologicalComplex.cyclesMap (complexFibreSheafCechIso C σ A).hom 1 r)
  have hsvalue : (P.iCycles 1 s).val = toCoch O 2 c := by
    have h := congrArg (fun f => (f s).val)
      (HomologicalComplex.cyclesMap_i (arithmeticSheafCechIso C A).hom 1)
    have hid : (originalFullCycle% ρ O 1
        (HomologicalComplex.cyclesMap (arithmeticSheafCechIso C A).hom 1 s)).val.val =
        (P.iCycles 1 s).val := h
    exact hid.symm.trans hsco
  have hkvalue : (P.sc 1).moduleCatLeftHomologyData.i k =
      (⟨toCoch O 2 c, toCoch_conc O 2 c⟩ :
        concentratedCochains (RelativeCech.curveSystem C.f A O) 2) := by
    apply Subtype.ext
    have h := congrArg (fun f => (f s).val) (P.sc 1).moduleCatCyclesIso_hom_i
    exact h.trans hsvalue
  have h := congrArg (fun f => (f r).val)
    (HomologicalComplex.cyclesMap_i (complexFibreSheafCechIso C σ A).hom 1)
  have hid : rc.val.val = (B.iCycles 1 r).val := h
  have hi := originalEmbeddingCochain% C σ A hA aσ k
  calc
    rc.val.val = (B.iCycles 1 r).val := hid
    _ = ((arithmeticEmbeddingCechIso C σ A hA).hom.f 1
      (aσ ⊗ₜ[𝓞 K] (P.sc 1).moduleCatLeftHomologyData.i k)).val :=
        congrArg Subtype.val hi
    _ = originalPositiveCochain% C σ A hA 1 aσ c := by
      rw [hkvalue]
      rfl

/-- The class of that same scalar-extended cycle is the original complex H1
image. The two homology isomorphisms are unchanged. -/
private theorem arithmeticOriginalInsertionH1_tensor_class
    (A : C.X.Modules) (hA : LocallyRankOne A) (z : ℂ) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
    letI := embeddingExtension_additive σ
    letI := embeddingExtension_preservesHomology σ
    let O := arithmeticStandardOpens C
    let P := systemCechComplex (RelativeCech.curveSystem C.f A O)
    let B := systemCechComplex (RelativeCech.rectangleSystem C.f
      (complexArithmeticBaseMap K σ) A O ⊤)
    let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
    let aσ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z
    ∀ (s : P.cycles 1),
      let k : (P.sc 1).moduleCatLeftHomologyData.K :=
        (P.sc 1).moduleCatCyclesIso.hom s
      let r : B.cycles 1 :=
        HomologicalComplex.cyclesMap (arithmeticEmbeddingCechIso C σ A hA).hom 1
          (((P.sc 1).moduleCatLeftHomologyData.map F).cyclesIso.inv (aσ ⊗ₜ[𝓞 K] k))
      arithmeticComplexH1 C σ A hA
        (z ⊗ₜ[𝓞 K] arithmeticCechH1 C A hA (P.homologyπ 1 s)) =
        complexFibreCechH1 C σ A hA (B.homologyπ 1 r) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  letI := embeddingExtension_additive σ
  letI := embeddingExtension_preservesHomology σ
  let O := arithmeticStandardOpens C
  let P := systemCechComplex (RelativeCech.curveSystem C.f A O)
  let B := systemCechComplex (RelativeCech.rectangleSystem C.f
    (complexArithmeticBaseMap K σ) A O ⊤)
  let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
  let aσ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z
  dsimp only
  intro s
  let k : (P.sc 1).moduleCatLeftHomologyData.K :=
    (P.sc 1).moduleCatCyclesIso.hom s
  let r : B.cycles 1 :=
    HomologicalComplex.cyclesMap (arithmeticEmbeddingCechIso C σ A hA).hom 1
      (((P.sc 1).moduleCatLeftHomologyData.map F).cyclesIso.inv (aσ ⊗ₜ[𝓞 K] k))
  have hπk : (P.sc 1).moduleCatHomologyIso.inv
      ((P.sc 1).moduleCatLeftHomologyData.π k) = P.homologyπ 1 s := by
    have h := congrArg (fun f => f k) (P.sc 1).moduleCatCyclesIso_inv_π
    simpa only [ModuleCat.comp_apply, k, Iso.hom_inv_id_apply] using h.symm
  have hembed := originalEmbeddingCycle% C σ A hA aσ k
  rw [hπk] at hembed
  change complexFibreCechH1 C σ A hA
    ((arithmeticEmbeddingCechHomologyIso C σ A hA 1).hom
      (aσ ⊗ₜ[𝓞 K] (arithmeticCechH1 C A hA).symm
        (arithmeticCechH1 C A hA (P.homologyπ 1 s)))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg (complexFibreCechH1 C σ A hA) hembed

/-- The literal first coefficient component sends the exact tensor-cycle
class to the original positive receiving lift's class. -/
private theorem arithmeticOriginalInsertionH1_receiving_class
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (z : ℂ)
    (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) 2 ⟶ modAb (twistDown E.ι N)) :
    letI := closedImmersion_unit_epi E.ι N hN
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
    letI := embeddingExtension_additive σ
    letI := embeddingExtension_preservesHomology σ
    let A := twistDown E.ι N
    let hA := locallyRankOne_twistDown E.ι N E.cartier hN
    let O := arithmeticStandardOpens C
    let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ) O ⊤
    let hcov := RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
      O (arithmeticStandardOpens_cov C) ⊤
    let aσ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z
    let f₁ := (moduleSheafToAb (directComplexFibre C σ)).map
      (originalDirectRow% C σ E N).τ₁
    let c' := originalPositiveLift% C σ A hA 1 aσ c ≫ f₁
    let P := systemCechComplex (RelativeCech.curveSystem C.f A O)
    let ρ := baseAction (baseHom C.f) A
    ∀ (s : P.cycles 1),
      (originalFullCycle% ρ O 1
        (HomologicalComplex.cyclesMap (arithmeticSheafCechIso C A).hom 1 s)).val.val =
          toCoch O 2 c →
      ∀ hc' : dK O' 2 ≫ c' = 0,
      H'map f₁ 1 ⊤
        (arithmeticComplexH1 C σ A hA
          (z ⊗ₜ[𝓞 K] arithmeticCechH1 C A hA (P.homologyπ 1 s))) =
        (show (((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
          (complexFibreDirectIso C σ).hom.base).obj
            (modAb (twistDown (arithmeticComplexSupportInclusion C σ E)
              (complexLine C σ N)))).H' 1 ⊤) from
          (arithmeticEmbeddingCech_augmentation C σ) ▸
            cechClassHom O' hcov 0 c' hc') := by
  letI := closedImmersion_unit_epi E.ι N hN
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  letI := embeddingExtension_additive σ
  letI := embeddingExtension_preservesHomology σ
  let A := twistDown E.ι N
  let hA := locallyRankOne_twistDown E.ι N E.cartier hN
  let O := arithmeticStandardOpens C
  let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ) O ⊤
  let hcov := RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
    O (arithmeticStandardOpens_cov C) ⊤
  let aσ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z
  let f₁ := (moduleSheafToAb (directComplexFibre C σ)).map
    (originalDirectRow% C σ E N).τ₁
  let c' := originalPositiveLift% C σ A hA 1 aσ c ≫ f₁
  let P := systemCechComplex (RelativeCech.curveSystem C.f A O)
  let B := systemCechComplex (RelativeCech.rectangleSystem C.f
    (complexArithmeticBaseMap K σ) A O ⊤)
  let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
  let ρ := baseAction (baseHom C.f) A
  let ρ' := baseAction
    (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
    (directComplexLine C σ A)
  dsimp only
  intro s hsco hc'
  let k : (P.sc 1).moduleCatLeftHomologyData.K :=
    (P.sc 1).moduleCatCyclesIso.hom s
  let r : B.cycles 1 :=
    HomologicalComplex.cyclesMap (arithmeticEmbeddingCechIso C σ A hA).hom 1
      (((P.sc 1).moduleCatLeftHomologyData.map F).cyclesIso.inv (aσ ⊗ₜ[𝓞 K] k))
  let rc := originalFullCycle% ρ' O' 1
    (HomologicalComplex.cyclesMap (complexFibreSheafCechIso C σ A).hom 1 r)
  have hrvalue : rc.val.val = originalPositiveCochain% C σ A hA 1 aσ c :=
    arithmeticOriginalInsertionH1_tensor_cochain C σ A hA z c s hsco
  have hcomplex : arithmeticComplexH1 C σ A hA
      (z ⊗ₜ[𝓞 K] arithmeticCechH1 C A hA (P.homologyπ 1 s)) =
      complexFibreCechH1 C σ A hA (B.homologyπ 1 r) :=
    arithmeticOriginalInsertionH1_tensor_class C σ A hA z s
  have hrectangle := originalRectangleCycle% C σ A hA r
  have hcvalue : toCoch O' 2 c' = mapCochain f₁ O' rc.val.val := by
    rw [toCoch_comp, originalPositiveLift_toCoch%, hrvalue]
  have hclass : H'map f₁ 1 (O'.O ∅) (baseCechClass ρ' O' hcov 0 rc) =
      cechClassHom O' hcov 0 c' hc' := by
    have h := cechClass_map (O := O') (hcov := hcov) f₁ 0
      rc.val.val rc.val.property (baseCechCycles_closed ρ' O' rc)
    refine h.symm.trans ?_
    have hmclosed : (sys _ O').d (mapCochain f₁ O' rc.val.val) = 0 := by
      have hrc : (sys
          ((moduleSheafToAb (directComplexFibre C σ)).obj
            ((insertionSequence E.ι N).map
              (Scheme.Modules.pullback (RelativeRectangle.first C.f
                (complexArithmeticBaseMap K σ)))).X₁) O').d rc.val.val = 0 :=
        baseCechCycles_closed ρ' O' rc
      rw [d_mapCochain]
      exact (congrArg (mapCochain f₁ O') hrc).trans (mapCochain_zero f₁ O')
    exact originalCechClass_eq_of_cochain O' hcov 0
      (mapCochain f₁ O' rc.val.val) (Conc.mapCochain rc.val.property)
      hmclosed c' hc' hcvalue.symm
  have hclassTop := congrArg
    (fun x => (show (((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
      (complexFibreDirectIso C σ).hom.base).obj
        (modAb (twistDown (arithmeticComplexSupportInclusion C σ E)
          (complexLine C σ N)))).H' 1 ⊤) from
      (arithmeticEmbeddingCech_augmentation C σ) ▸ x)) hclass
  rw [hcomplex, hrectangle]
  exact (originalH1_coefficient_top_cast
    (arithmeticEmbeddingCech_augmentation C σ) f₁
    (baseCechClass ρ' O' hcov 0 rc)).trans hclassTop

/-- The full original H1 left endpoint for the original arithmetic insertion
lifts. The receiving cochain is exactly the positive tensor lift followed by
τ₁ of the original direct insertion row. The proof of its closedness is the
one supplied by the positive-lift producer; it carries no extra compatibility. -/
private theorem arithmeticOriginalInsertionH1_left_readback
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (z : ℂ)
    (q : ArithCoh.CechRes.K (arithmeticStandardOpens C) 0 ⟶
      (abelianKernelSequence
        ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).X₃)
    (b : ArithCoh.CechRes.K (arithmeticStandardOpens C) 1 ⟶ modAb N)
    (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) 2 ⟶ modAb (twistDown E.ι N))
    (hc : dK (arithmeticStandardOpens C) 2 ≫ c = 0)
    (hcb : c ≫ (abelianKernelSequence
        ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).f =
      dK (arithmeticStandardOpens C) 1 ≫ b)
    (hbq : b ≫ (abelianKernelSequence
        ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).g =
      dK (arithmeticStandardOpens C) 0 ≫ q) :
    letI := closedImmersion_unit_epi E.ι N hN
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    let A := twistDown E.ι N
    let hA := locallyRankOne_twistDown E.ι N E.cartier hN
    let O := arithmeticStandardOpens C
    let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ) O ⊤
    let hcov := RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
      O (arithmeticStandardOpens_cov C) ⊤
    let aσ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z
    let f₁ := (moduleSheafToAb (directComplexFibre C σ)).map
      (originalDirectRow% C σ E N).τ₁
    let c' := originalPositiveLift% C σ A hA 1 aσ c ≫ f₁
    ∀ hc' : dK O' 2 ≫ c' = 0,
    cohomologyLinearMap (baseHom (complexFibreMap C σ))
      (arithmeticOriginalKernelSheafMap C σ E N) 1
      (arithmeticPointH1 C σ A hA
        (z ⊗ₜ[𝓞 K]
          (show (modAb A).H' 1 ⊤ from (arithmeticStandardOpens_empty C) ▸
            (Ext.mk₀ ((k0Iso O).hom ≫ q)).comp
              (abelianKernelSequence_shortExact
                ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).extClass
              (zero_add 1)))) =
    closedEmbedding_sheafH'_equiv (complexFibreDirectIso C σ).hom.base
      (complexFibreDirectIso C σ).hom.isClosedEmbedding
      (modAb (twistDown (arithmeticComplexSupportInclusion C σ E)
        (complexLine C σ N))) 1 ⊤
      (show (((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        (complexFibreDirectIso C σ).hom.base).obj
          (modAb (twistDown (arithmeticComplexSupportInclusion C σ E)
            (complexLine C σ N)))).H' 1 ⊤) from
        (arithmeticEmbeddingCech_augmentation C σ) ▸
          cechClassHom O' hcov 0 c' hc') := by
  letI := closedImmersion_unit_epi E.ι N hN
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  letI := embeddingExtension_additive σ
  letI := embeddingExtension_preservesHomology σ
  let A := twistDown E.ι N
  let hA := locallyRankOne_twistDown E.ι N E.cartier hN
  let O := arithmeticStandardOpens C
  let P := systemCechComplex (RelativeCech.curveSystem C.f A O)
  dsimp only
  intro hc'
  obtain ⟨s, hsco, hsclass⟩ := arithmeticOriginalInsertionCycle_of_lifts
    C E N hN q b c hc hcb hbq
  have hreceiving := arithmeticOriginalInsertionH1_receiving_class
    C σ E N hN z c s hsco hc'
  have hd := arithmeticOriginalKernel_direct_value C σ E N
    (arithmeticComplexH1 C σ A hA
      (z ⊗ₜ[𝓞 K] arithmeticCechH1 C A hA (P.homologyπ 1 s)))
  have hr := congrArg
    (closedEmbedding_sheafH'_equiv (complexFibreDirectIso C σ).hom.base
      (complexFibreDirectIso C σ).hom.isClosedEmbedding
      (modAb (twistDown (arithmeticComplexSupportInclusion C σ E)
        (complexLine C σ N))) 1 ⊤) hreceiving
  have hfinal := hd.trans hr
  rw [hsclass] at hfinal
  exact hfinal

local macro "originalInsertionCechLifts%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalArithmeticInsertionRepresentative
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalInsertionCechLifts)
local macro "originalReceivingPositiveClosed%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingPositiveLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingPositiveClosed)
local macro "originalReceivingRectangleClass%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingRectangleClass)
local macro "originalRectangleRow%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
    `ArithCoh.Faltings.RiemannRochConstruction.originalRectangleTargetRow)
local macro "originalRectangleRowShortExact%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
    `ArithCoh.Faltings.RiemannRochConstruction.originalRectangleTargetRow_shortExact)
local macro "originalRectangleA%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
    `ArithCoh.Faltings.RiemannRochConstruction.originalRectangleReceivingA)
local macro "originalRectangleC%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
    `ArithCoh.Faltings.RiemannRochConstruction.originalRectangleReceivingC)
local macro "originalRectangleCClosed%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
    `ArithCoh.Faltings.RiemannRochConstruction.originalRectangleReceivingC_closed)
local macro "originalIsoCohomologyConnecting%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalConnectingIsoTransport
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalIsoCohomology_connecting)
local macro "originalReceivingQuotientH0%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientH0
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingQuotientH0)

variable (E : RelEffCartierDivisor C.f)

/- Checked component application fragment. The actual original direct coefficient,
quotient map and section module are retained. This only normalizes the two
existing empty-open/top equalities needed by the final original delta call. -/

/- Checked component validation repair. Included in whole-source current479 and importing audit481. Replaces the three
original H0 declarations (original source lines 561–728) without changing
the canonical section, augmentation, closed-embedding map, or quotient H0 map. -/

/- Checked component local factoring of the exact Unit_top calculation.
Whole-source current479 and importing audit481 passed. The actual Unit_top statement is unchanged.
The declaration-level heartbeat diagnostic did not identify a subexpression;
this factoring only avoids repeating arithmetic coefficients in the calculation. -/

/-- The exact top-open restriction calculation, before the arithmetic
coefficient sheaves and the original row morphism are substituted. -/
private theorem arithmeticOriginalReceivingUnit_top_typed
    {X Y : Scheme.{0}} (j : Y ⟶ X) (p : Y ⟶ Spec (CommRingCat.of ℂ))
    (Q : X.Modules) (DQ RQ : Y.Modules) (τ : DQ ⟶ RQ)
    (unit : Q ⟶ (Scheme.Modules.pushforward j).obj DQ) (z : ℂ)
    (U : X.Opens) (V : Y.Opens) (hU : U = ⊤) (hV : V = ⊤)
    (hVU : V ≤ j ⁻¹ᵁ U) (hVp : V ≤ p ⁻¹ᵁ ⊤) (s : Γ(Q, U)) :
    let aσ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z
    letI : Module Γ(Y, V) Γ(DQ, V) := (DQ.val.obj (op V)).isModule
    letI : Module Γ(Y, ⊤) Γ(DQ, ⊤) := (DQ.val.obj (op ⊤)).isModule
    RQ.presheaf.map (eqToHom hV.symm).op
      (τ.app V (p.appLE ⊤ V hVp aσ • DQ.presheaf.map (homOfLE hVU).op
        (unit.app U s))) =
      τ.app ⊤ (baseHom p z •
        (show Γ(DQ, ⊤) from unit.app ⊤
          (Q.presheaf.map (eqToHom hU.symm).op s))) := by
  subst U
  subst V
  dsimp only
  letI : Module Γ(Y, ⊤) Γ(DQ, ⊤) := (DQ.val.obj (op ⊤)).isModule
  let aσ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z
  let e : Γ(Q, ⊤) → Γ(DQ, ⊤) := fun t => unit.app ⊤ t
  let u : Γ(DQ, ⊤) := e s
  have hQ : Q.presheaf.map (𝟙 (op (⊤ : X.Opens))) s = s :=
    CategoryTheory.congr_fun
      ((show X.Opensᵒᵖ ⥤ AddCommGrpCat from Q.presheaf).map_id (op ⊤)) s
  have hD : DQ.presheaf.map (homOfLE hVU).op u = u := by
    change DQ.presheaf.map (𝟙 (op (⊤ : Y.Opens))) u = u
    exact CategoryTheory.congr_fun
      ((show Y.Opensᵒᵖ ⥤ AddCommGrpCat from DQ.presheaf).map_id (op ⊤)) u
  have hR (r : Γ(RQ, ⊤)) :
      RQ.presheaf.map (𝟙 (op (⊤ : Y.Opens))) r = r :=
    CategoryTheory.congr_fun
      ((show Y.Opensᵒᵖ ⥤ AddCommGrpCat from RQ.presheaf).map_id (op ⊤)) r
  have hpHom : p.appLE ⊤ ⊤ hVp = p.app ⊤ :=
    Scheme.Hom.appLE_eq_app p (U := ⊤)
  have hp : p.appLE ⊤ ⊤ hVp aσ = baseHom p z :=
    CategoryTheory.congr_fun hpHom aσ
  change RQ.presheaf.map (𝟙 (op (⊤ : Y.Opens)))
      (τ.app ⊤ (p.appLE ⊤ ⊤ hVp aσ • DQ.presheaf.map (homOfLE hVU).op u)) =
    τ.app ⊤ (baseHom p z • e (Q.presheaf.map (𝟙 (op (⊤ : X.Opens))) s))
  calc
    _ = τ.app ⊤ (p.appLE ⊤ ⊤ hVp aσ • DQ.presheaf.map (homOfLE hVU).op u) := hR _
    _ = τ.app ⊤ (p.appLE ⊤ ⊤ hVp aσ • u) :=
      congrArg (fun t : Γ(DQ, ⊤) => τ.app ⊤ (p.appLE ⊤ ⊤ hVp aσ • t)) hD
    _ = τ.app ⊤ (baseHom p z • u) :=
      congrArg (fun r : Γ(Y, ⊤) => τ.app ⊤ (r • u)) hp
    _ = τ.app ⊤ (baseHom p z • e (Q.presheaf.map (𝟙 (op (⊤ : X.Opens))) s)) :=
      (congrArg (fun t : Γ(Q, ⊤) => τ.app ⊤ (baseHom p z • e t)) hQ).symm

/-- The SAME original third row map, stored once with its exact module
receiver. Only the ShortComplex X₃ and accepted source/type wrapper reductions
are performed here; the original row morphism itself is not unfolded. -/
private def arithmeticOriginalReceivingQuotientMap (N : C.X.Modules) :
    directComplexLine C σ (restrictQuot E.ι N) ⟶
      pushforward (complexFibreDirectIso C σ).hom
        (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) := by
  have τ := (originalDirectRow% C σ E N).τ₃
  dsimp only [ShortComplex.map_X₃, insertionSequence, ShortComplex.kernelSequence,
    ArithCoh.ClosedImmersion.pushforward, directComplexLine, directComplexFibre,
    RelativeRectangle.total, Functor.id_obj, Functor.comp_obj, Scheme.Opens,
    AlgebraicGeometry.SheafedSpace.instTopologicalSpaceCarrierCarrier] at τ ⊢
  -- Same literal proof assignment as accepted QuotientSection19's hτ₃Section.
  run_tac Lean.Elab.Tactic.withMainContext (α := Unit) do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let term ← Lean.Meta.getFVarFromUserName `τ
    goal.assign term
    Lean.Elab.Tactic.replaceMainGoal []

private theorem arithmeticOriginalReceivingUnit_top
    (N : C.X.Modules) (z : ℂ)
    (U : C.X.Opens) (V : (directComplexFibre C σ).Opens)
    (hU : U = ⊤) (hV : V = ⊤)
    (hVU : V ≤ (pullback.fst C.f (complexArithmeticBaseMap K σ)) ⁻¹ᵁ U)
    (hVp : V ≤ (pullback.snd C.f (complexArithmeticBaseMap K σ)) ⁻¹ᵁ ⊤)
    (s : Γ(restrictQuot E.ι N, U)) :
    let Q := restrictQuot E.ι N
    let Q' := restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)
    let i := (complexFibreDirectIso C σ).hom
    let j := pullback.fst C.f (complexArithmeticBaseMap K σ)
    let p := pullback.snd C.f (complexArithmeticBaseMap K σ)
    let DQ := directComplexLine C σ Q
    let RQ := pushforward i Q'
    let τ := (originalDirectRow% C σ E N).τ₃
    let aσ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z
    letI : Module Γ(directComplexFibre C σ, V) Γ(DQ, V) :=
      (DQ.val.obj (op V)).isModule
    letI : Module Γ(directComplexFibre C σ, ⊤) Γ(DQ, ⊤) :=
      (DQ.val.obj (op ⊤)).isModule
    RQ.presheaf.map (eqToHom hV.symm).op
      (τ.app V (p.appLE ⊤ V hVp aσ • DQ.presheaf.map (homOfLE hVU).op
        (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app Q).app U s))) =
      τ.app ⊤ (baseHom p z •
        (show Γ(DQ, ⊤) from
          ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app Q).app ⊤
            (Q.presheaf.map (eqToHom hU.symm).op s))) := by
  have htop := arithmeticOriginalReceivingUnit_top_typed
    (pullback.fst C.f (complexArithmeticBaseMap K σ))
    (pullback.snd C.f (complexArithmeticBaseMap K σ))
    (restrictQuot E.ι N)
    (directComplexLine C σ (restrictQuot E.ι N))
    (pushforward (complexFibreDirectIso C σ).hom
      (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)))
    (arithmeticOriginalReceivingQuotientMap C σ E N)
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (pullback.fst C.f (complexArithmeticBaseMap K σ))).unit.app (restrictQuot E.ι N))
    z U V hU hV hVU hVp s
  -- Normalize exactly the remaining original row X₃ / module receiver
  -- conversion on both sides, not the original coefficient/geometry body.
  dsimp only [arithmeticOriginalReceivingQuotientMap, ShortComplex.map_X₃,
    insertionSequence, ShortComplex.kernelSequence,
    ArithCoh.ClosedImmersion.pushforward, directComplexLine, directComplexFibre,
    RelativeRectangle.total, Functor.id_obj, Functor.comp_obj, Scheme.Opens,
    AlgebraicGeometry.SheafedSpace.instTopologicalSpaceCarrierCarrier] at htop ⊢
  run_tac Lean.Elab.Tactic.withMainContext (α := Unit) do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let proof ← Lean.Meta.getFVarFromUserName `htop
    goal.assign proof
    Lean.Elab.Tactic.replaceMainGoal []

/-- The retained source/receiver H0 coordinate under its existing empty-open
augmentation cast. This is equality transport only, not a new H0 comparison. -/
private theorem arithmeticOriginalReceivingH0_topSection
    (N : C.X.Modules) (U : (directComplexFibre C σ).Opens) (hU : U = ⊤)
    (x : (modAb (pushforward (complexFibreDirectIso C σ).hom
      (restrictQuot (arithmeticComplexSupportInclusion C σ E)
        (complexLine C σ N)))).H' 0 U) :
    H0AddEquiv (modAb (pushforward (complexFibreDirectIso C σ).hom
      (restrictQuot (arithmeticComplexSupportInclusion C σ E)
        (complexLine C σ N)))) ⊤ (show _ from hU ▸ x) =
      (pushforward (complexFibreDirectIso C σ).hom
        (restrictQuot (arithmeticComplexSupportInclusion C σ E)
          (complexLine C σ N))).presheaf.map (eqToHom hU.symm).op
        (H0AddEquiv _ U x) := by
  subst U
  let RQ := pushforward (complexFibreDirectIso C σ).hom
    (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N))
  let F : (directComplexFibre C σ).Opensᵒᵖ ⥤ AddCommGrpCat := RQ.presheaf
  let y : F.obj (op ⊤) := H0AddEquiv (modAb RQ) ⊤ x
  change y = F.map (𝟙 (op ⊤)) y
  exact (CategoryTheory.congr_fun (F.map_id (op ⊤)) y).symm

/- Checked component final H0 consumer on the SAME canonical quotient augmentation.
Its imports must be the accepted original direct-row, quotient-section and
closed-H0 section readbacks. No equality is supplied as a compatibility premise. -/
local macro "originalClosedQuotientH0Sections%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalClosedH0SectionsReadback
    `ArithCoh.Faltings.RiemannRochConstruction.actualOriginalQuotientClosedH0_sections)

/-- The existing degree-zero free-Yoneda cancellation, with the sheaf and
isomorphism arguments left abstract so no arithmetic coefficient data unfold. -/
private theorem arithmeticOriginalReceivingH0_sectionCancel
    (Z : TopCat.{0}) (U : TopologicalSpace.Opens Z)
    (G Y : Z.Sheaf AddCommGrpCat.{0})
    (e : ArithCoh.CechRes.fy U ≅ Y) (s : G.val.obj (op U)) :
    H0AddEquiv G U (CategoryTheory.Abelian.Ext.mk₀
      (e.hom ≫ (e.inv ≫ (ArithCoh.CechRes.sec U G).symm s))) = s := by
  rw [H0AddEquiv_mk₀]
  change ArithCoh.CechRes.sec U G
    (e.hom ≫ (e.inv ≫ (ArithCoh.CechRes.sec U G).symm s)) = s
  exact (congrArg (ArithCoh.CechRes.sec U G)
    (e.hom_inv_id_assoc ((ArithCoh.CechRes.sec U G).symm s))).trans
      ((ArithCoh.CechRes.sec U G).apply_symm_apply s)

/- Checked component exact module H0 receivers, before any arithmetic coefficient
substitution. Insert after arithmeticOriginalReceivingH0_sectionCancel.
Whole-source current479 and importing audit481 passed. -/

/-- The existing mk₀-to-section readback under the same top-open equality. -/
private theorem arithmeticOriginalReceivingH0_mkSection
    (X : Scheme.{0}) (M : X.Modules) (U : X.Opens) (hU : U = ⊤)
    (f : ArithCoh.CechRes.fy U ⟶ modAb M) :
    H0AddEquiv (modAb M) ⊤
      (show (modAb M).H' 0 ⊤ from hU ▸ CategoryTheory.Abelian.Ext.mk₀ f) =
      M.presheaf.map (eqToHom hU.symm).op
        (ArithCoh.CechRes.sec U (modAb M) f) := by
  subst U
  have hmk : H0AddEquiv (modAb M) ⊤ (CategoryTheory.Abelian.Ext.mk₀ f) =
      ArithCoh.CechRes.sec ⊤ (modAb M) f :=
    (H0AddEquiv_mk₀ (modAb M) ⊤ f).trans
      (ArithCoh.CechRes.sec_apply ⊤ (modAb M) f).symm
  have hid : M.presheaf.map (𝟙 (op (⊤ : X.Opens)))
      (ArithCoh.CechRes.sec ⊤ (modAb M) f) =
        ArithCoh.CechRes.sec ⊤ (modAb M) f :=
    CategoryTheory.congr_fun
      ((show X.Opensᵒᵖ ⥤ AddCommGrpCat from M.presheaf).map_id (op ⊤))
      (ArithCoh.CechRes.sec ⊤ (modAb M) f)
  exact hmk.trans hid.symm

/-- The same free-Yoneda cancellation and top cast, returned as its H0 class. -/
private theorem arithmeticOriginalReceivingH0_sectionClass
    (X : Scheme.{0}) (M : X.Modules) (U : X.Opens) (hU : U = ⊤)
    (Y : X.carrier.Sheaf AddCommGrpCat.{0})
    (e : ArithCoh.CechRes.fy U ≅ Y) (s : Γ(M, U)) :
    (show (modAb M).H' 0 ⊤ from hU ▸ CategoryTheory.Abelian.Ext.mk₀
      (e.hom ≫ (e.inv ≫ (ArithCoh.CechRes.sec U (modAb M)).symm s))) =
      (H0AddEquiv (modAb M) ⊤).symm
        (M.presheaf.map (eqToHom hU.symm).op s) := by
  subst U
  apply (H0AddEquiv (modAb M) ⊤).injective
  rw [AddEquiv.apply_symm_apply]
  have hcancel : H0AddEquiv (modAb M) ⊤ (CategoryTheory.Abelian.Ext.mk₀
      (e.hom ≫ (e.inv ≫ (ArithCoh.CechRes.sec ⊤ (modAb M)).symm s))) = s :=
    arithmeticOriginalReceivingH0_sectionCancel X.carrier ⊤ (modAb M) Y e s
  have hid : M.presheaf.map (𝟙 (op (⊤ : X.Opens))) s = s :=
    CategoryTheory.congr_fun
      ((show X.Opensᵒᵖ ⥤ AddCommGrpCat from M.presheaf).map_id (op ⊤)) s
  exact hcancel.trans hid.symm

/-- The accepted QH0 producer, with only its original τ₃ receiver normalized
once to the same stored module map used throughout the section calculation. -/
private theorem arithmeticOriginalReceivingQuotientH0_typed
    (N : C.X.Modules) (hN : LocallyRankOne N) (z : ℂ)
    (x : HR (baseHom C.f) (restrictQuot E.ι N) 0) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    let Q := restrictQuot E.ι N
    let Q' := restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)
    let i := (complexFibreDirectIso C σ).hom
    let p := pullback.snd C.f (complexArithmeticBaseMap K σ)
    let DQ := directComplexLine C σ Q
    let RQ := pushforward i Q'
    let τ : DQ ⟶ RQ := arithmeticOriginalReceivingQuotientMap C σ E N
    let s := H0AddEquiv (modAb Q) ⊤ x
    letI : Module Γ(directComplexFibre C σ, ⊤) Γ(DQ, ⊤) :=
      (DQ.val.obj (op ⊤)).isModule
    let sT := τ.app ⊤ (baseHom p z •
      (show Γ(DQ, ⊤) from
        ((Scheme.Modules.pullbackPushforwardAdjunction
          (pullback.fst C.f (complexArithmeticBaseMap K σ))).unit.app Q).app ⊤ s))
    closedEmbedding_sheafH'_equiv i.base i.isClosedEmbedding (modAb Q') 0 ⊤
      ((H0AddEquiv (modAb RQ) ⊤).symm sT) =
        arithmeticOriginalQuotientH0 C σ E N hN (z ⊗ₜ[𝓞 K] x) := by
  have h := originalReceivingQuotientH0% C σ E N hN z x
  dsimp only [arithmeticOriginalReceivingQuotientMap, ShortComplex.map_X₃,
    insertionSequence, ShortComplex.kernelSequence,
    ArithCoh.ClosedImmersion.pushforward, directComplexLine, directComplexFibre,
    RelativeRectangle.total, Functor.id_obj, Functor.comp_obj, Scheme.Opens,
    AlgebraicGeometry.SheafedSpace.instTopologicalSpaceCarrierCarrier] at h ⊢
  run_tac Lean.Elab.Tactic.withMainContext (α := Unit) do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let proof ← Lean.Meta.getFVarFromUserName `h
    goal.assign proof
    Lean.Elab.Tactic.replaceMainGoal []

/-- Store the existing closed-embedding H0 function with its exact original
module-pushforward domain. This is the same map, not a new comparison. -/
private def arithmeticOriginalReceivingClosedH0 (N : C.X.Modules) :
    (modAb (pushforward (complexFibreDirectIso C σ).hom
      (restrictQuot (arithmeticComplexSupportInclusion C σ E)
        (complexLine C σ N)))).H' 0 ⊤ →
      (modAb (restrictQuot (arithmeticComplexSupportInclusion C σ E)
        (complexLine C σ N))).H' 0 ⊤ :=
  fun x => closedEmbedding_sheafH'_equiv
    (complexFibreDirectIso C σ).hom.base (complexFibreDirectIso C σ).hom.isClosedEmbedding
    (modAb (restrictQuot (arithmeticComplexSupportInclusion C σ E)
      (complexLine C σ N))) 0 ⊤ x

/-- The accepted literal closed-H0 sections readback, on the stored function.
No derived-category, free-Yoneda, or pushforward comparison is reproved here. -/
private theorem arithmeticOriginalReceivingClosedH0_sections
    (N : C.X.Modules)
    (x : (modAb (pushforward (complexFibreDirectIso C σ).hom
      (restrictQuot (arithmeticComplexSupportInclusion C σ E)
        (complexLine C σ N)))).H' 0 ⊤) :
    H0AddEquiv (modAb (restrictQuot (arithmeticComplexSupportInclusion C σ E)
      (complexLine C σ N))) ⊤ (arithmeticOriginalReceivingClosedH0 C σ E N x) =
      globalSectionsEquiv (complexFibreDirectIso C σ).hom
        (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N))
        (H0AddEquiv (modAb (pushforward (complexFibreDirectIso C σ).hom
          (restrictQuot (arithmeticComplexSupportInclusion C σ E)
            (complexLine C σ N)))) ⊤ x) := by
  exact originalClosedQuotientH0Sections% C σ E N x

attribute [local irreducible] arithmeticOriginalReceivingClosedH0

local macro "originalReceivingQuotientSection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientSectionApplication
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingQuotientSection)

/-- Consume the accepted QuotientSection19 endpoint directly, with the same
stored τ₃ map. Only the previously checked receiver wrappers are normalized. -/
private theorem arithmeticOriginalReceivingQuotientSection_typed
    (N : C.X.Modules) (hN : LocallyRankOne N) (z : ℂ)
    (x : HR (baseHom C.f) (restrictQuot E.ι N) 0) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    let Q := restrictQuot E.ι N
    let Q' := restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)
    let i := (complexFibreDirectIso C σ).hom
    let p := pullback.snd C.f (complexArithmeticBaseMap K σ)
    let DQ := directComplexLine C σ Q
    let RQ := pushforward i Q'
    let τ : DQ ⟶ RQ := arithmeticOriginalReceivingQuotientMap C σ E N
    let s := H0AddEquiv (modAb Q) ⊤ x
    letI : Module Γ(directComplexFibre C σ, ⊤) Γ(DQ, ⊤) :=
      (DQ.val.obj (op ⊤)).isModule
    globalSectionsEquiv i Q'
      (τ.app ⊤ (baseHom p z •
        (show Γ(DQ, ⊤) from
          ((Scheme.Modules.pullbackPushforwardAdjunction
            (pullback.fst C.f (complexArithmeticBaseMap K σ))).unit.app Q).app ⊤ s))) =
      H0AddEquiv (modAb Q') ⊤
        (arithmeticOriginalQuotientH0 C σ E N hN (z ⊗ₜ[𝓞 K] x)) := by
  have h := originalReceivingQuotientSection% C σ E N hN z x
  dsimp only [arithmeticOriginalReceivingQuotientMap, ShortComplex.map_X₃,
    insertionSequence, ShortComplex.kernelSequence,
    ArithCoh.ClosedImmersion.pushforward, directComplexLine, directComplexFibre,
    RelativeRectangle.total, Functor.id_obj, Functor.comp_obj, Scheme.Opens,
    AlgebraicGeometry.SheafedSpace.instTopologicalSpaceCarrierCarrier] at h ⊢
  run_tac Lean.Elab.Tactic.withMainContext (α := Unit) do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let proof ← Lean.Meta.getFVarFromUserName `h
    goal.assign proof
    Lean.Elab.Tactic.replaceMainGoal []

private theorem arithmeticOriginalReceivingQuotientH0Class_typed
    (N : C.X.Modules) (hN : LocallyRankOne N) (z : ℂ)
    (q : ArithCoh.CechRes.K (arithmeticStandardOpens C) 0 ⟶ modAb (restrictQuot E.ι N)) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    let O := arithmeticStandardOpens C
    let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ) O ⊤
    let j := RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)
    let p := RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)
    let Q := restrictQuot E.ι N
    let Q' := restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)
    let i := (complexFibreDirectIso C σ).hom
    let RQ := pushforward i Q'
    let DQ := directComplexLine C σ Q
    let τ : DQ ⟶ RQ := arithmeticOriginalReceivingQuotientMap C σ E N
    let aσ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z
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
    let sT : Γ(RQ, O'.O ∅) := τ.app (O'.O ∅) sD
    let a : ArithCoh.CechRes.K O' 0 ⟶ modAb RQ :=
      (ArithCoh.CechRes.k0Iso O').inv ≫
        (ArithCoh.CechRes.sec (O'.O ∅) (modAb RQ)).symm sT
    let xRect : (modAb RQ).H' 0 ⊤ :=
      (arithmeticEmbeddingCech_augmentation C σ) ▸
        CategoryTheory.Abelian.Ext.mk₀ ((ArithCoh.CechRes.k0Iso O').hom ≫ a)
    let x : (modAb Q).H' 0 ⊤ := (arithmeticStandardOpens_empty C) ▸
      CategoryTheory.Abelian.Ext.mk₀ ((ArithCoh.CechRes.k0Iso O).hom ≫ q)
    arithmeticOriginalReceivingClosedH0 C σ E N xRect =
      arithmeticOriginalQuotientH0 C σ E N hN (z ⊗ₜ[𝓞 K] x) := by
  run_tac Lean.logInfo "H0CLASS_STEP 00 proof-entry before-intro"
  -- Introduce the SAME statement lets; do not reconstruct a second copy of
  -- the geometric/cochain telescope in the proof.
  intro O O' j p Q Q' i RQ DQ τ aσ s sD sT a xRect x
  run_tac Lean.logInfo "H0CLASS_STEP 01 after-intro before-hrec"
  have hrec : H0AddEquiv (modAb RQ) ⊤ xRect =
      RQ.presheaf.map (eqToHom (arithmeticEmbeddingCech_augmentation C σ).symm).op sT := by
    have hc := arithmeticOriginalReceivingH0_sectionClass (directComplexFibre C σ) RQ
      (O'.O ∅) (arithmeticEmbeddingCech_augmentation C σ)
      (ArithCoh.CechRes.K O' 0) (ArithCoh.CechRes.k0Iso O') sT
    exact (congrArg (H0AddEquiv (modAb RQ) ⊤) hc).trans
      ((H0AddEquiv (modAb RQ) ⊤).apply_symm_apply _)
  run_tac Lean.logInfo "H0CLASS_STEP 02 after-hrec before-hsrc"
  have hsrc : H0AddEquiv (modAb Q) ⊤ x =
      Q.presheaf.map (eqToHom (arithmeticStandardOpens_empty C).symm).op s :=
    arithmeticOriginalReceivingH0_mkSection C.X Q
      (O.O ∅) (arithmeticStandardOpens_empty C)
      ((ArithCoh.CechRes.k0Iso O).hom ≫ q)
  run_tac Lean.logInfo "H0CLASS_STEP 03 after-hsrc before-topSection"
  letI : Module Γ(directComplexFibre C σ, ⊤) Γ(DQ, ⊤) :=
    (DQ.val.obj (op ⊤)).isModule
  let topSection : Γ(Q, ⊤) → Γ(RQ, ⊤) := fun u =>
    τ.app ⊤ (baseHom p z •
      (show Γ(DQ, ⊤) from
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app Q).app ⊤ u))
  run_tac Lean.logInfo "H0CLASS_STEP 04 after-topSection before-htop"
  have htop :
      RQ.presheaf.map (eqToHom (arithmeticEmbeddingCech_augmentation C σ).symm).op sT =
        topSection (Q.presheaf.map (eqToHom (arithmeticStandardOpens_empty C).symm).op s) := by
    -- Reuse the existing actual specialization, whose original fst/snd
    -- receiver is fixed before the generic theorem is applied. In particular,
    -- do not infer its Scheme Y anew from the rectangle-first alias here.
    run_tac Lean.logInfo "H0CLASS_STEP 04a before-actual-Unit_top-application"
    have ht := arithmeticOriginalReceivingUnit_top C σ E N z
      (O.O ∅) (O'.O ∅)
      (arithmeticStandardOpens_empty C) (arithmeticEmbeddingCech_augmentation C σ)
      inf_le_left inf_le_right s
    run_tac Lean.logInfo "H0CLASS_STEP 04b after-actual-Unit_top before-normalization"
    -- Only the SAME local terms and the previously normalized row/type
    -- wrappers differ. Neither the original row body nor chosen limits unfold.
    dsimp only [sT, sD, aσ, topSection, τ, DQ, RQ, Q', Q, j, p,
      arithmeticOriginalReceivingQuotientMap, ShortComplex.map_X₃,
      insertionSequence, ShortComplex.kernelSequence,
      ArithCoh.ClosedImmersion.pushforward, directComplexLine, directComplexFibre,
      RelativeRectangle.total, RelativeRectangle.first, RelativeRectangle.projection,
      Functor.id_obj, Functor.comp_obj, Scheme.Opens,
      AlgebraicGeometry.SheafedSpace.instTopologicalSpaceCarrierCarrier] at ht ⊢
    run_tac Lean.logInfo "H0CLASS_STEP 04c after-normalization before-proof-assignment"
    run_tac Lean.Elab.Tactic.withMainContext (α := Unit) do
      let goal ← Lean.Elab.Tactic.getMainGoal
      let proof ← Lean.Meta.getFVarFromUserName `ht
      goal.assign proof
      Lean.Elab.Tactic.replaceMainGoal []
    run_tac Lean.logInfo "H0CLASS_STEP 04d after-proof-assignment"
  run_tac Lean.logInfo "H0CLASS_STEP 05 after-htop before-hsection"
  have hsection := hrec.trans (htop.trans (congrArg topSection hsrc.symm))
  run_tac Lean.logInfo "H0CLASS_STEP 06 after-hsection before-injective"
  apply (H0AddEquiv (modAb Q') ⊤).injective
  run_tac Lean.logInfo "H0CLASS_STEP 07 after-injective before-final-application"
  exact (arithmeticOriginalReceivingClosedH0_sections C σ E N xRect).trans
    ((congrArg (globalSectionsEquiv i Q') hsection).trans
      (arithmeticOriginalReceivingQuotientSection_typed C σ E N hN z x))
  run_tac Lean.logInfo "H0CLASS_STEP 08 after-final-application proof-complete"

end ArithCoh.Faltings.RiemannRochConstruction
