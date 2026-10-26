import FaltingsOriginalDeltaSquare

/-! Declaration-boundary continuation of the original delta proof.
The exact imported prefix is diagnostic41's accepted source/artifact; it ends
at arithmeticOriginalReceivingQuotientH0Class_typed and does NOT prove the delta
square. The three statements below retain their original mathematical bodies.
Their public names replace only the recorded old private consumer identities.
This continuation passed whole-source current480; the full original delta
endpoint passed its mandatory importing union audit481. -/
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

local elab "arithmeticStandardOpens_empty" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_empty
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none

local elab "arithmeticEmbeddingCech_augmentation" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCech_augmentation
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none

local elab "arithmeticPointH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPointH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none

local macro "originalDirectRow%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalConnectingDirectRow
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticDirectInsertionRowMorphism)

local macro "originalInsertionCechLifts%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalArithmeticInsertionRepresentative
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalInsertionCechLifts)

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

local macro "originalPrefixH0ClassTyped%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingQuotientH0Class_typed)
local macro "originalPrefixH1Readback%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalInsertionH1_left_readback)

-- Resolve the exact two imported private definitions as identifiers for the
-- unchanged limited dsimp, rather than substituting new map definitions.
local macro "originalPrefixH0Normalize" h:ident : tactic => do
  let closed := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingClosedH0)
  let quotient := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingQuotientMap)
  `(tactic| dsimp only [$closed:ident, $quotient:ident, ShortComplex.map_X₃,
    insertionSequence, ShortComplex.kernelSequence,
    ArithCoh.ClosedImmersion.pushforward, directComplexLine, directComplexFibre,
    RelativeRectangle.total, Functor.id_obj, Functor.comp_obj, Scheme.Opens,
    AlgebraicGeometry.SheafedSpace.instTopologicalSpaceCarrierCarrier] at $h:ident ⊢)

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (E : RelEffCartierDivisor C.f)

theorem arithmeticOriginalReceivingQuotientH0Class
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
    let τ : DQ ⟶ RQ := (originalDirectRow% C σ E N).τ₃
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
    closedEmbedding_sheafH'_equiv i.base i.isClosedEmbedding (modAb Q') 0 ⊤ xRect =
      arithmeticOriginalQuotientH0 C σ E N hN (z ⊗ₜ[𝓞 K] x) := by
  have h := originalPrefixH0ClassTyped% C σ E N hN z q
  originalPrefixH0Normalize h
  run_tac Lean.Elab.Tactic.withMainContext (α := Unit) do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let proof ← Lean.Meta.getFVarFromUserName `h
    goal.assign proof
    Lean.Elab.Tactic.replaceMainGoal []


/- Checked component literal original delta endpoint. Its imported named applications
and this consumer have the whole-source checks and importing audit481 recorded.
The proof fixes the original q,b,c and their canonical receiving a,b′,c′; no
map compatibility, kappa isomorphism, or replacement cohomology is assumed. -/

theorem arithmeticOriginalDeltaSquare_cech
    (N : C.X.Modules) (hN : LocallyRankOne N) (z : ℂ)
    (q : ArithCoh.CechRes.K (arithmeticStandardOpens C) 0 ⟶ modAb (restrictQuot E.ι N)) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI := closedImmersion_unit_epi E.ι N hN
    let qσ := arithmeticComplexSupportInclusion C σ E
    let M := complexLine C σ N
    letI := closedImmersion_unit_epi qσ M (complexLine_locallyRankOne C σ N hN)
    let hS₀ := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact
      ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)
    let hS := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact
      ((Scheme.Modules.pullbackPushforwardAdjunction qσ).unit.app M)
    let O := arithmeticStandardOpens C
    let x : (modAb (restrictQuot E.ι N)).H' 0 ⊤ :=
      (arithmeticStandardOpens_empty C) ▸
        CategoryTheory.Abelian.Ext.mk₀ ((ArithCoh.CechRes.k0Iso O).hom ≫ q)
    cohomologyLinearMap (baseHom (complexFibreMap C σ))
      (arithmeticOriginalKernelSheafMap C σ E N) 1
      (arithmeticPointH1 C σ (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN)
        (z ⊗ₜ[𝓞 K] x.comp hS₀.extClass (zero_add 1))) =
      (arithmeticOriginalQuotientH0 C σ E N hN (z ⊗ₜ[𝓞 K] x)).comp
        hS.extClass (zero_add 1) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI := closedImmersion_unit_epi E.ι N hN
  let A := twistDown E.ι N
  let hA := locallyRankOne_twistDown E.ι N E.cartier hN
  let qσ := arithmeticComplexSupportInclusion C σ E
  let M := complexLine C σ N
  letI := closedImmersion_unit_epi qσ M (complexLine_locallyRankOne C σ N hN)
  let S₀ := ArithCoh.TwistGeneration.abelianKernelSequence
    ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)
  let hS₀ : S₀.ShortExact := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact _
  let S := ArithCoh.TwistGeneration.abelianKernelSequence
    ((Scheme.Modules.pullbackPushforwardAdjunction qσ).unit.app M)
  let hS : S.ShortExact := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact _
  let i := (complexFibreDirectIso C σ).hom
  let T := originalRectangleRow% C σ E N
  let hT := originalRectangleRowShortExact% C σ E N hN
  let O := arithmeticStandardOpens C
  let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ) O ⊤
  let hcov := RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
    O (arithmeticStandardOpens_cov C) ⊤
  let j := RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)
  let p := RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)
  let Q := restrictQuot E.ι N
  let Q' := restrictQuot qσ M
  let RQ := pushforward i Q'
  let F := ArithCoh.TwistGeneration.moduleSheafToAb (directComplexFibre C σ)
  let aσ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z
  let x : (modAb Q).H' 0 ⊤ := (arithmeticStandardOpens_empty C) ▸
    CategoryTheory.Abelian.Ext.mk₀ ((ArithCoh.CechRes.k0Iso O).hom ≫ q)
  obtain ⟨b, c, hc, hcb, hbq⟩ := originalInsertionCechLifts% C E N hN q
  let a := originalRectangleA% C σ E N hN aσ q
  let c' := originalRectangleC% C σ E N hN aσ c
  let hc' := originalRectangleCClosed% C σ E N hN aσ c hc
  have hrect := originalReceivingRectangleClass% C σ E N hN aσ q b c hc hcb hbq
  let xRect : T.X₃.H' 0 ⊤ := (arithmeticEmbeddingCech_augmentation C σ) ▸
    CategoryTheory.Abelian.Ext.mk₀ ((ArithCoh.CechRes.k0Iso O').hom ≫ a)
  have hreceiverCast (U : (directComplexFibre C σ).Opens) (hU : U = ⊤)
      (v : T.X₃.H' 0 U) :
      (show T.X₁.H' 1 ⊤ from hU ▸ v.comp hT.extClass (zero_add 1)) =
        (show T.X₃.H' 0 ⊤ from hU ▸ v).comp hT.extClass (zero_add 1) := by
    subst U
    rfl
  have hrectTopRaw := congrArg (fun v : T.X₁.H' 1 (O'.O ∅) =>
    (show T.X₁.H' 1 ⊤ from (arithmeticEmbeddingCech_augmentation C σ) ▸ v)) hrect
  -- Apply the cast equality to the literal quotient class.  Rewriting inside
  -- the proof-dependent cast lambda unnecessarily searches its huge receiver.
  have hrectTop := hrectTopRaw.trans
    (hreceiverCast (O'.O ∅) (arithmeticEmbeddingCech_augmentation C σ)
      (CategoryTheory.Abelian.Ext.mk₀ ((ArithCoh.CechRes.k0Iso O').hom ≫ a)))
  have hQ := arithmeticOriginalReceivingQuotientH0Class C σ E N hN z q
  have hleft := originalPrefixH1Readback% C σ E N hN z q b c hc hcb hbq hc'
  have hsourceCast (U : C.X.Opens) (hU : U = ⊤) (v : S₀.X₃.H' 0 U) :
      (show S₀.X₁.H' 1 ⊤ from hU ▸ v.comp hS₀.extClass (zero_add 1)) =
        (show S₀.X₃.H' 0 ⊤ from hU ▸ v).comp hS₀.extClass (zero_add 1) := by
    subst U
    rfl
  let receiveH1 := fun v : S₀.X₁.H' 1 ⊤ =>
    cohomologyLinearMap (baseHom (complexFibreMap C σ))
      (arithmeticOriginalKernelSheafMap C σ E N) 1
      (arithmeticPointH1 C σ A hA (z ⊗ₜ[𝓞 K] v))
  have hleftTop := (congrArg receiveH1
    (hsourceCast (O.O ∅) (arithmeticStandardOpens_empty C)
      (CategoryTheory.Abelian.Ext.mk₀ ((ArithCoh.CechRes.k0Iso O).hom ≫ q)))).symm.trans hleft
  let e1 := closedEmbedding_sheafH'_equiv i.base i.isClosedEmbedding S.X₁ 1 ⊤
  exact hleftTop.trans ((congrArg e1 hrectTop).trans
    ((originalIsoCohomologyConnecting% C σ E N hN xRect).trans
      (congrArg (fun y => y.comp hS.extClass (zero_add 1)) hQ)))

theorem arithmeticOriginalDeltaSquare_tmul
    (N : C.X.Modules) (hN : LocallyRankOne N) (z : ℂ)
    (x : HR (baseHom C.f) (restrictQuot E.ι N) 0) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI := closedImmersion_unit_epi E.ι N hN
    let qσ := arithmeticComplexSupportInclusion C σ E
    let M := complexLine C σ N
    letI := closedImmersion_unit_epi qσ M (complexLine_locallyRankOne C σ N hN)
    let hS₀ := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact
      ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)
    let hS := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact
      ((Scheme.Modules.pullbackPushforwardAdjunction qσ).unit.app M)
    cohomologyLinearMap (baseHom (complexFibreMap C σ))
      (arithmeticOriginalKernelSheafMap C σ E N) 1
      (arithmeticPointH1 C σ (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN)
        (z ⊗ₜ[𝓞 K] x.comp hS₀.extClass (zero_add 1))) =
      (arithmeticOriginalQuotientH0 C σ E N hN (z ⊗ₜ[𝓞 K] x)).comp
        hS.extClass (zero_add 1) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  let O := arithmeticStandardOpens C
  let Q := restrictQuot E.ι N
  let xO : (modAb Q).H' 0 (O.O ∅) := (arithmeticStandardOpens_empty C).symm ▸ x
  obtain ⟨f, hf⟩ := (CategoryTheory.Abelian.Ext.mk₀_bijective
    (ArithCoh.CechRes.fy (O.O ∅)) (modAb Q)).2 xO
  let q := (ArithCoh.CechRes.k0Iso O).inv ≫ f
  have hcastInverse (U : C.X.Opens) (hU : U = ⊤) (v : (modAb Q).H' 0 ⊤) :
      (show (modAb Q).H' 0 ⊤ from hU ▸ (show (modAb Q).H' 0 U from hU.symm ▸ v)) = v := by
    subst U
    rfl
  have hqx : (show (modAb Q).H' 0 ⊤ from (arithmeticStandardOpens_empty C) ▸
      CategoryTheory.Abelian.Ext.mk₀ ((ArithCoh.CechRes.k0Iso O).hom ≫ q)) = x := by
    dsimp only [q]
    rw [Iso.hom_inv_id_assoc, hf]
  -- Fix the two actual endpoint functions before applying the cochain theorem.
  -- This removes only its outer let telescope, without rewrite descent into
  -- the let-bound representative or the original arithmetic point map.
  letI := closedImmersion_unit_epi E.ι N hN
  let qσ := arithmeticComplexSupportInclusion C σ E
  let M := complexLine C σ N
  letI := closedImmersion_unit_epi qσ M (complexLine_locallyRankOne C σ N hN)
  let hS₀ := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact
    ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)
  let hS := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact
    ((Scheme.Modules.pullbackPushforwardAdjunction qσ).unit.app M)
  let left := fun v : (modAb Q).H' 0 ⊤ =>
    cohomologyLinearMap (baseHom (complexFibreMap C σ))
      (arithmeticOriginalKernelSheafMap C σ E N) 1
      (arithmeticPointH1 C σ (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN)
        (z ⊗ₜ[𝓞 K] v.comp hS₀.extClass (zero_add 1)))
  let right := fun v : (modAb Q).H' 0 ⊤ =>
    (arithmeticOriginalQuotientH0 C σ E N hN (z ⊗ₜ[𝓞 K] v)).comp
      hS.extClass (zero_add 1)
  have h : left (show (modAb Q).H' 0 ⊤ from (arithmeticStandardOpens_empty C) ▸
      CategoryTheory.Abelian.Ext.mk₀ ((ArithCoh.CechRes.k0Iso O).hom ≫ q)) =
      right (show (modAb Q).H' 0 ⊤ from (arithmeticStandardOpens_empty C) ▸
      CategoryTheory.Abelian.Ext.mk₀ ((ArithCoh.CechRes.k0Iso O).hom ≫ q)) :=
    arithmeticOriginalDeltaSquare_cech C σ E N hN z q
  exact (congrArg left hqx).symm.trans (h.trans (congrArg right hqx))

#print axioms arithmeticOriginalReceivingQuotientH0Class
#print axioms arithmeticOriginalDeltaSquare_cech
#print axioms arithmeticOriginalDeltaSquare_tmul
#check @arithmeticOriginalDeltaSquare_tmul
end ArithCoh.Faltings.RiemannRochConstruction
