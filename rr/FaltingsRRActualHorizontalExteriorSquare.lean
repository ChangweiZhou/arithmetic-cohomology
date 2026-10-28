import FaltingsOriginalKappaLambdaAssembly
import FaltingsPrimeHorizontalImageInsertion
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorFiveTermNaturality

/-! SOURCE-ONLY COMPLETE APPLICATION CANDIDATE. Not compiled or accepted.
This file applies the two existing original exterior-naturality producers.
It does not declare the quotient Green norm comparison to be proved. No
norm compatibility, IsIso κ, or independent norm family is a hypothesis. -/
noncomputable section
set_option autoImplicit false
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


local macro "originalPointH0%" : term =>
  return Lean.mkIdent `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPointH0
local macro "originalPointH1%" : term =>
  return Lean.mkIdent `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPointH1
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
  return Lean.mkIdent `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalProjectionSquare
local macro "originalDeltaSquare_tmul%" : term =>
  return Lean.mkIdent `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalDeltaSquare_tmul

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local macro "originalConnectingSquare%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalKappaLambdaAssembly
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalConnectingSquare)

/-- Generic: an equivalence followed by `ofBijective k` is `k` after it. -/
private theorem actualRRTransOfBijective_toLinearMap {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    [AddCommGroup M₃] [Module ℂ M₃] (a : M₁ ≃ₗ[ℂ] M₂) (k : M₂ →ₗ[ℂ] M₃)
    (hk : Function.Bijective k) :
    (a.trans (LinearEquiv.ofBijective k hk)).toLinearMap = k.comp a.toLinearMap := by
  ext x
  rfl

/-- Generic: flat base change of an exact pair, phrased with `baseChange`. -/
private theorem actualRRBaseChange_exact {R M₁ M₂ M₃ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [Algebra R ℂ] [Module.Flat R ℂ]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (h : Function.Exact f g) :
    Function.Exact (f.baseChange ℂ) (g.baseChange ℂ) := by
  rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
  exact Module.Flat.lTensor_exact ℂ h

/-- Generic: flat base change preserves injectivity. -/
private theorem actualRRBaseChange_injective {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [Algebra R ℂ] [Module.Flat R ℂ]
    (f : M₁ →ₗ[R] M₂) (h : Function.Injective f) :
    Function.Injective (f.baseChange ℂ) := by
  rw [LinearMap.baseChange_eq_ltensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) f h

/-- Generic: base change preserves surjectivity. -/
private theorem actualRRBaseChange_surjective {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [Algebra R ℂ]
    (f : M₁ →ₗ[R] M₂) (h : Function.Surjective f) :
    Function.Surjective (f.baseChange ℂ) := by
  rw [LinearMap.baseChange_eq_ltensor]
  exact LinearMap.lTensor_surjective ℂ h

/-- The conclusion of `imageFiveTermInsertion_naturality`, as a named proposition, so
that the concrete statement below and its proof elaborate their implicit carriers in
the same order. -/
abbrev actualRRImageFiveTermSquare {A0 B0 Q A1 B1 A0' B0' Q' A1' B1' : Type*}
    [AddCommGroup A0] [Module ℂ A0] [FiniteDimensional ℂ A0]
    [AddCommGroup B0] [Module ℂ B0] [FiniteDimensional ℂ B0]
    [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
    [AddCommGroup A1] [Module ℂ A1] [FiniteDimensional ℂ A1]
    [AddCommGroup B1] [Module ℂ B1] [FiniteDimensional ℂ B1]
    [AddCommGroup A0'] [Module ℂ A0'] [FiniteDimensional ℂ A0']
    [AddCommGroup B0'] [Module ℂ B0'] [FiniteDimensional ℂ B0']
    [AddCommGroup Q'] [Module ℂ Q'] [FiniteDimensional ℂ Q']
    [AddCommGroup A1'] [Module ℂ A1'] [FiniteDimensional ℂ A1']
    [AddCommGroup B1'] [Module ℂ B1'] [FiniteDimensional ℂ B1']
    (f : A0 →ₗ[ℂ] B0) (q : B0 →ₗ[ℂ] Q) (δ : Q →ₗ[ℂ] A1) (h : A1 →ₗ[ℂ] B1)
    (f' : A0' →ₗ[ℂ] B0') (q' : B0' →ₗ[ℂ] Q')
    (δ' : Q' →ₗ[ℂ] A1') (h' : A1' →ₗ[ℂ] B1')
    (hf : Function.Injective f) (hfq : Function.Exact f q)
    (hqδ : Function.Exact q δ) (hδh : Function.Exact δ h) (hh : Function.Surjective h)
    (hf' : Function.Injective f') (hfq' : Function.Exact f' q')
    (hqδ' : Function.Exact q' δ') (hδh' : Function.Exact δ' h')
    (hh' : Function.Surjective h')
    (eA0 : A0 ≃ₗ[ℂ] A0') (eB0 : B0 ≃ₗ[ℂ] B0') (eQ : Q ≃ₗ[ℂ] Q')
    (eA1 : A1 ≃ₗ[ℂ] A1') (eB1 : B1 ≃ₗ[ℂ] B1') : Prop :=
  (imageFiveTermInsertion f q δ h hf hfq hqδ hδh hh).trans
      (cohomologyExteriorTransport eB0 eB1) =
    (TensorProduct.congr (cohomologyExteriorTransport eA0 eA1)
      (topExteriorTransport eQ)).trans
        (imageFiveTermInsertion f' q' δ' h' hf' hfq' hqδ' hδh' hh')

set_option maxHeartbeats 1000000 in
/-- Literal exterior square for the original arithmetic five-term row after
scalar extension. The original inclusion, restriction and Ext connecting
maps are retained. All four squares are supplied by their actual producers;
the only kernel equivalences are the original degree-zero/one bijections. -/
theorem arithmeticOriginalFiveTermInsertion_naturality
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N) :
    let _i1 : Algebra K ℂ := σ.toAlgebra
    let _i2 : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    let _i3 : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let _i4 : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
    let _i5 : Module.Flat (𝓞 K) ℂ := Module.Flat.trans (𝓞 K) K ℂ
    let _i6 : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
    let _i7 : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
      complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
    let A := twistDown E.ι N
    let hA := locallyRankOne_twistDown E.ι N E.cartier hN
    let φ := baseHom (complexFibreMap C σ)
    let q := arithmeticComplexSupportInclusion C σ E
    let M := complexLine C σ N
    let _i8 := closedImmersion_unit_epi q M (complexLine_locallyRankOne C σ N hN)
    let S := insertionSequence q M
    let hS : S.ShortExact := kernelSequence_shortExact _
    let _i9 : Subsingleton (HR φ S.X₃ 1) := arithmeticComplexQuotientH1_subsingleton C σ E N hN
    let a0 := originalPointH0% C σ A hA
    let a1 := originalPointH1% C σ A hA
    let eB0 := originalPointH0% C σ N hN
    let eB1 := originalPointH1% C σ N hN
    let eQ := arithmeticOriginalQuotientH0 C σ E N hN
    let κ := arithmeticOriginalKernelSheafMap C σ E N
    let k0 := cohomologyLinearMap φ κ 0
    let k1 := cohomologyLinearMap φ κ 1
    let hκ := arithmeticOriginalKernelCohomology_bijective C σ E N hN
    let eK0 := LinearEquiv.ofBijective k0 hκ.1
    let eK1 := LinearEquiv.ofBijective k1 hκ.2
    let eA0 := a0.trans eK0
    let eA1 := a1.trans eK1
    let _i10 : FiniteDimensional ℂ (HR φ (complexLine C σ A) 0) :=
      complexFibre_line_cohomology_finite C σ _ (complexLine_locallyRankOne C σ A hA) 0
    let _i11 : FiniteDimensional ℂ (HR φ (complexLine C σ A) 1) :=
      complexFibre_line_cohomology_finite C σ _ (complexLine_locallyRankOne C σ A hA) 1
    let _i12 : FiniteDimensional ℂ (HR φ S.X₁ 0) :=
      FiniteDimensional.of_injective eK0.symm.toLinearMap eK0.symm.injective
    let _i13 : FiniteDimensional ℂ (HR φ S.X₁ 1) :=
      FiniteDimensional.of_injective eK1.symm.toLinearMap eK1.symm.injective
    let _i14 : FiniteDimensional ℂ (HR φ S.X₂ 0) :=
      complexFibre_line_cohomology_finite C σ M (complexLine_locallyRankOne C σ N hN) 0
    let _i15 : FiniteDimensional ℂ (HR φ S.X₂ 1) :=
      complexFibre_line_cohomology_finite C σ M (complexLine_locallyRankOne C σ N hN) 1
    let _i16 : FiniteDimensional ℂ (HR φ S.X₃ 0) :=
      module_finite_of_exact (PointPair.seqG φ S 0) (PointPair.seqδ φ S hS)
        (LinearMap.exact_iff.mp (PointPair.seqGδ_exact φ S hS)).symm
    let _i17 : FiniteDimensional ℂ (HR (baseHom (complexFibreMap C σ)) (complexLine C σ N) 0) :=
      complexFibre_line_cohomology_finite C σ M (complexLine_locallyRankOne C σ N hN) 0
    let _i18 : FiniteDimensional ℂ (HR (baseHom (complexFibreMap C σ)) (complexLine C σ N) 1) :=
      complexFibre_line_cohomology_finite C σ M (complexLine_locallyRankOne C σ N hN) 1
    let _i19 : FiniteDimensional ℂ (HR (baseHom (complexFibreMap C σ))
        (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 0) :=
      (inferInstance : FiniteDimensional ℂ (HR φ S.X₃ 0))
    let _i20 := FiniteDimensional.of_injective a0.toLinearMap a0.injective
    let _i21 := FiniteDimensional.of_injective a1.toLinearMap a1.injective
    let _i22 := FiniteDimensional.of_injective eB0.toLinearMap eB0.injective
    let _i23 := FiniteDimensional.of_injective eB1.toLinearMap eB1.injective
    let _i24 := FiniteDimensional.of_injective eQ.toLinearMap eQ.injective
    let f0 := (originalImageInclusion C E N 0).baseChange ℂ
    let fq := (originalImageRestriction C E N).baseChange ℂ
    let fδ := (originalImageConnecting C E N hN).baseChange ℂ
    let f1 := (originalImageInclusion C E N 1).baseChange ℂ
    let g0 := PointPair.seqF φ S 0
    let gq := PointPair.seqG φ S 0
    let gδ := PointPair.seqδ φ S hS
    let g1 := PointPair.seqF φ S 1
    actualRRImageFiveTermSquare f0 fq fδ f1 g0 gq gδ g1
      (actualRRBaseChange_injective _ (originalH0Injective% C E N hN))
      (actualRRBaseChange_exact _ _ (originalH0Exact% C E N hN))
      (actualRRBaseChange_exact _ _ (originalQDeltaExact% C E N hN))
      (actualRRBaseChange_exact _ _ (originalDeltaH1Exact% C E N hN))
      (actualRRBaseChange_surjective _ (originalH1Surjective% C E N hN))
      (PointPair.seqF_zero_injective φ S hS) (PointPair.seqFG_exact φ S hS 0)
      (PointPair.seqGδ_exact φ S hS) (PointPair.seqδF_exact φ S hS)
      (PointPair.seqF_one_surjective φ S hS)
      eA0 eB0 eQ eA1 eB1 := by
  intro i1 i2 i3 i4 i5 i6 i7 A hA φ q M i8 S hS i9 a0 a1 eB0 eB1 eQ κ k0 k1 hκ eK0 eK1 eA0 eA1
    i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 f0 fq fδ f1 g0 gq gδ g1
  have hA0 : eA0.toLinearMap = k0.comp a0.toLinearMap :=
    actualRRTransOfBijective_toLinearMap a0 k0 hκ.1
  have hA1 : eA1.toLinearMap = k1.comp a1.toLinearMap :=
    actualRRTransOfBijective_toLinearMap a1 k1 hκ.2
  have sf : eB0.toLinearMap.comp f0 = g0.comp eA0.toLinearMap := by
    rw [hA0]
    exact (originalPointInclusion0% C σ E N hN).trans (LinearMap.comp_assoc _ _ _)
  have sq : eQ.toLinearMap.comp fq = gq.comp eB0.toLinearMap :=
    (originalProjectionSquare% C σ E N hN).symm
  have sδ : eA1.toLinearMap.comp fδ = gδ.comp eQ.toLinearMap := by
    rw [hA1]
    exact (originalConnectingSquare% C σ E N hN).symm
  have sh : eB1.toLinearMap.comp f1 = g1.comp eA1.toLinearMap := by
    rw [hA1]
    exact (originalPointInclusion1% C σ E N hN).trans (LinearMap.comp_assoc _ _ _)
  exact imageFiveTermInsertion_naturality f0 fq fδ f1 g0 gq gδ g1
    (actualRRBaseChange_injective _ (originalH0Injective% C E N hN))
    (actualRRBaseChange_exact _ _ (originalH0Exact% C E N hN))
    (actualRRBaseChange_exact _ _ (originalQDeltaExact% C E N hN))
    (actualRRBaseChange_exact _ _ (originalDeltaH1Exact% C E N hN))
    (actualRRBaseChange_surjective _ (originalH1Surjective% C E N hN))
    (PointPair.seqF_zero_injective φ S hS) (PointPair.seqFG_exact φ S hS 0)
    (PointPair.seqGδ_exact φ S hS) (PointPair.seqδF_exact φ S hS)
    (PointPair.seqF_one_surjective φ S hS)
    eA0 eB0 eQ eA1 eB1 sf sq sδ sh

