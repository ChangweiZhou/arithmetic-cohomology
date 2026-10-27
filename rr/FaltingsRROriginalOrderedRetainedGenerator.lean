import FaltingsRRActualOriginalImageGenerator
import FaltingsRRActualHorizontalExteriorSquare
import FaltingsRRActualSupportFrameScalarApplication
import FaltingsRRActualSuffixInsertionApplication
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorTransportNormalization

/-! SOURCE ONLY / UNCOMPILED. The literal retained arithmetic generator,
through the original arithmetic κ square and the original ordered-support
square. No map, square, scalar normalization, or metric is a new premise. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily ArithCoh.SerreLambda
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality
open scoped Classical TensorProduct nonZeroDivisors
local macro "retainedPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "retainedVolume%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "retainedBasis%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Only composition of the already existing exterior transports. -/
private theorem retainedTopTransport_trans
    {U V W : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : U ≃ₗ[ℂ] V) (f : V ≃ₗ[ℂ] W) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    topExteriorTransport (e.trans f) =
      (topExteriorTransport e).trans (topExteriorTransport f) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply LinearEquiv.toLinearMap_injective
  apply topDetVector_linearMap_ext (Module.finBasis ℂ U)
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    topExteriorTransport_topDetVector, Module.Basis.map_map]

private theorem retainedCohomologyTransport_trans
    {U₀ U₁ V₀ V₁ W₀ W₁ : Type*}
    [AddCommGroup U₀] [Module ℂ U₀] [FiniteDimensional ℂ U₀]
    [AddCommGroup U₁] [Module ℂ U₁] [FiniteDimensional ℂ U₁]
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]
    (e₀ : U₀ ≃ₗ[ℂ] V₀) (e₁ : U₁ ≃ₗ[ℂ] V₁)
    (f₀ : V₀ ≃ₗ[ℂ] W₀) (f₁ : V₁ ≃ₗ[ℂ] W₁) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    cohomologyExteriorTransport (e₀.trans f₀) (e₁.trans f₁) =
      (cohomologyExteriorTransport e₀ e₁).trans
        (cohomologyExteriorTransport f₀ f₁) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x ψ
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    cohomologyExteriorTransport_tmul, retainedTopTransport_trans]
  congr 1
  apply LinearMap.ext
  intro y
  rfl

private theorem retainedTransportedBaseChangedBasis
    {K V W X : Type*} [Field K] [Algebra K ℂ]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] {n : ℕ}
    (b : Basis (Fin n) K V) (e : (ℂ ⊗[K] V) ≃ₗ[ℂ] W) (f : W ≃ₗ[ℂ] X) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    imageDensityTransportedBasis f (imageDensityBaseChangedBasis b e) =
      imageDensityBaseChangedBasis b (e.trans f) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply DFunLike.ext
  intro j
  simp only [imageDensityTransportedBasis, imageDensityBaseChangedBasis,
    Basis.reindex_apply, Basis.map_apply, LinearEquiv.trans_apply]
  apply congrArg f
  apply congrArg e
  apply congrArg (b.baseChange ℂ)
  apply Fin.ext
  rfl

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
attribute [local instance] primeNormHasExt primeNormPointHasExt primeNormPointInjectives
local instance : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
local instance : Module.Flat (𝓞 K) ℂ := Module.Flat.trans (𝓞 K) K ℂ
local notation "φ" => baseHom (complexFibreMap C σ)

/-- The same retained frame on ℂ ⊗ O_K H, before the original point map. -/
def originalHaarDirectPointTopBasis (L : C.X.Modules) (hL : LocallyRankOne L) (j : Fin 2) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  imageDensityBaseChangedBasis ((retainedBasis% originalHRBasis) C L hL j)
    (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
      (HR (baseHom C.f) L j))

def originalHaarDirectPointVolume (L : C.X.Modules) (hL : LocallyRankOne L) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  detLineVector (originalHaarDirectPointTopBasis C σ L hL 0)
    (originalHaarDirectPointTopBasis C σ L hL 1)

/-- Original H0 and inverse-dual H1 carry the original retained frame exactly. -/
theorem originalHaarDirectPointVolume_transport (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    cohomologyExteriorTransport ((retainedPoint% arithmeticPointH0) C σ L hL)
      ((retainedPoint% arithmeticPointH1) C σ L hL)
      (originalHaarDirectPointVolume C σ L hL) =
        (retainedVolume% originalPointVolumeElement) C L hL σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalHaarDirectPointVolume, imageDensity_cohomologyTransport_vector]
  have h₀ : imageDensityTransportedBasis ((retainedPoint% arithmeticPointH0) C σ L hL)
      (originalHaarDirectPointTopBasis C σ L hL 0) =
        (retainedVolume% originalHRPointTopBasis) C L hL σ 0 := by
    rw [originalHaarPointTopBasis_eq]
    exact retainedTransportedBaseChangedBasis _ _ _
  have h₁ : imageDensityTransportedBasis ((retainedPoint% arithmeticPointH1) C σ L hL)
      (originalHaarDirectPointTopBasis C σ L hL 1) =
        (retainedVolume% originalHRPointTopBasis) C L hL σ 1 := by
    rw [originalHaarPointTopBasis_eq]
    exact retainedTransportedBaseChangedBasis _ _ _
  rw [h₀, h₁]
  rfl

variable (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
local notation "M" => complexLine C σ N
local notation "hM" => complexLine_locallyRankOne C σ N hN
local notation "q" => arithmeticComplexSupportInclusion C σ E
local notation "A" => twistDown E.ι N
local notation "hA" => locallyRankOne_twistDown E.ι N E.cartier hN
local notation "S" => insertionSequence q M
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M) :=
  closedImmersion_unit_epi q M hM

/-- The κ0/κ1 determinant map itself, with its actual arithmetic producer. -/
def arithmeticOriginalKernelPointLambdaEquiv :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointLambda C σ (complexLine C σ A) ≃ₗ[ℂ] pointLambda C σ (S).X₁ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  cohomologyExteriorTransport
    (LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 0)
      (arithmeticOriginalKernelCohomology_bijective C σ E N hN).1)
    (LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 1)
      (arithmeticOriginalKernelCohomology_bijective C σ E N hN).2)

local instance (j : ℕ) : FiniteDimensional ℂ (HR φ (complexLine C σ A) j) :=
  complexFibre_line_cohomology_finite C σ _ (complexLine_locallyRankOne C σ A hA) j
local instance : FiniteDimensional ℂ (ℂ ⊗[𝓞 K] HR (baseHom C.f) A 0) :=
  FiniteDimensional.of_injective ((retainedPoint% arithmeticPointH0) C σ A hA).toLinearMap
    ((retainedPoint% arithmeticPointH0) C σ A hA).injective
local instance : FiniteDimensional ℂ (ℂ ⊗[𝓞 K] HR (baseHom C.f) A 1) :=
  FiniteDimensional.of_injective ((retainedPoint% arithmeticPointH1) C σ A hA).toLinearMap
    ((retainedPoint% arithmeticPointH1) C σ A hA).injective
local instance : FiniteDimensional ℂ (HR φ (S).X₁ 0) :=
  FiniteDimensional.of_injective
    (LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 0)
      (arithmeticOriginalKernelCohomology_bijective C σ E N hN).1).symm.toLinearMap
    (LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 0)
      (arithmeticOriginalKernelCohomology_bijective C σ E N hN).1).symm.injective
local instance : FiniteDimensional ℂ (HR φ (S).X₁ 1) :=
  FiniteDimensional.of_injective
    (LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 1)
      (arithmeticOriginalKernelCohomology_bijective C σ E N hN).2).symm.toLinearMap
    (LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 1)
      (arithmeticOriginalKernelCohomology_bijective C σ E N hN).2).symm.injective
local instance (j : ℕ) : FiniteDimensional ℂ (HR φ M j) :=
  complexFibre_line_cohomology_finite C σ M hM j
local instance : Subsingleton (HR φ (S).X₃ 1) :=
  arithmeticComplexQuotientH1_subsingleton C σ E N hN
local instance : FiniteDimensional ℂ (HR φ (S).X₃ 0) :=
  module_finite_of_exact (PointPair.seqG φ S 0)
    (PointPair.seqδ φ S (kernelSequence_shortExact _))
    (LinearMap.exact_iff.mp (PointPair.seqGδ_exact φ S (kernelSequence_shortExact _))).symm

/-- The first actual square, evaluated on the retained arithmetic frames. -/
theorem arithmeticOriginalGeometricInsertion_retainedGenerator
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    sequenceImageInsertion φ S (kernelSequence_shortExact _)
      (arithmeticOriginalKernelPointLambdaEquiv C σ E N hN
          ((retainedVolume% originalPointVolumeElement) C A hA σ) ⊗ₜ[ℂ]
        topDetVector (originalSupportedRetainedPointBasis C E N hN σ)) =
      σ (originalInsertionGenericRowScalar C E N hN) •
        (retainedVolume% originalPointVolumeElement) C N hN σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let eB₀ := (retainedPoint% arithmeticPointH0) C σ N hN
  let eB₁ := (retainedPoint% arithmeticPointH1) C σ N hN
  let eA₀ := (retainedPoint% arithmeticPointH0) C σ A hA
  let eA₁ := (retainedPoint% arithmeticPointH1) C σ A hA
  let k₀ := LinearEquiv.ofBijective
    (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 0)
    (arithmeticOriginalKernelCohomology_bijective C σ E N hN).1
  let k₁ := LinearEquiv.ofBijective
    (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 1)
    (arithmeticOriginalKernelCohomology_bijective C σ E N hN).2
  let bQ := imageDensityBaseChangedBasis (originalSupportedQDetData C E N hN).basis
    (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
      (HR (baseHom C.f) (restrictQuot E.ι N) 0))
  let z := originalHaarDirectPointVolume C σ A hA ⊗ₜ[ℂ] detVector bQ
  have hgen := arithmeticOriginalComplexInsertion_retainedGenerator C E N hN σ
  have he := congrArg (cohomologyExteriorTransport eB₀ eB₁) hgen
  have hn := LinearEquiv.congr_fun
    (arithmeticOriginalFiveTermInsertion_naturality C σ hSmooth E N hN) z
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul] at hn
  have hQ : topExteriorTransport (arithmeticOriginalQuotientH0 C σ E N hN)
      (detVector bQ) = topDetVector (originalSupportedRetainedPointBasis C E N hN σ) := by
    rw [imageDensityBaseChangedBasis_topDetVector, topExteriorTransport_topDetVector]
    congr 1
    rw [Basis.map_map]
    rfl
  have hAvol : cohomologyExteriorTransport (eA₀.trans k₀) (eA₁.trans k₁)
      (originalHaarDirectPointVolume C σ A hA) =
      arithmeticOriginalKernelPointLambdaEquiv C σ E N hN
        ((retainedVolume% originalPointVolumeElement) C A hA σ) := by
    rw [retainedCohomologyTransport_trans, LinearEquiv.trans_apply,
      originalHaarDirectPointVolume_transport]
    rfl
  have hBvol : cohomologyExteriorTransport eB₀ eB₁
      (originalHaarDirectPointVolume C σ N hN) =
      (retainedVolume% originalPointVolumeElement) C N hN σ :=
    originalHaarDirectPointVolume_transport C σ N hN
  change _ = sequenceImageInsertion φ S (kernelSequence_shortExact _)
    (cohomologyExteriorTransport (eA₀.trans k₀) (eA₁.trans k₁)
      (originalHaarDirectPointVolume C σ A hA) ⊗ₜ[ℂ]
        topExteriorTransport (arithmeticOriginalQuotientH0 C σ E N hN) (detVector bQ)) at hn
  rw [hAvol, hQ] at hn
  refine hn.symm.trans ?_
  simpa only [map_smul, hBvol] using he

variable [IsIntegral E.D]
local notation "ss" => primeHorizontalOrderedPoints C E σ
local notation "T" => ShortComplex.cokernelSequence (iteratedInclusion (complexFibreMap C σ) M ss)
local notation "s" => primeHorizontalOrderedSequenceIso C E σ M hM

/-- The original ordered quotient exterior identification, in the same
forward orientation as its original sheaf quotient map. -/
def arithmeticOriginalOrderedQuotientExteriorEquiv :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TopExterior (HR φ (T).X₃ 0) ≃ₗ[ℂ] TopExterior (HR φ (S).X₃ 0) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  topExteriorTransport (cohomologyEquiv φ (ShortComplex.π₃.mapIso s) 0)

/-- The SAME κ determinant map cancels the original ordered kernel map. -/
theorem arithmeticOriginalOrderedKernelLambda_cancel
    (x : pointLambda C σ (complexLine C σ A)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    determinantEquiv φ (ShortComplex.π₁.mapIso s)
      (arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ E N hN x) =
        arithmeticOriginalKernelPointLambdaEquiv C σ E N hN x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← cohomologyExteriorTransport_eq_determinantEquiv]
  unfold arithmeticOriginalTwistDownOrderedPointLambdaEquiv
  rw [← LinearEquiv.trans_apply, ← retainedCohomologyTransport_trans]
  have h₀ :
      ((LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 0)
          (arithmeticOriginalKernelCohomology_bijective C σ E N hN).1).trans
        (cohomologyEquiv φ (primeHorizontalOrderedKernelIso C E σ M) 0).symm).trans
          (cohomologyEquiv φ (ShortComplex.π₁.mapIso s) 0) =
      LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 0)
        (arithmeticOriginalKernelCohomology_bijective C σ E N hN).1 := by
    ext y
    exact (cohomologyEquiv φ (primeHorizontalOrderedKernelIso C E σ M) 0).apply_symm_apply _
  have h₁ :
      ((LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 1)
          (arithmeticOriginalKernelCohomology_bijective C σ E N hN).2).trans
        (cohomologyEquiv φ (primeHorizontalOrderedKernelIso C E σ M) 1).symm).trans
          (cohomologyEquiv φ (ShortComplex.π₁.mapIso s) 1) =
      LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 1)
        (arithmeticOriginalKernelCohomology_bijective C σ E N hN).2 := by
    ext y
    exact (cohomologyEquiv φ (primeHorizontalOrderedKernelIso C E σ M) 1).apply_symm_apply _
  rw [h₀, h₁]
  rfl

/-- Final original retained-generator equation needed by the paired norm
application. The quotient vector is the inverse ORIGINAL ordered quotient
transport, not a freely chosen exterior vector. -/
theorem arithmeticOriginalOrderedInsertion_retainedGenerator
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRSuffixInsertion C σ hSmooth M hM ss
      (arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ E N hN
          ((retainedVolume% originalPointVolumeElement) C A hA σ) ⊗ₜ[ℂ]
        (arithmeticOriginalOrderedQuotientExteriorEquiv C σ E N hN).symm
          (topDetVector (originalSupportedRetainedPointBasis C E N hN σ))) =
      σ (originalInsertionGenericRowScalar C E N hN) •
        (retainedVolume% originalPointVolumeElement) C N hN σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let z := arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ E N hN
    ((retainedVolume% originalPointVolumeElement) C A hA σ)
  let v := (arithmeticOriginalOrderedQuotientExteriorEquiv C σ E N hN).symm
    (topDetVector (originalSupportedRetainedPointBasis C E N hN σ))
  have hn := LinearEquiv.congr_fun
    (arithmeticOriginalOrderedInsertion_naturality C σ hSmooth E N hN) (z ⊗ₜ[ℂ] v)
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul] at hn
  have hm : middleDeterminantTransport φ T S s = LinearEquiv.refl ℂ (pointLambda C σ M) := by
    rw [middleDeterminantTransport, ← cohomologyExteriorTransport_eq_determinantEquiv]
    have hi (j : ℕ) : cohomologyEquiv φ (ShortComplex.π₂.mapIso s) j =
        LinearEquiv.refl ℂ (HR φ M j) := by
      apply LinearEquiv.toLinearMap_injective
      exact ActualSwapCohomology.map_id φ M j
    rw [hi 0, hi 1, cohomologyExteriorTransport_refl]
  rw [hm, LinearEquiv.refl_apply] at hn
  change actualRRSuffixInsertion C σ hSmooth M hM ss (z ⊗ₜ[ℂ] v) =
    sequenceImageInsertion φ S (kernelSequence_shortExact _)
      (determinantEquiv φ (ShortComplex.π₁.mapIso s) z ⊗ₜ[ℂ]
        arithmeticOriginalOrderedQuotientExteriorEquiv C σ E N hN v) at hn
  dsimp only [z, v] at hn
  rw [arithmeticOriginalOrderedKernelLambda_cancel, LinearEquiv.apply_symm_apply] at hn
  exact hn.trans (arithmeticOriginalGeometricInsertion_retainedGenerator C σ E N hN hSmooth)

end ArithCoh.Faltings.RiemannRochConstruction
