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
    topExteriorTransport (e.trans f) =
      (topExteriorTransport e).trans (topExteriorTransport f) := by
  apply LinearEquiv.toLinearMap_injective
  apply topDetVector_linearMap_ext (Module.finBasis ℂ U)
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    topExteriorTransport_topDetVector]
  congr 1

private theorem retainedCohomologyTransport_trans
    {U₀ U₁ V₀ V₁ W₀ W₁ : Type*}
    [AddCommGroup U₀] [Module ℂ U₀] [FiniteDimensional ℂ U₀]
    [AddCommGroup U₁] [Module ℂ U₁] [FiniteDimensional ℂ U₁]
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]
    (e₀ : U₀ ≃ₗ[ℂ] V₀) (e₁ : U₁ ≃ₗ[ℂ] V₁)
    (f₀ : V₀ ≃ₗ[ℂ] W₀) (f₁ : V₁ ≃ₗ[ℂ] W₁) :
    cohomologyExteriorTransport (e₀.trans f₀) (e₁.trans f₁) =
      (cohomologyExteriorTransport e₀ e₁).trans
        (cohomologyExteriorTransport f₀ f₁) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x ψ
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    cohomologyExteriorTransport_tmul, retainedTopTransport_trans]
  congr 1

private theorem retainedTransportedBaseChangedBasis
    {K V W X : Type*} [Field K] [Algebra K ℂ]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] {n : ℕ}
    (b : Basis (Fin n) K V) (e : (ℂ ⊗[K] V) ≃ₗ[ℂ] W) (f : W ≃ₗ[ℂ] X) :
    imageDensityTransportedBasis f (imageDensityBaseChangedBasis b e) =
      imageDensityBaseChangedBasis b (e.trans f) := by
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

private theorem originalHaarDirectPointTopBasis_transport0
    (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    imageDensityTransportedBasis (arithmeticPointH0 C σ L hL)
      (originalHaarDirectPointTopBasis C σ L hL 0) =
        (retainedVolume% originalHRPointTopBasis) C L hL σ 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalHaarPointTopBasis_eq]
  exact retainedTransportedBaseChangedBasis _ _ _

private theorem originalHaarDirectPointTopBasis_transport1
    (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    imageDensityTransportedBasis (arithmeticPointH1 C σ L hL)
      (originalHaarDirectPointTopBasis C σ L hL 1) =
        (retainedVolume% originalHRPointTopBasis) C L hL σ 1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalHaarPointTopBasis_eq]
  exact retainedTransportedBaseChangedBasis _ _ _

/-- Original H0 and inverse-dual H1 carry the original retained frame exactly. -/
theorem originalHaarDirectPointVolume_transport (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    cohomologyExteriorTransport (arithmeticPointH0 C σ L hL)
      (arithmeticPointH1 C σ L hL)
      (originalHaarDirectPointVolume C σ L hL) =
        (retainedVolume% originalPointVolumeElement) C L hL σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hv : originalHaarDirectPointVolume C σ L hL =
      detLineVector (originalHaarDirectPointTopBasis C σ L hL 0)
        (originalHaarDirectPointTopBasis C σ L hL 1) := rfl
  rw [hv, imageDensity_cohomologyTransport_vector,
    originalHaarDirectPointTopBasis_transport0, originalHaarDirectPointTopBasis_transport1]
  exact ((retainedVolume% originalPointVolumeElement.eq_1) C L hL σ).symm

variable (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
local notation "M" => complexLine C σ N
local notation "hM" => complexLine_locallyRankOne C σ N hN
local notation "q" => arithmeticComplexSupportInclusion C σ E
local notation "A" => twistDown E.ι N
local notation "hA" => locallyRankOne_twistDown E.ι N E.cartier hN
local notation "S" => insertionSequence q M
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

/-- Pure evaluation of a commutative square of linear equivalences on a
generator whose image under the source map is known. -/
private theorem retainedSquare_apply {P Q P' Q' X' Y' : Type*}
    [AddCommMonoid P] [Module ℂ P] [AddCommMonoid Q] [Module ℂ Q]
    [AddCommMonoid P'] [Module ℂ P'] [AddCommMonoid Q'] [Module ℂ Q']
    [AddCommMonoid X'] [Module ℂ X'] [AddCommMonoid Y'] [Module ℂ Y']
    (F : (P ⊗[ℂ] Q) ≃ₗ[ℂ] X') (T : X' ≃ₗ[ℂ] Y') (eP : P ≃ₗ[ℂ] P') (eQ : Q ≃ₗ[ℂ] Q')
    (G : (P' ⊗[ℂ] Q') ≃ₗ[ℂ] Y')
    (hnat : F.trans T = (TensorProduct.congr eP eQ).trans G)
    {a : P} {b : Q} {c : ℂ} {v : X'} {a' : P'} {b' : Q'} {w : Y'}
    (hgen : F (a ⊗ₜ[ℂ] b) = c • v) (hT : T v = w) (hP : eP a = a') (hQ : eQ b = b') :
    G (a' ⊗ₜ[ℂ] b') = c • w := by
  have h : (F.trans T) (a ⊗ₜ[ℂ] b) = ((TensorProduct.congr eP eQ).trans G) (a ⊗ₜ[ℂ] b) := by
    rw [hnat]
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, hgen, map_smul, hT, hP, hQ] at h
  exact h.symm

set_option maxHeartbeats 1000000 in
/-- The first actual square, evaluated on the retained arithmetic frames. -/
theorem arithmeticOriginalGeometricInsertion_retainedGenerator
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Epi ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M) :=
      closedImmersion_unit_epi q M hM
    letI : FiniteDimensional ℂ (HR φ (complexLine C σ A) 0) :=
      complexFibre_line_cohomology_finite C σ _ (complexLine_locallyRankOne C σ A hA) 0
    letI : FiniteDimensional ℂ (HR φ (complexLine C σ A) 1) :=
      complexFibre_line_cohomology_finite C σ _ (complexLine_locallyRankOne C σ A hA) 1
    letI : FiniteDimensional ℂ (HR φ (S).X₁ 0) :=
      FiniteDimensional.of_injective
        (LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 0)
          (arithmeticOriginalKernelCohomology_bijective C σ E N hN).1).symm.toLinearMap
        (LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 0)
          (arithmeticOriginalKernelCohomology_bijective C σ E N hN).1).symm.injective
    letI : FiniteDimensional ℂ (HR φ (S).X₁ 1) :=
      FiniteDimensional.of_injective
        (LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 1)
          (arithmeticOriginalKernelCohomology_bijective C σ E N hN).2).symm.toLinearMap
        (LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 1)
          (arithmeticOriginalKernelCohomology_bijective C σ E N hN).2).symm.injective
    letI : FiniteDimensional ℂ (HR φ (S).X₂ 0) := complexFibre_line_cohomology_finite C σ M hM 0
    letI : FiniteDimensional ℂ (HR φ (S).X₂ 1) := complexFibre_line_cohomology_finite C σ M hM 1
    letI : Subsingleton (HR φ (S).X₃ 1) := arithmeticComplexQuotientH1_subsingleton C σ E N hN
    letI : FiniteDimensional ℂ (HR φ (S).X₃ 0) :=
      module_finite_of_exact (PointPair.seqG φ S 0)
        (PointPair.seqδ φ S (kernelSequence_shortExact _))
        (LinearMap.exact_iff.mp (PointPair.seqGδ_exact φ S (kernelSequence_shortExact _))).symm
    sequenceImageInsertion φ S (kernelSequence_shortExact _)
      (arithmeticOriginalKernelPointLambdaEquiv C σ E N hN
          ((retainedVolume% originalPointVolumeElement) C A hA σ) ⊗ₜ[ℂ]
        topDetVector (originalSupportedRetainedPointBasis C E N hN σ)) =
      σ (originalInsertionGenericRowScalar C E N hN) •
        (retainedVolume% originalPointVolumeElement) C N hN σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Epi ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M) :=
    closedImmersion_unit_epi q M hM
  letI : FiniteDimensional ℂ (HR φ (complexLine C σ A) 0) :=
    complexFibre_line_cohomology_finite C σ _ (complexLine_locallyRankOne C σ A hA) 0
  letI : FiniteDimensional ℂ (HR φ (complexLine C σ A) 1) :=
    complexFibre_line_cohomology_finite C σ _ (complexLine_locallyRankOne C σ A hA) 1
  letI : FiniteDimensional ℂ (HR φ (S).X₁ 0) :=
    FiniteDimensional.of_injective
      (LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 0)
        (arithmeticOriginalKernelCohomology_bijective C σ E N hN).1).symm.toLinearMap
      (LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 0)
        (arithmeticOriginalKernelCohomology_bijective C σ E N hN).1).symm.injective
  letI : FiniteDimensional ℂ (HR φ (S).X₁ 1) :=
    FiniteDimensional.of_injective
      (LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 1)
        (arithmeticOriginalKernelCohomology_bijective C σ E N hN).2).symm.toLinearMap
      (LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 1)
        (arithmeticOriginalKernelCohomology_bijective C σ E N hN).2).symm.injective
  letI : FiniteDimensional ℂ (HR φ (S).X₂ 0) := complexFibre_line_cohomology_finite C σ M hM 0
  letI : FiniteDimensional ℂ (HR φ (S).X₂ 1) := complexFibre_line_cohomology_finite C σ M hM 1
  letI : Subsingleton (HR φ (S).X₃ 1) := arithmeticComplexQuotientH1_subsingleton C σ E N hN
  letI : FiniteDimensional ℂ (HR φ (S).X₃ 0) :=
    module_finite_of_exact (PointPair.seqG φ S 0)
      (PointPair.seqδ φ S (kernelSequence_shortExact _))
      (LinearMap.exact_iff.mp (PointPair.seqGδ_exact φ S (kernelSequence_shortExact _))).symm
  letI : Module.Flat (𝓞 K) ℂ := Module.Flat.trans (𝓞 K) K ℂ
  haveI := FiniteDimensional.of_injective (arithmeticPointH0 C σ A hA).toLinearMap
    (arithmeticPointH0 C σ A hA).injective
  haveI := FiniteDimensional.of_injective (arithmeticPointH1 C σ A hA).toLinearMap
    (arithmeticPointH1 C σ A hA).injective
  have hgen := arithmeticOriginalComplexInsertion_retainedGenerator C E N hN σ
  have hnat := arithmeticOriginalFiveTermInsertion_naturality C σ hSmooth E N hN
  have hQ : topExteriorTransport (arithmeticOriginalQuotientH0 C σ E N hN)
      (detVector (imageDensityBaseChangedBasis (originalSupportedQDetData C E N hN).basis
        (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
          (HR (baseHom C.f) (restrictQuot E.ι N) 0)))) =
      topDetVector (originalSupportedRetainedPointBasis C E N hN σ) := by
    rw [imageDensityBaseChangedBasis_topDetVector, topExteriorTransport_topDetVector]
    congr 1
  have hP : cohomologyExteriorTransport
      ((arithmeticPointH0 C σ A hA).trans (LinearEquiv.ofBijective
        (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 0)
        (arithmeticOriginalKernelCohomology_bijective C σ E N hN).1))
      ((arithmeticPointH1 C σ A hA).trans (LinearEquiv.ofBijective
        (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 1)
        (arithmeticOriginalKernelCohomology_bijective C σ E N hN).2))
      (originalHaarDirectPointVolume C σ A hA) =
      arithmeticOriginalKernelPointLambdaEquiv C σ E N hN
        ((retainedVolume% originalPointVolumeElement) C A hA σ) := by
    rw [retainedCohomologyTransport_trans, LinearEquiv.trans_apply,
      originalHaarDirectPointVolume_transport]
    rfl
  refine retainedSquare_apply _ _ _ _ _ hnat hgen ?_ ?_ ?_
  · exact originalHaarDirectPointVolume_transport C σ N hN
  · exact hP
  · exact hQ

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
    (primeHorizontalOrderedImageInsertion_naturality C E σ hSmooth M hM) (z ⊗ₜ[ℂ] v)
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
