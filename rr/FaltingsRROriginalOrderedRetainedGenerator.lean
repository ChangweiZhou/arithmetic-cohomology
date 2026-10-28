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
local macro "retainedMiddle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "retainedActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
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

/-- Mapping a basis along a composite is mapping twice. -/
private theorem retainedBasis_map_trans {ι R U V W : Type*} [Semiring R]
    [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W]
    (b : Module.Basis ι R U) (e : U ≃ₗ[R] V) (f : V ≃ₗ[R] W) :
    b.map (e.trans f) = (b.map e).map f := by
  apply DFunLike.ext
  intro i
  simp only [Module.Basis.map_apply, LinearEquiv.trans_apply]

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

/-- The retained transport of the direct volume, written in the literal
degree-zero/one frames of the original arithmetic generator. -/
private theorem originalHaarDirectPointVolume_transport_literal
    (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    cohomologyExteriorTransport (arithmeticPointH0 C σ L hL)
      (arithmeticPointH1 C σ L hL)
      (detLineVector
        (imageDensityBaseChangedBasis ((retainedBasis% originalHRBasis) C L hL 0)
          (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
            (HR (baseHom C.f) L 0)))
        (imageDensityBaseChangedBasis ((retainedBasis% originalHRBasis) C L hL 1)
          (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
            (HR (baseHom C.f) L 1)))) =
        (retainedVolume% originalPointVolumeElement) C L hL σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact originalHaarDirectPointVolume_transport C σ L hL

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
/-- The κ determinant map on the retained twisted-down frame. -/
private theorem arithmeticOriginalKernelPointLambdaEquiv_retained :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    cohomologyExteriorTransport
      ((arithmeticPointH0 C σ A hA).trans (LinearEquiv.ofBijective
        (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 0)
        (arithmeticOriginalKernelCohomology_bijective C σ E N hN).1))
      ((arithmeticPointH1 C σ A hA).trans (LinearEquiv.ofBijective
        (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 1)
        (arithmeticOriginalKernelCohomology_bijective C σ E N hN).2))
      (detLineVector
        (imageDensityBaseChangedBasis ((retainedBasis% originalHRBasis) C A hA 0)
          (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
            (HR (baseHom C.f) A 0)))
        (imageDensityBaseChangedBasis ((retainedBasis% originalHRBasis) C A hA 1)
          (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
            (HR (baseHom C.f) A 1)))) =
      arithmeticOriginalKernelPointLambdaEquiv C σ E N hN
        ((retainedVolume% originalPointVolumeElement) C A hA σ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : FiniteDimensional ℂ (HR φ (complexLine C σ A) 0) :=
    complexFibre_line_cohomology_finite C σ _ (complexLine_locallyRankOne C σ A hA) 0
  letI : FiniteDimensional ℂ (HR φ (complexLine C σ A) 1) :=
    complexFibre_line_cohomology_finite C σ _ (complexLine_locallyRankOne C σ A hA) 1
  haveI := FiniteDimensional.of_injective (arithmeticPointH0 C σ A hA).toLinearMap
    (arithmeticPointH0 C σ A hA).injective
  haveI := FiniteDimensional.of_injective (arithmeticPointH1 C σ A hA).toLinearMap
    (arithmeticPointH1 C σ A hA).injective
  refine (LinearEquiv.congr_fun (retainedCohomologyTransport_trans _ _ _ _) _).trans ?_
  refine (congrArg (cohomologyExteriorTransport _ _)
    (originalHaarDirectPointVolume_transport_literal C σ A hA)).trans ?_
  rfl

/-- The retained supported quotient frame, in the literal form of the
arithmetic generator. -/
private theorem arithmeticOriginalQuotientH0_retained :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := (retainedActual% actualMiddleQ_finite) C E N hN
    letI := (retainedActual% actualMiddleQ_projective) C E N hN
    topExteriorTransport (arithmeticOriginalQuotientH0 C σ E N hN)
      (detVector (imageDensityBaseChangedBasis ((retainedMiddle% originalMiddleQbasis) C E N hN)
        (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
          (HR (baseHom C.f) (restrictQuot E.ι N) 0)))) =
      topDetVector (originalSupportedRetainedPointBasis C E N hN σ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := (retainedActual% actualMiddleQ_finite) C E N hN
  letI := (retainedActual% actualMiddleQ_projective) C E N hN
  have hb : originalSupportedRetainedPointBasis C E N hN σ =
      (((retainedMiddle% originalMiddleQbasis) C E N hN).baseChange ℂ).map
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
          (HR (baseHom C.f) (restrictQuot E.ι N) 0)).trans
          (arithmeticOriginalQuotientH0 C σ E N hN)) := rfl
  rw [imageDensityBaseChangedBasis_topDetVector, topExteriorTransport_topDetVector, hb,
    retainedBasis_map_trans]

/-- An isomorphism whose map is the identity induces the identity on the
actual cohomology determinant line. -/
private theorem retainedDeterminantEquiv_id {X : Scheme.{0}}
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (φ' : ℂ →+* Γ(X, ⊤)) {L : X.Modules} (e : L ≅ L) (he : e.hom = 𝟙 L)
    (y : ActualSwapCohomology.cohomologyLine φ' L) :
    ActualSwapCohomology.determinantEquiv φ' e y = y := by
  have hi (j : ℕ) : ActualSwapCohomology.cohomologyEquiv φ' e j = LinearEquiv.refl ℂ _ := by
    apply LinearEquiv.toLinearMap_injective
    change cohomologyLinearMap φ' e.hom j = LinearMap.id
    rw [he]
    exact ActualSwapCohomology.map_id φ' L j
  rw [← cohomologyExteriorTransport_eq_determinantEquiv, hi 0, hi 1,
    cohomologyExteriorTransport_refl]
  rfl

/-- Pure evaluation of a commutative square backwards, when the target-side
map is the identity on the evaluated element. -/
private theorem retainedSquare_back {P Q P' Q' X' : Type*}
    [AddCommMonoid P] [Module ℂ P] [AddCommMonoid Q] [Module ℂ Q]
    [AddCommMonoid P'] [Module ℂ P'] [AddCommMonoid Q'] [Module ℂ Q']
    [AddCommMonoid X'] [Module ℂ X']
    (F : (P ⊗[ℂ] Q) ≃ₗ[ℂ] X') (T : X' ≃ₗ[ℂ] X') (eP : P ≃ₗ[ℂ] P') (eQ : Q ≃ₗ[ℂ] Q')
    (G : (P' ⊗[ℂ] Q') ≃ₗ[ℂ] X')
    (hnat : F.trans T = (TensorProduct.congr eP eQ).trans G) (hT : ∀ y, T y = y)
    {a : P} {b : Q} {a' : P'} {b' : Q'} {r : X'}
    (hP : eP a = a') (hQ : eQ b = b') (hG : G (a' ⊗ₜ[ℂ] b') = r) :
    F (a ⊗ₜ[ℂ] b) = r := by
  have h : (F.trans T) (a ⊗ₜ[ℂ] b) = ((TensorProduct.congr eP eQ).trans G) (a ⊗ₜ[ℂ] b) := by
    rw [hnat]
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, hT, hP, hQ, hG] at h
  exact h

set_option maxHeartbeats 2000000 in
/-- The ordered-support naturality square, evaluated backwards, in a fully
generic cokernel/kernel sequence situation with the middle map the identity. -/
private theorem retainedOrderedSquare {X : Scheme.{0}}
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (φ' : ℂ →+* Γ(X, ⊤)) {A₀ M₀ B₀ : X.Modules} (f₀ : A₀ ⟶ M₀) (g₀ : M₀ ⟶ B₀)
    (s₀ : ShortComplex.cokernelSequence f₀ ≅ ShortComplex.kernelSequence g₀)
    (h₂ : s₀.hom.τ₂ = 𝟙 M₀)
    (hT : (ShortComplex.cokernelSequence f₀).ShortExact)
    (hS : (ShortComplex.kernelSequence g₀).ShortExact)
    [FiniteDimensional ℂ (HR φ' (ShortComplex.cokernelSequence f₀).X₁ 0)]
    [FiniteDimensional ℂ (HR φ' (ShortComplex.cokernelSequence f₀).X₁ 1)]
    [FiniteDimensional ℂ (HR φ' (ShortComplex.cokernelSequence f₀).X₂ 0)]
    [FiniteDimensional ℂ (HR φ' (ShortComplex.cokernelSequence f₀).X₂ 1)]
    [FiniteDimensional ℂ (HR φ' (ShortComplex.cokernelSequence f₀).X₃ 0)]
    [Subsingleton (HR φ' (ShortComplex.cokernelSequence f₀).X₃ 1)]
    [FiniteDimensional ℂ (HR φ' (ShortComplex.kernelSequence g₀).X₁ 0)]
    [FiniteDimensional ℂ (HR φ' (ShortComplex.kernelSequence g₀).X₁ 1)]
    [FiniteDimensional ℂ (HR φ' (ShortComplex.kernelSequence g₀).X₂ 0)]
    [FiniteDimensional ℂ (HR φ' (ShortComplex.kernelSequence g₀).X₂ 1)]
    [FiniteDimensional ℂ (HR φ' (ShortComplex.kernelSequence g₀).X₃ 0)]
    [Subsingleton (HR φ' (ShortComplex.kernelSequence g₀).X₃ 1)]
    {z : ActualSwapCohomology.cohomologyLine φ' (ShortComplex.cokernelSequence f₀).X₁}
    {v : TopExterior (HR φ' (ShortComplex.cokernelSequence f₀).X₃ 0)}
    {a' : ActualSwapCohomology.cohomologyLine φ' (ShortComplex.kernelSequence g₀).X₁}
    {b' : TopExterior (HR φ' (ShortComplex.kernelSequence g₀).X₃ 0)}
    (hz : ActualSwapCohomology.determinantEquiv φ' (ShortComplex.π₁.mapIso s₀) z = a')
    (hv : topExteriorTransport
      (ActualSwapCohomology.cohomologyEquiv φ' (ShortComplex.π₃.mapIso s₀) 0) v = b') :
    sequenceImageInsertion φ' (ShortComplex.cokernelSequence f₀) hT (z ⊗ₜ[ℂ] v) =
      sequenceImageInsertion φ' (ShortComplex.kernelSequence g₀) hS (a' ⊗ₜ[ℂ] b') := by
  have hnat := sequenceImageInsertion_naturality φ' _ hT _ hS s₀
  have hm : ∀ y : ActualSwapCohomology.cohomologyLine φ' M₀,
      middleDeterminantTransport φ' _ _ s₀ y = y := by
    intro y
    -- the identity-iso lemma, instantiated without elaborator unification;
    -- the kernel checks the (definitional) agreement of the carriers.
    run_tac do
      let g ← Lean.Elab.Tactic.getMainGoal
      g.withContext do
        let pf ← Lean.Elab.Term.elabTerm
          (← `(retainedDeterminantEquiv_id (L := $(Lean.mkIdent `M₀)) $(Lean.mkIdent `φ')
            (ShortComplex.π₂.mapIso $(Lean.mkIdent `s₀)) $(Lean.mkIdent `h₂)
            $(Lean.mkIdent `y))) none
        Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
        g.assign (← Lean.instantiateMVars pf)
  exact retainedSquare_back (X' := ActualSwapCohomology.cohomologyLine φ' M₀)
    _ _ _ _ _ hnat hm hz hv rfl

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
  have hgen := arithmeticOriginalComplexInsertion_retainedGenerator C E N hN σ
  have hnat := arithmeticOriginalFiveTermInsertion_naturality C σ hSmooth E N hN
  refine retainedSquare_apply _ _ _ _ _ hnat hgen ?_ ?_ ?_
  · exact originalHaarDirectPointVolume_transport_literal C σ N hN
  · exact arithmeticOriginalKernelPointLambdaEquiv_retained C σ E N hN
  · exact arithmeticOriginalQuotientH0_retained C σ E N hN

variable [IsIntegral E.D]
attribute [local irreducible] primeHorizontalOrderedPoints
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

set_option maxHeartbeats 1000000 in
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
  letI : FiniteDimensional ℂ (HR φ (complexLine C σ A) 0) :=
    complexFibre_line_cohomology_finite C σ _ (complexLine_locallyRankOne C σ A hA) 0
  letI : FiniteDimensional ℂ (HR φ (complexLine C σ A) 1) :=
    complexFibre_line_cohomology_finite C σ _ (complexLine_locallyRankOne C σ A hA) 1
  let J := primeHorizontalOrderedKernelIso C E σ M
  let k₀ := LinearEquiv.ofBijective
    (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 0)
    (arithmeticOriginalKernelCohomology_bijective C σ E N hN).1
  let k₁ := LinearEquiv.ofBijective
    (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 1)
    (arithmeticOriginalKernelCohomology_bijective C σ E N hN).2
  have hiso : ShortComplex.π₁.mapIso s = J := by
    apply Iso.ext
    exact (primeHorizontalOrderedSequenceIso_first C E σ M hM).trans
      (primeHorizontalOrderedKernelIso_hom C E σ M).symm
  rw [hiso]
  refine (LinearEquiv.congr_fun
    (cohomologyExteriorTransport_eq_determinantEquiv φ J).symm _).trans ?_
  refine (LinearEquiv.congr_fun (retainedCohomologyTransport_trans
    (k₀.trans (cohomologyEquiv φ J 0).symm) (k₁.trans (cohomologyEquiv φ J 1).symm)
    (cohomologyEquiv φ J 0) (cohomologyEquiv φ J 1)).symm x).trans ?_
  have h₀ : (k₀.trans (cohomologyEquiv φ J 0).symm).trans (cohomologyEquiv φ J 0) = k₀ := by
    ext y
    exact (cohomologyEquiv φ J 0).apply_symm_apply _
  have h₁ : (k₁.trans (cohomologyEquiv φ J 1).symm).trans (cohomologyEquiv φ J 1) = k₁ := by
    ext y
    exact (cohomologyEquiv φ J 1).apply_symm_apply _
  rw [h₀, h₁]
  rfl

set_option maxHeartbeats 1000000 in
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
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI : FiniteDimensional ℂ (HR φ (T).X₁ 0) := complexFibre_line_cohomology_finite C σ _
    (iteratedKernel_locallyRankOne (complexFibreMap C σ) M hM ss) 0
  letI : FiniteDimensional ℂ (HR φ (T).X₁ 1) := complexFibre_line_cohomology_finite C σ _
    (iteratedKernel_locallyRankOne (complexFibreMap C σ) M hM ss) 1
  letI : FiniteDimensional ℂ (HR φ (T).X₂ 0) := complexFibre_line_cohomology_finite C σ M hM 0
  letI : FiniteDimensional ℂ (HR φ (T).X₂ 1) := complexFibre_line_cohomology_finite C σ M hM 1
  letI : FiniteDimensional ℂ (HR φ (T).X₃ 0) := actualRRSuffixQuotientH0Finite C σ hSmooth M hM ss
  letI : Subsingleton (HR φ (T).X₃ 1) :=
    ArithCoh.Archimedean.ThetaFamily.iteratedPointQuotientH1_subsingleton C σ hSmooth M hM ss
  have hgeo := arithmeticOriginalGeometricInsertion_retainedGenerator C σ E N hN hSmooth
  have key := retainedOrderedSquare φ (iteratedInclusion (complexFibreMap C σ) M ss)
    ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M) s
    (primeHorizontalOrderedSequenceIso_middle C E σ M hM)
    (OriginalCokernel.cokernelSequence_shortExact _) (kernelSequence_shortExact _)
    (arithmeticOriginalOrderedKernelLambda_cancel C σ E N hN
      ((retainedVolume% originalPointVolumeElement) C A hA σ))
    ((arithmeticOriginalOrderedQuotientExteriorEquiv C σ E N hN).apply_symm_apply
      (topDetVector (originalSupportedRetainedPointBasis C E N hN σ)))
  -- `key.trans hgeo` is the goal up to unfolding `actualRRSuffixInsertion` to the
  -- same original sequence insertion and the abbreviations `pointLambda`,
  -- `cohomologyLine`, `CohomologyLine`; the kernel checks these definitional equalities.
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    g.withContext do
      let k ← Lean.Meta.getLocalDeclFromUserName `key
      let h ← Lean.Meta.getLocalDeclFromUserName `hgeo
      let some (α, a, b) := (← Lean.instantiateMVars k.type).consumeMData.eq? | failure
      let some (_, _, c) := (← Lean.instantiateMVars h.type).consumeMData.eq? | failure
      g.assign (Lean.mkAppN (Lean.mkConst ``Eq.trans [← Lean.Meta.getLevel α])
        #[α, a, b, c, k.toExpr, h.toExpr])

end ArithCoh.Faltings.RiemannRochConstruction
