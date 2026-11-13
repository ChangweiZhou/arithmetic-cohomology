import FaltingsRRActualOriginalLastImageFrame
import RequestProject.Faltings.OriginalHaarPointFrames

/-! Source-only retained original five-term generator. This is the literal
first-times-last-over-middle scalar; all three row frames are the SAME original
arithmetic frames. No determinant scalar is supplied or chosen. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open ArithCoh.FiniteHermitian ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical TensorProduct nonZeroDivisors
local macro "retainedFirst%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionFirstMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "retainedMiddle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "retainedActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "retainedLast%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionLastMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "retainedCoord%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "retainedH0%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalImageGenericRows
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "retainedH1%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionLastKernel
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "retainedImageJ%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualOriginalFirstRowScalar
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalComplexImageJ)
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Only functoriality of a retained basis and its existing length reindexing.
This receiver changes no basis or determinant normalization. -/
private theorem retainedBaseChangedBasis_map
    {K V W X : Type*} [Field K] [Algebra K ℂ]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup X] [Module ℂ X] {n : ℕ}
    (b : Basis (Fin n) K V) (e : V ≃ₗ[K] W) (f : (ℂ ⊗[K] W) ≃ₗ[ℂ] X) :
    imageDensityBaseChangedBasis (b.map e) f =
      imageDensityBaseChangedBasis b ((LinearEquiv.baseChange K ℂ _ _ e).trans f) := by
  apply DFunLike.ext
  intro i
  simp only [imageDensityBaseChangedBasis, Basis.reindex_apply, Basis.map_apply,
    Basis.baseChange_apply, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]

/-- Pure cancellation of a round trip through two equivalences. -/
private theorem linearEquiv_trans_symm_roundTrip
    {R : Type*} [CommSemiring R] {A B C D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D]
    (u : A ≃ₗ[R] B) (v : B ≃ₗ[R] C) (w : A ≃ₗ[R] D) :
    u.trans (v.trans (w.symm.trans (u.trans v)).symm) = w := by
  ext x
  simp

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N) (σ : K →+* ℂ)
local instance : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰

set_option maxHeartbeats 4000000 in
/-- The exact arithmetic image insertion at σ, evaluated in its retained H0,
Q0 and inverse-dual H1 frames. The coefficient is the original arithmetic
row scalar, not a fresh `imageFiveTermInsertionScalar` chosen by rank. -/
def arithmeticOriginalComplexInsertion_retainedGenerator := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Flat (𝓞 K) ℂ := Module.Flat.trans (𝓞 K) K ℂ
  let A := twistDown E.ι N
  let hA := locallyRankOne_twistDown E.ι N E.cartier hN
  letI := (retainedCoord% originalHRFinite) C A hA 0
  letI := (retainedCoord% originalHRFinite) C A hA 1
  letI := (retainedCoord% originalHRFinite) C N hN 0
  letI := (retainedCoord% originalHRFinite) C N hN 1
  letI := (retainedActual% actualMiddleQ_finite) C E N hN
  letI := (retainedActual% actualMiddleQ_projective) C E N hN
  let f := (originalImageInclusion C E N 0).baseChange ℂ
  let q := (originalImageRestriction C E N).baseChange ℂ
  let δ := (originalImageConnecting C E N hN).baseChange ℂ
  let h := (originalImageInclusion C E N 1).baseChange ℂ
  let hf := Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ)
    (originalImageInclusion C E N 0) ((retainedH0% originalImageH0_injective) C E N hN)
  let hfq := Module.Flat.lTensor_exact ℂ ((retainedH0% originalImageH0_exact) C E N hN)
  let hqδ := Module.Flat.lTensor_exact ℂ
    ((retainedActual% actualMiddle_restriction_connecting_exact) C E N hN)
  let hδh := Module.Flat.lTensor_exact ℂ ((retainedH1% originalLastH1_exact) C E N hN)
  let hh := LinearMap.lTensor_surjective ℂ ((retainedH1% originalLastH1_surjective) C E N hN)
  let cA0 := TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ (HR (baseHom C.f) A 0)
  let cA1 := TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ (HR (baseHom C.f) A 1)
  let cB0 := TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ (HR (baseHom C.f) N 0)
  let cB1 := TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ (HR (baseHom C.f) N 1)
  let cQ := TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
    (HR (baseHom C.f) (restrictQuot E.ι N) 0)
  let cJ := TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ (originalImageJ C E N)
  let cJs := TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ (originalImageJsat C E N)
  let cV := TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ (originalImageKfree C E N)
  let cS := TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ (originalLastS C E N hN)
  let cAf := TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ (originalLastAf C E N)
  let cBf := TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ (originalLastBf C N)
  let eJ := cJ.trans (retainedImageJ% C E N σ)
  let eJs := cJs.trans (arithmeticOriginalComplexJSatEquiv C E N σ)
  let eV := cV.trans (arithmeticOriginalComplexKFreeEquiv C E N σ hN)
  let eS := cS.trans (arithmeticOriginalComplexLastSEquiv C E N hN σ)
  let eAf := cAf.trans (arithmeticOriginalComplexH1FreeEquiv C A σ).symm
  let eBf := cBf.trans (arithmeticOriginalComplexH1FreeEquiv C N σ).symm
  let bA0 := imageDensityBaseChangedBasis ((retainedCoord% originalHRBasis) C A hA 0) cA0
  let bA1 := imageDensityBaseChangedBasis ((retainedCoord% originalHRBasis) C A hA 1) cA1
  let bB0 := imageDensityBaseChangedBasis ((retainedCoord% originalHRBasis) C N hN 0) cB0
  let bB1 := imageDensityBaseChangedBasis ((retainedCoord% originalHRBasis) C N hN 1) cB1
  let bQ := imageDensityBaseChangedBasis ((retainedMiddle% originalMiddleQbasis) C E N hN) cQ
  let bJ := imageDensityBaseChangedBasis ((retainedFirst% originalFirstJbasis) C E N hN) eJ
  let bV := imageDensityBaseChangedBasis ((retainedMiddle% originalMiddleKbasis) C E N hN) eV
  have hJ : imageDensityBaseChangedBasis ((retainedMiddle% originalMiddleJbasis) C E N hN) eJs = bJ := by
    dsimp only [bJ]
    change _ = imageDensityBaseChangedBasis
      (((retainedMiddle% originalMiddleJbasis) C E N hN).map
        (ActualRR.genericActualBoundaryEquiv (originalImageRestriction C E N) K).symm) eJ
    rw [retainedBaseChangedBasis_map]
    congr 1
    apply LinearEquiv.ext
    intro x
    simp only [eJs, eJ, cJs, cJ, arithmeticOriginalComplexJSatEquiv,
      arithmeticOriginalComplexBoundaryEquiv, LinearEquiv.trans_apply,
      LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
      LinearEquiv.symm_apply_apply, LinearEquiv.baseChange_symm]
  have hV : imageDensityBaseChangedBasis ((retainedLast% originalLastSbasis) C E N hN) eS = bV := by
    change imageDensityBaseChangedBasis
      (((retainedMiddle% originalMiddleKbasis) C E N hN).map
        ((LinearEquiv.baseChange (𝓞 K) K _ _ (originalLastKfreeRangeEquiv C E N hN)).trans
          (ActualRR.genericActualBoundaryEquiv (originalLastFreeConnecting C E N hN) K))) eS = _
    rw [retainedBaseChangedBasis_map]
    change imageDensityBaseChangedBasis _ _ = imageDensityBaseChangedBasis _ eV
    congr 1
    apply LinearEquiv.ext
    intro x
    simp only [eS, eV, cS, cV, arithmeticOriginalComplexLastSEquiv,
      arithmeticOriginalComplexLastSameImageEquiv, LinearEquiv.trans_apply,
      LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  have hAf : imageDensityBaseChangedBasis ((retainedLast% originalLastAfbasis) C E N hN) eAf = bA1 := by
    change imageDensityBaseChangedBasis
      (((retainedCoord% originalHRBasis) C A hA 1).map (originalH1FreeGenericEquiv C A)) eAf = _
    rw [retainedBaseChangedBasis_map]
    change imageDensityBaseChangedBasis _ _ = imageDensityBaseChangedBasis _ cA1
    congr 1
    dsimp only [eAf, arithmeticOriginalComplexH1FreeEquiv]
    exact linearEquiv_trans_symm_roundTrip _ _ _
  have hBf : imageDensityBaseChangedBasis ((retainedLast% originalLastBfbasis) C N hN) eBf = bB1 := by
    change imageDensityBaseChangedBasis
      (((retainedCoord% originalHRBasis) C N hN 1).map (originalH1FreeGenericEquiv C N)) eBf = _
    rw [retainedBaseChangedBasis_map]
    change imageDensityBaseChangedBasis _ _ = imageDensityBaseChangedBasis _ cB1
    congr 1
    dsimp only [eBf, arithmeticOriginalComplexH1FreeEquiv]
    exact linearEquiv_trans_symm_roundTrip _ _ _
  have hFirst := arithmeticOriginalFirstRowScalar_baseChange C E N hN σ
  have hMiddle := arithmeticOriginalMiddleImageRowScalar_baseChange C E N σ hN
  have hLast := arithmeticOriginalLastImageRowScalar_baseChange C E N hN σ
  change imageRowDeterminantScalar (firstImageRow f q hf hfq) bA0 bB0 bJ = _ at hFirst
  change imageRowDeterminantScalar (middleImageRow q δ hqδ)
    (imageDensityBaseChangedBasis ((retainedMiddle% originalMiddleJbasis) C E N hN) eJs) bQ bV = _ at hMiddle
  rw [hJ] at hMiddle
  change imageRowDeterminantScalar (lastImageRow δ h hδh hh)
    (imageDensityBaseChangedBasis ((retainedLast% originalLastSbasis) C E N hN) eS)
    (imageDensityBaseChangedBasis ((retainedLast% originalLastAfbasis) C E N hN) eAf)
    (imageDensityBaseChangedBasis ((retainedLast% originalLastBfbasis) C N hN) eBf) = _ at hLast
  rw [hV, hAf, hBf] at hLast
  have hscalar := originalInsertionGenericRowScalar_detCoordinates C E N hN
  rw [(retainedFirst% originalFirstProductBasis.eq_1),
    (retainedLast% originalLastProductBasis.eq_1),
    (retainedMiddle% originalMiddleProductBasis.eq_1)] at hscalar
  have hs : imageRowDeterminantScalar (firstImageRow f q hf hfq) bA0 bB0 bJ *
      imageRowDeterminantScalar (lastImageRow δ h hδh hh) bV bA1 bB1 /
      imageRowDeterminantScalar (middleImageRow q δ hqδ) bJ bQ bV =
      algebraMap K ℂ (originalInsertionGenericRowScalar C E N hN) := by
    rw [hFirst, hLast, hMiddle, originalImageFirstFieldRow_split,
      originalImageLastFieldRow_split, originalImageMiddleFieldRow_split,
      ← map_mul, ← map_div₀, hscalar]
  have hgen := imageFiveTermInsertion_basis f q δ h hf hfq hqδ hδh hh
    bA0 bB0 bQ bA1 bB1 bJ bV
  rw [hs] at hgen
  exact hgen
end ArithCoh.Faltings.RiemannRochConstruction
