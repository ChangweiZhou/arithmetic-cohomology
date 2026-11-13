import RequestProject.Faltings.OriginalVerticalHaarPointVolume
import FaltingsRRVerticalOriginalWeightedJacobian
import FaltingsRRVerticalOriginalHaarChiReadback

/-! Source-only literal pullback norm under the same original vertical determinant
map. This is not yet the fixed signed-divisor norm family: its identification
with the canonical complex unit transport remains separate. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped TensorProduct Classical BigOperators
local macro "verticalFrameCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameGeneric%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalGenericOriginalIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameMatrix%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateDeterminant
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameMap%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalGenericMapReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameChange%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsImageRowBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.imageDensity_topDetVector_change)
local macro "verticalNormReadback%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOriginalHaarChiReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalNormWeighted%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOriginalWeightedJacobian
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalNormIndex%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFiniteIndex
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalNormCov%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateCovolume
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)
  (N : C.X.Modules) (hN : LocallyRankOne N) (σ : K →+* ℂ)
local notation "M" => originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN
local notation "hM" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim x v hx N hN
local notation "g" q:arg => (verticalFrameGeneric% verticalOriginalGenericIso)
  C hregular hdim x v hx N hN q
local notation "bA" q:arg => (verticalFrameMatrix% verticalOwnLowerBasis)
  C hregular hdim x v hx N hN q
local notation "bB" q:arg => (verticalFrameCoordinates% originalHRBasis) C M hM q
local notation "D" q:arg => (verticalFrameMatrix% verticalOwnMatrix)
  C hregular hdim x v hx N hN q
local notation "eA" q:arg => originalHaarPointScalarExtension C N hN σ q
local notation "eB" q:arg => originalHaarPointScalarExtension C M hM σ q

local notation "Λ" => originalVerticalHaarPointLambda C hregular hdim x v hx N hN σ
local notation "volA" => (verticalFrameDensity% originalPointVolumeElement) C N hN σ
local notation "volB" => (verticalFrameDensity% originalPointVolumeElement) C M hM σ

/-- The actual inverse determinant map, not a supplied norm square. -/
theorem originalVerticalHaarPointLambda_inverse_volume :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (Λ).symm volB = (σ ((D 0).det / (D 1).det))⁻¹ • volA := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hz : σ ((D 0).det / (D 1).det) ≠ 0 := (map_ne_zero σ).2 (div_ne_zero
    ((verticalFrameMatrix% verticalOwnMatrix_det_ne_zero) C hregular hdim x v hx N hN 0)
    ((verticalFrameMatrix% verticalOwnMatrix_det_ne_zero) C hregular hdim x v hx N hN 1))
  apply (Λ).injective
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_smul,
    originalVerticalHaarPointLambda_volume, smul_smul, inv_mul_cancel₀ hz, one_smul]

/-- Readback of the literal norm pullback on the same chi generator. No
isometry of two independently specified norms is an argument. -/
theorem originalVerticalHaarPointLambda_pullback_norm
    (ν : pointLambda C σ (complexLine C σ N) → ℝ)
    (hν : ∀ (c : ℂ) t, ν (c • t) = ‖c‖ * ν t) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ν ((Λ).symm volB) = ‖σ ((D 0).det / (D 1).det)‖⁻¹ * ν volA := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalVerticalHaarPointLambda_inverse_volume, hν, norm_inv]

/-- Actual determinant-norm pullback, with no independent upper norm. -/
def originalVerticalHaarTransportedNorm
    (ν : ∀ w : InfinitePlace K, pointLambda C w.embedding (complexLine C w.embedding N) → ℝ) :
    ∀ w : InfinitePlace K, pointLambda C w.embedding (complexLine C w.embedding M) → ℝ :=
  fun w t => ν w ((originalVerticalHaarPointLambda C hregular hdim x v hx N hN w.embedding).symm t)

/-- The arithmetic endpoint for the literal transported norm. This is not yet
geometric RR: identification with the fixed signed-fold canonical unit map
and its common admissible norm remains the original geometric attachment. -/
theorem originalVerticalHaarChi_transported
    (ν : ∀ w : InfinitePlace K, pointLambda C w.embedding (complexLine C w.embedding N) → ℝ)
    (hν : ∀ w (c : ℂ) t, ν w (c • t) = ‖c‖ * ν w t)
    (hνpos : ∀ w t, t ≠ 0 → 0 < ν w t) :
    (verticalFrameDensity% originalPointNormHaarChi) C M hM
        (originalVerticalHaarTransportedNorm C hregular hdim x v hx N hN ν) -
      (verticalFrameDensity% originalPointNormHaarChi) C N hN ν =
      Real.log (Nat.card ((verticalNormIndex% verticalQ) C hregular hdim x v hx N hN 0) : ℝ) -
        Real.log (Nat.card ((verticalNormIndex% verticalQ) C hregular hdim x v hx N hN 1) : ℝ) := by
  let νM := originalVerticalHaarTransportedNorm C hregular hdim x v hx N hN ν
  have hνM : ∀ w t, t ≠ 0 → 0 < νM w t := by
    intro w t ht
    let e := originalVerticalHaarPointLambda C hregular hdim x v hx N hN w.embedding
    apply hνpos w
    exact (e.symm.map_ne_zero_iff).2 ht
  have hread := (verticalNormReadback% verticalOriginalPointHaarChi_readback)
    C hregular hdim x v hx N hN ν νM hνpos hνM
  have hlog : ∀ w : InfinitePlace K,
      Real.log (νM w ((verticalFrameDensity% originalPointVolumeElement) C M hM w.embedding)) -
        Real.log (ν w ((verticalFrameDensity% originalPointVolumeElement) C N hN w.embedding)) =
      -Real.log ‖w.embedding (D 0).det‖ + Real.log ‖w.embedding (D 1).det‖ := by
    intro w
    have hc := originalVerticalHaarPointLambda_pullback_norm
      C hregular hdim x v hx N hN w.embedding (ν w) (hν w)
    have hd0 : ‖w.embedding (D 0).det‖ ≠ 0 := norm_ne_zero_iff.mpr
      ((map_ne_zero w.embedding).2 ((verticalFrameMatrix% verticalOwnMatrix_det_ne_zero)
        C hregular hdim x v hx N hN 0))
    have hd1 : ‖w.embedding (D 1).det‖ ≠ 0 := norm_ne_zero_iff.mpr
      ((map_ne_zero w.embedding).2 ((verticalFrameMatrix% verticalOwnMatrix_det_ne_zero)
        C hregular hdim x v hx N hN 1))
    have hv : ν w ((verticalFrameDensity% originalPointVolumeElement) C N hN w.embedding) ≠ 0 :=
      (hνpos w _ ((verticalFrameDensity% originalPointVolumeElement_ne_zero) C N hN w.embedding)).ne'
    change νM w ((verticalFrameDensity% originalPointVolumeElement) C M hM w.embedding) = _ at hc
    rw [hc, Real.log_mul (inv_ne_zero (by rw [map_div₀, norm_div]; exact div_ne_zero hd0 hd1)) hv,
      Real.log_inv, map_div₀, norm_div, Real.log_div hd0 hd1]
    ring
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun w _ => congrArg (fun a : ℝ => (w.mult : ℝ) * a) (hlog w))
  have hJ0 := (verticalNormWeighted% verticalOriginalJ_weightedLog) C hregular hdim x v hx N hN 0
  have hJ1 := (verticalNormWeighted% verticalOriginalJ_weightedLog) C hregular hdim x v hx N hN 1
  simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hs
  rw [← hJ0, ← hJ1] at hs
  rw [hs] at hread
  linarith only [hread]

#print axioms originalVerticalHaarPointLambda_inverse_volume
#print axioms originalVerticalHaarPointLambda_pullback_norm
#print axioms originalVerticalHaarChi_transported
end ArithCoh.Faltings.RiemannRochConstruction
