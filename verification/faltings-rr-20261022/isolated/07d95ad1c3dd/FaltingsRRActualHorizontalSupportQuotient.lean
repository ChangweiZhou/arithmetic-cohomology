import FaltingsRRActualHorizontalTensorChart
import RequestProject.Archimedean.ThetaFamily.OriginalOpenCartesianIdeal

/-! The SAME arithmetic quotient on the accepted original tensor chart.
Only tensor-product pushout pasting, isoSpec naturality, open restriction,
and the original support pullback are used. No evaluation map is replaced.
SOURCE ONLY until the central whole-source check accepts this file. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.H1BaseChange ArithCoh.Archimedean.ThetaFamily
open scoped TensorProduct Classical
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualTensorChart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualHorizontalTensorChart
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (p : (actualLines% actualRRPrime) C) (U : C.X.Opens)
  (hU : IsAffineOpen U) (σ : K →+* ℂ)
local notation "i" => (actualLines% actualRRPrimeImmersion) C p
local notation "V" => (i ⁻¹ᵁ U)
local notation "j" => (i ∣_ U)
local notation "S" => U.toScheme.presheaf.obj (Opposite.op ⊤)
local notation "Q" => (V).toScheme.presheaf.obj (Opposite.op ⊤)
local notation "φ" => σ.comp (algebraMap (𝓞 K) K)
local notation "g" => U.ι ≫ C.f
local instance : IsClosedImmersion i :=
  (actualLines% actualRRPrimeImmersion_isClosedImmersion) C p
local instance : Algebra (𝓞 K) S := (g).sectionsAlgebra ⊤
local instance : Algebra S Q := (j).appTop.hom.toAlgebra
local instance : Algebra (𝓞 K) Q :=
  ((j).appTop.hom.comp (algebraMap (𝓞 K) S)).toAlgebra
local instance : IsScalarTower (𝓞 K) S Q := IsScalarTower.of_algebraMap_eq' rfl
attribute [local instance] Algebra.TensorProduct.rightAlgebra
local notation "ε" => (Algebra.TensorProduct.map (.id ℂ ℂ)
  (IsScalarTower.toAlgHom (𝓞 K) S Q)).toRingHom
local notation "sS" => (Algebra.TensorProduct.includeRight.toRingHom : S →+* ℂ ⊗[𝓞 K] S)
local notation "sQ" => (Algebra.TensorProduct.includeRight.toRingHom : Q →+* ℂ ⊗[𝓞 K] Q)
local notation "u" => (actualTensorChart% actualRRHorizontalAffine_originalTensorChart) C U hU σ
local instance : IsOpenImmersion (u) :=
  (actualTensorChart% actualRRHorizontalAffine_originalTensorChart_open) C U hU σ

include hU in
/-- Pasting existing tensor pushouts gives the actual tensor quotient square. -/
private theorem actualRRHorizontalAffine_tensorQuotientSquare :
    letI : IsAffine U.toScheme := hU
    letI : IsAffine (V).toScheme := hU.preimage i
    letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
    IsPullback (Spec.map (CommRingCat.ofHom ε))
      (Spec.map (CommRingCat.ofHom sQ))
      (Spec.map (CommRingCat.ofHom sS)) (Spec.map (j).appTop) := by
  letI : IsAffine U.toScheme := hU
  letI : IsAffine (V).toScheme := hU.preimage i
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  have hleft :
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : ℂ →+* ℂ ⊗[𝓞 K] S) ≫
        CommRingCat.ofHom ε =
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : ℂ →+* ℂ ⊗[𝓞 K] Q) := by
    ext z
    simp
  have hright : (j).appTop ≫ CommRingCat.ofHom sQ =
      CommRingCat.ofHom sS ≫ CommRingCat.ofHom ε := by
    ext z
    simp
    rw [show algebraMap S Q = (j).appTop.hom from rfl]
    simp only [Scheme.Hom.appTop, morphismRestrict_app', Scheme.Hom.preimage_top]
  have houter : IsPushout
      (CommRingCat.ofHom (algebraMap (𝓞 K) S) ≫ (j).appTop)
      (CommRingCat.ofHom (algebraMap (𝓞 K) ℂ))
      (CommRingCat.ofHom sQ)
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : ℂ →+* ℂ ⊗[𝓞 K] S) ≫
        CommRingCat.ofHom ε) := by
    rw [hleft]
    exact (CommRingCat.isPushout_tensorProduct (𝓞 K) ℂ Q).flip
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (houter.of_left hright (CommRingCat.isPushout_tensorProduct (𝓞 K) ℂ S).flip)).flip

/-- The outer square uses the original immersion and original affine rings. -/
private theorem actualRRHorizontalAffine_originalQuotientOuterSquare :
    letI : IsAffine U.toScheme := hU
    letI : IsAffine (V).toScheme := hU.preimage i
    letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
    IsPullback (Spec.map (CommRingCat.ofHom ε))
      (Spec.map (CommRingCat.ofHom sQ) ≫ (V).toScheme.isoSpec.inv ≫ (V).ι)
      (Spec.map (CommRingCat.ofHom sS) ≫ U.toScheme.isoSpec.inv ≫ U.ι) i := by
  letI : IsAffine U.toScheme := hU
  letI : IsAffine (V).toScheme := hU.preimage i
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  have hspec : IsPullback (Spec.map (j).appTop) (V).toScheme.isoSpec.inv
      U.toScheme.isoSpec.inv j :=
    IsPullback.of_vert_isIso ⟨Scheme.isoSpec_inv_naturality j⟩
  simpa only [Category.assoc] using
    ((actualRRHorizontalAffine_tensorQuotientSquare C p U hU σ).paste_vert hspec).paste_vert
      (isPullback_morphismRestrict i U)

/-- The accepted chart-first equality is the only chart transport used. -/
private theorem actualRRHorizontalAffine_originalQuotientChartOuterSquare :
    letI : IsAffine U.toScheme := hU
    letI : IsAffine (V).toScheme := hU.preimage i
    letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
    IsPullback (Spec.map (CommRingCat.ofHom ε))
      (Spec.map (CommRingCat.ofHom sQ) ≫ (V).toScheme.isoSpec.inv ≫ (V).ι)
      ((u) ≫ complexFibreι C σ) i := by
  letI : IsAffine U.toScheme := hU
  letI : IsAffine (V).toScheme := hU.preimage i
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  rw [(actualTensorChart% actualRRHorizontalAffine_originalTensorChart_first) C U hU σ]
  exact actualRRHorizontalAffine_originalQuotientOuterSquare C p U hU σ

run_cmd do (← IO.getStderr).putStrLn "ORIGINAL_SUPPORT_QUOTIENT: same arithmetic quotient outer square"

variable (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (actualLines% actualRRHorizontalCartier) C hregular hdim p hp

/-- Existing pullback pasting, transported to the SAME original complex fibre. -/
private theorem actualRRHorizontalAffine_originalSupportSquare :
    IsPullback (arithmeticComplexSupportInclusion C σ (E))
      (arithmeticComplexSupportFirst C σ (E)) (complexFibreι C σ) i := by
  refine (IsPullback.of_hasPullback (E).ι
      (pullback.fst C.f (complexArithmeticBaseMap K σ))).flip.of_iso
    (pullbackRightPullbackFstIso C.f (complexArithmeticBaseMap K σ) (E).ι)
    (complexFibreDirectIso C σ).symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [arithmeticComplexSupportInclusion, arithmeticDirectSupportInclusion,
      Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  · simp only [arithmeticComplexSupportFirst, Iso.refl_hom, Category.comp_id,
      pullbackRightPullbackFstIso_hom_fst]
  · rw [← complexFibreDirectIso_hom_fst C σ]
    simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Category.assoc,
      Iso.inv_hom_id_assoc]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl

/-- Canonical lift into the original support, not a chosen evaluation. -/
private def actualRRHorizontalAffine_originalSupportChart :
    letI : IsAffine U.toScheme := hU
    letI : IsAffine (V).toScheme := hU.preimage i
    letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
    Spec (CommRingCat.of (ℂ ⊗[𝓞 K] Q)) ⟶ arithmeticComplexSupport C σ (E) := by
  letI : IsAffine U.toScheme := hU
  letI : IsAffine (V).toScheme := hU.preimage i
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  exact (actualRRHorizontalAffine_originalSupportSquare C p σ hregular hdim hp).lift
    (Spec.map (CommRingCat.ofHom ε) ≫ (u))
    (Spec.map (CommRingCat.ofHom sQ) ≫ (V).toScheme.isoSpec.inv ≫ (V).ι)
    (by rw [Category.assoc,
      (actualRRHorizontalAffine_originalQuotientChartOuterSquare C p U hU σ).w])

/-- Exact original quotient square obtained by cancellation of the existing
support pullback. No quotient comparison or sheaf IsIso is supplied. -/
private theorem actualRRHorizontalAffine_originalSupportCartesian :
    letI : IsAffine U.toScheme := hU
    letI : IsAffine (V).toScheme := hU.preimage i
    letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
    IsPullback (Spec.map (CommRingCat.ofHom ε))
      (actualRRHorizontalAffine_originalSupportChart C p U hU σ hregular hdim hp)
      (u) (arithmeticComplexSupportInclusion C σ (E)) := by
  letI : IsAffine U.toScheme := hU
  letI : IsAffine (V).toScheme := hU.preimage i
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  exact (actualRRHorizontalAffine_originalQuotientChartOuterSquare C p U hU σ).of_bot'
    (actualRRHorizontalAffine_originalSupportSquare C p σ hregular hdim hp)

/-- Literal original ideal restriction receiver for this actual chart. -/
private def actualRRHorizontalAffine_originalSupportKernelIso :
    letI : IsAffine U.toScheme := hU
    letI : IsAffine (V).toScheme := hU.preimage i
    letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
    ((arithmeticComplexSupportInclusion C σ (E)).ker.toModules).restrict (u) ≅
      (Spec.map (CommRingCat.ofHom ε)).ker.toModules := by
  letI : IsAffine U.toScheme := hU
  letI : IsAffine (V).toScheme := hU.preimage i
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  letI : IsOpenImmersion (u) :=
    (actualTensorChart% actualRRHorizontalAffine_originalTensorChart_open) C U hU σ
  exact originalOpenCartesianIdealIso (arithmeticComplexSupportInclusion C σ (E))
    (Spec.map (CommRingCat.ofHom ε))
    (actualRRHorizontalAffine_originalSupportChart C p U hU σ hregular hdim hp) (u)
    (actualRRHorizontalAffine_originalSupportCartesian C p U hU σ hregular hdim hp)

private theorem actualRRHorizontalAffine_originalSupportKernelIso_inclusion :
    letI : IsAffine U.toScheme := hU
    letI : IsAffine (V).toScheme := hU.preimage i
    letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
    (actualRRHorizontalAffine_originalSupportKernelIso C p U hU σ hregular hdim hp).hom ≫
      (Spec.map (CommRingCat.ofHom ε)).ker.toModulesι =
    (Scheme.Modules.restrictFunctor (u)).map
        (arithmeticComplexSupportInclusion C σ (E)).ker.toModulesι ≫
      (Scheme.Modules.restrictUnitIso (u)).hom := by
  letI : IsAffine U.toScheme := hU
  letI : IsAffine (V).toScheme := hU.preimage i
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  letI : IsOpenImmersion (u) :=
    (actualTensorChart% actualRRHorizontalAffine_originalTensorChart_open) C U hU σ
  exact originalOpenCartesianIdealIso_inclusion (arithmeticComplexSupportInclusion C σ (E))
    (Spec.map (CommRingCat.ofHom ε))
    (actualRRHorizontalAffine_originalSupportChart C p U hU σ hregular hdim hp) (u)
    (actualRRHorizontalAffine_originalSupportCartesian C p U hU σ hregular hdim hp)

run_cmd do (← IO.getStderr).putStrLn "ORIGINAL_SUPPORT_QUOTIENT: canonical lift and original ideal inclusion"
#print axioms actualRRHorizontalAffine_tensorQuotientSquare
#print axioms actualRRHorizontalAffine_originalQuotientChartOuterSquare
#print axioms actualRRHorizontalAffine_originalSupportSquare
#print axioms actualRRHorizontalAffine_originalSupportCartesian
#print axioms actualRRHorizontalAffine_originalSupportKernelIso
#print axioms actualRRHorizontalAffine_originalSupportKernelIso_inclusion
end ArithCoh.Faltings.RiemannRochConstruction
