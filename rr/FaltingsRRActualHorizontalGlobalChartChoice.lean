import FaltingsRRActualHorizontalTensorChart
import FaltingsRRActualSignedDivisorLines
import RequestProject.DRR.Divisor.InsertionKernelLocalFramesCore

/-! UNCOMPILED SOURCE-ONLY API application. No compiler was run for this file.
Selects an original arithmetic affine frame and identifies the range of the
already accepted tensor chart. No new atlas, divisor, or Green datum is built. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.H1BaseChange
open scoped TensorProduct Classical
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualTensorChart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalTensorChart
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]

/-- Direct affine refinement of the original negative-prime restriction frame. -/
private theorem actualRRPrimeNegative_exists_affineFrame
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p : (actualLines% actualRRPrime) C) (x : C.X) :
    ∃ U : C.X.Opens, IsAffineOpen U ∧ x ∈ U ∧ Nonempty
      (((actualLines% actualRRPrimeNegative) C p).restrict U.ι ≅
        SheafOfModules.unit U.toScheme.ringCatSheaf) := by
  obtain ⟨V, hxV, ⟨eV⟩⟩ :=
    (actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p x
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hxV
  exact ⟨U, hU, hxU, ⟨ArithCoh.DRR.Divisor.insertionFrameOnSmallerOpen
    ((actualLines% actualRRPrimeNegative) C p) V eV U hUV⟩⟩

variable (U : C.X.Opens) (hU : IsAffineOpen U) (σ : K →+* ℂ)
local notation "φ" => σ.comp (algebraMap (𝓞 K) K)
local notation "g" => U.ι ≫ C.f
local notation "S" => U.toScheme.presheaf.obj (Opposite.op ⊤)
local notation "O" => affineBaseChangeChartOpen (g) (φ) ⊤
local notation "u" => (actualTensorChart% actualRRHorizontalAffine_originalTensorChart) C U hU σ

/-- The accepted chart is exactly the original arithmetic-open inverse image. -/
private theorem actualRRHorizontalAffine_originalTensorChart_opensRange :
    letI : IsAffine U.toScheme := hU
    letI := (φ).toAlgebra
    letI := (g).sectionsAlgebra ⊤
    letI : IsOpenImmersion (u) :=
      (actualTensorChart% actualRRHorizontalAffine_originalTensorChart_open) C U hU σ
    (u).opensRange = complexFibreι C σ ⁻¹ᵁ U := by
  letI : IsAffine U.toScheme := hU
  letI := (φ).toAlgebra
  letI := (g).sectionsAlgebra ⊤
  letI : IsOpenImmersion (u) :=
    (actualTensorChart% actualRRHorizontalAffine_originalTensorChart_open) C U hU σ
  let c := pullback.congrHom (rfl : C.f = C.f)
    (complexArithmeticBaseMap_eq_spec K σ).symm
  let e := c ≪≫ (complexFibreDirectIso C σ).symm
  let r :=
    (affineBaseChangeChartTensorIso (g) (φ) ⊤ (isAffineOpen_top U.toScheme)).inv ≫
      (O).ι ≫
      (pullbackRightPullbackFstIso C.f (Spec.map (CommRingCat.ofHom (φ))) U.ι).inv
  haveI : IsIso (O).ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top (O).ι
      (by simp [affineBaseChangeChartOpen])
  haveI : IsIso r := by dsimp only [r]; infer_instance
  have he : e.inv ≫ pullback.fst C.f (Spec.map (CommRingCat.ofHom (φ))) =
      complexFibreι C σ := by
    dsimp only [e, c, Iso.trans_inv, Iso.symm_inv]
    simp only [Category.assoc, pullback.congrHom_inv, pullback.map,
      pullback.lift_fst, Category.comp_id]
    exact complexFibreDirectIso_hom_fst C σ
  have h : (r ≫
      pullback.snd U.ι (pullback.fst C.f (Spec.map (CommRingCat.ofHom (φ)))) ≫
      e.hom).opensRange = complexFibreι C σ ⁻¹ᵁ U := by
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp,
      Scheme.Hom.opensRange_pullbackSnd, Scheme.Opens.opensRange_ι]
    change e.symm.inv ''ᵁ
      (pullback.fst C.f (Spec.map (CommRingCat.ofHom (φ))) ⁻¹ᵁ U) = _
    rw [Scheme.Hom.inv_image, ← Scheme.Hom.comp_preimage]
    change (e.inv ≫ pullback.fst C.f (Spec.map (CommRingCat.ofHom (φ)))) ⁻¹ᵁ U = _
    rw [he]
  change ((affineBaseChangeChartTensorIso (g) (φ) ⊤
      (isAffineOpen_top U.toScheme)).inv ≫
    (O).ι ≫
    (pullbackRightPullbackFstIso C.f (Spec.map (CommRingCat.ofHom (φ))) U.ι).inv ≫
    pullback.snd U.ι (pullback.fst C.f (Spec.map (CommRingCat.ofHom (φ)))) ≫
    c.hom ≫ (complexFibreDirectIso C σ).inv).opensRange = _
  simpa only [r, e, c, Iso.trans_hom, Iso.symm_hom, Category.assoc] using h

end ArithCoh.Faltings.RiemannRochConstruction

namespace ArithCoh.Faltings.RiemannRochConstruction
#print axioms actualRRPrimeNegative_exists_affineFrame
#print axioms actualRRHorizontalAffine_originalTensorChart_opensRange
end ArithCoh.Faltings.RiemannRochConstruction
