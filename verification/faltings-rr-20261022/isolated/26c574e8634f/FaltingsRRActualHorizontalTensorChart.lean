import FaltingsRRActualHorizontalAffineIdeal
import FaltingsRROriginalQuotientDefinitions
import RequestProject.Archimedean.H1BaseChange.AffineChartTensorSections

/-! Literal application of the existing arbitrary-base affine chart at the
whole open of U.toScheme. It retains Γ(U.toScheme,top), the exact carrier of
the accepted actual flat-kernel normalization. No tensor chart is rebuilt. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.H1BaseChange
open scoped TensorProduct Classical
local macro "actualAffine%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualHorizontalAffineIdeal
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (U : C.X.Opens) (hU : IsAffineOpen U) (σ : K →+* ℂ)
local notation "g" => U.ι ≫ C.f
local notation "φ" => σ.comp (algebraMap (𝓞 K) K)
local notation "S" => U.toScheme.presheaf.obj (Opposite.op ⊤)
local notation "Z" => pullback (g) (Spec.map (CommRingCat.ofHom (φ)))
local notation "O" => affineBaseChangeChartOpen (g) (φ) ⊤

/-- The exact actual affine source action, not a new section-ring convention. -/
private theorem actualRRHorizontalAffine_topSectionAlgebra :
    (g).sectionsAlgebra ⊤ =
      (actualAffine% actualRRHorizontalAffine_sourceAlgebra) (C := C) (U := U) := by
  apply Algebra.algebra_ext
  intro r
  change ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ≫
    (g).appLE ⊤ ⊤ le_top).hom r = baseHom (g) r
  simp [Scheme.Hom.appLE, baseHom]
  rfl

run_cmd do (← IO.getStderr).putStrLn "ACTUAL_TENSOR_CHART: original top-section scalar action"

/-- Existing chart, with the original arithmetic affine chart projection. -/
@[reassoc] private theorem actualRRHorizontalAffine_tensorChart_projection :
    letI : IsAffine U.toScheme := hU
    letI := (φ).toAlgebra
    letI := (g).sectionsAlgebra ⊤
    (affineBaseChangeChartTensorIso (g) (φ) ⊤ (isAffineOpen_top U.toScheme)).hom ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight.toRingHom : S →+* ℂ ⊗[𝓞 K] S)) ≫
      U.toScheme.isoSpec.inv =
    (O).ι ≫ pullback.fst (g) (Spec.map (CommRingCat.ofHom (φ))) := by
  letI : IsAffine U.toScheme := hU
  letI := (φ).toAlgebra
  letI := (g).sectionsAlgebra ⊤
  rw [← IsAffineOpen.fromSpec_top (X := U.toScheme), ← Category.assoc,
    affineChartTensorIso_hom_right]
  simp only [IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc,
    morphismRestrict_ι, affineBaseChangeChartOpen]

/-- Existing section-ring transport sends 1 tensor the original equation to
its literal first-projection pullback, on the SAME top-section carrier. -/
private theorem actualRRHorizontalAffine_tensorChart_one_tensor (t : S) :
    letI : IsAffine U.toScheme := hU
    letI := (φ).toAlgebra
    letI := (g).sectionsAlgebra ⊤
    affineChartTensorSectionRingEquiv (g) (φ) ⊤ (isAffineOpen_top U.toScheme)
      ((1 : ℂ) ⊗ₜ[𝓞 K] t) =
    (pullback.fst (g) (Spec.map (CommRingCat.ofHom (φ)))).app ⊤ t := by
  letI : IsAffine U.toScheme := hU
  exact affineChartTensorSectionRingEquiv_includeRight
    (g) (φ) ⊤ (isAffineOpen_top U.toScheme) t

run_cmd do (← IO.getStderr).putStrLn "ACTUAL_TENSOR_CHART: existing projection and one-tensor transport"

/-- Existing affine-chart inverse followed only by the original pullback
pasting and complex-fibre comparison. No newly chosen chart map. -/
private def actualRRHorizontalAffine_originalTensorChart :
    letI : IsAffine U.toScheme := hU
    letI := (φ).toAlgebra
    letI := (g).sectionsAlgebra ⊤
    Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S)) ⟶ complexFibre C σ := by
  letI : IsAffine U.toScheme := hU
  letI := (φ).toAlgebra
  letI := (g).sectionsAlgebra ⊤
  exact (affineBaseChangeChartTensorIso (g) (φ) ⊤ (isAffineOpen_top U.toScheme)).inv ≫
    (O).ι ≫
    (pullbackRightPullbackFstIso C.f (Spec.map (CommRingCat.ofHom (φ))) U.ι).inv ≫
    pullback.snd U.ι (pullback.fst C.f (Spec.map (CommRingCat.ofHom (φ)))) ≫
    (pullback.congrHom (rfl : C.f = C.f) (complexArithmeticBaseMap_eq_spec K σ).symm).hom ≫
    (complexFibreDirectIso C σ).inv

private theorem actualRRHorizontalAffine_originalTensorChart_open :
    letI : IsAffine U.toScheme := hU
    letI := (φ).toAlgebra
    letI := (g).sectionsAlgebra ⊤
    IsOpenImmersion (actualRRHorizontalAffine_originalTensorChart C U hU σ) := by
  letI : IsAffine U.toScheme := hU
  letI := (φ).toAlgebra
  letI := (g).sectionsAlgebra ⊤
  dsimp only [actualRRHorizontalAffine_originalTensorChart]
  infer_instance

/-- Exact missing endpoint of the prior affine ideal receiver: this chart
composes with complexFibreι to the literal includeRight arithmetic map. -/
private theorem actualRRHorizontalAffine_originalTensorChart_first :
    letI : IsAffine U.toScheme := hU
    letI := (φ).toAlgebra
    letI := (g).sectionsAlgebra ⊤
    actualRRHorizontalAffine_originalTensorChart C U hU σ ≫ complexFibreι C σ =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight.toRingHom : S →+* ℂ ⊗[𝓞 K] S)) ≫
        U.toScheme.isoSpec.inv ≫ U.ι := by
  letI : IsAffine U.toScheme := hU
  letI := (φ).toAlgebra
  letI := (g).sectionsAlgebra ⊤
  rw [← complexFibreDirectIso_hom_fst C σ]
  simp only [actualRRHorizontalAffine_originalTensorChart, Category.assoc,
    Iso.inv_hom_id_assoc, pullback.congrHom_hom, pullback.map, pullback.lift_fst,
    Category.comp_id, pullbackRightPullbackFstIso_inv_snd_fst]
  rw [← actualRRHorizontalAffine_tensorChart_projection_assoc C U hU σ U.ι]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

run_cmd do (← IO.getStderr).putStrLn "ACTUAL_TENSOR_CHART: original complex-fibre projection"
#print axioms actualRRHorizontalAffine_topSectionAlgebra
#print axioms actualRRHorizontalAffine_tensorChart_projection
#print axioms actualRRHorizontalAffine_tensorChart_one_tensor
#print axioms actualRRHorizontalAffine_originalTensorChart_open
#print axioms actualRRHorizontalAffine_originalTensorChart_first
end ArithCoh.Faltings.RiemannRochConstruction
