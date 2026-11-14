import RequestProject.Jorgenson.OmegaAdjKaehler.FibrePointExtension

/-! Restrict an actual complex-fibre point derivation to the original
arithmetic curve sections. All source/target actions come from the same point;
no compatibility of point scalar actions is supplied as an input. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Archimedean.AffineSchemePoint ArithCoh.Geom
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : C.X.Opens) (hU : IsAffineOpen U)
  (g : Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U))
  (q : AffineSchemePoint (complexFibreMap C σ) ((complexFibre C σ).basicOpen g))

/-- The actual restriction and its value on every original arithmetic
section. This is the point-derivation arrow opposite to base extension. -/
def restrictCurvePointDerivation
    (δ : letI := affineSectionAlgebra (complexFibreMap C σ) ((complexFibre C σ).basicOpen g)
      letI := pointSectionAlgebra (complexFibreMap C σ) _
        ((complexFibreAffine_isAffineOpen C σ U hU).basicOpen g) q
      Derivation ℂ Γ(complexFibre C σ, (complexFibre C σ).basicOpen g) ℂ) :
    letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
    letI := affineScalarAlgebra C U
    letI := curvePointAlgebra C σ U hU g q
    {d : Derivation (𝓞 K) Γ(C.X, U) ℂ // ∀ s : Γ(C.X, U),
      d s = δ (resO ((complexFibre C σ).basicOpen_le g) ((complexFibreι C σ).app U s))} := by
  let S : Type := Γ(C.X, U)
  let B : Type := Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U)
  let ZR : Type := Γ(complexFibre C σ, (complexFibre C σ).basicOpen g)
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI := affineScalarAlgebra C U
  letI := affineSectionAlgebra (complexFibreMap C σ) (complexFibreι C σ ⁻¹ᵁ U)
  letI := affineSectionAlgebra (complexFibreMap C σ) ((complexFibre C σ).basicOpen g)
  letI := fibreSectionAlgebra C σ U
  letI := fibreArithAlgebra C σ U
  letI : Algebra B ZR := (affineSectionRestriction ((complexFibre C σ).basicOpen_le g)).hom.toAlgebra
  letI : Algebra S ZR :=
    ((affineSectionRestriction ((complexFibre C σ).basicOpen_le g)).hom.comp
      (algebraMap S B)).toAlgebra
  letI : Algebra (𝓞 K) ZR :=
    ((affineSectionRestriction ((complexFibre C σ).basicOpen_le g)).hom.comp
      (algebraMap (𝓞 K) B)).toAlgebra
  letI := pointSectionAlgebra (complexFibreMap C σ) _
    (complexFibreAffine_isAffineOpen C σ U hU)
    (mapOfLE (complexFibreMap C σ) ((complexFibre C σ).basicOpen_le g) q)
  letI := pointSectionAlgebra (complexFibreMap C σ) _
    ((complexFibreAffine_isAffineOpen C σ U hU).basicOpen g) q
  letI := curvePointAlgebra C σ U hU g q
  haveI := complexFibreAffine_isScalarTower_arith C σ U
  haveI := complexFibreAffine_isScalarTower_complex C σ U hU
  haveI := pointSectionAlgebra_scalarTower (complexFibreMap C σ) _
    (complexFibreAffine_isAffineOpen C σ U hU)
    (mapOfLE (complexFibreMap C σ) ((complexFibre C σ).basicOpen_le g) q)
  haveI := pointSectionAlgebra_scalarTower (complexFibreMap C σ) _
    ((complexFibreAffine_isAffineOpen C σ U hU).basicOpen g) q
  haveI : IsScalarTower ℂ B ZR := IsScalarTower.of_algebraMap_eq fun z =>
    (congrArg (fun φ => φ.hom z)
      (affineSectionScalarMap_restrict (complexFibreMap C σ) ((complexFibre C σ).basicOpen_le g))).symm
  haveI : IsScalarTower B ZR ℂ := pointSectionAlgebra_restrictionTower (complexFibreMap C σ)
    (complexFibreAffine_isAffineOpen C σ U hU)
    ((complexFibreAffine_isAffineOpen C σ U hU).basicOpen g) ((complexFibre C σ).basicOpen_le g) q
  haveI : IsScalarTower S B ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (𝓞 K) B ZR := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S B ZR := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (𝓞 K) B ℂ := IsScalarTower.to₁₃₄ (𝓞 K) ℂ B ℂ
  haveI : IsScalarTower (𝓞 K) ℂ ZR := IsScalarTower.to₁₂₄ (𝓞 K) ℂ B ZR
  haveI : IsScalarTower (𝓞 K) S ZR := IsScalarTower.to₁₂₄ (𝓞 K) S B ZR
  haveI : IsScalarTower (𝓞 K) ZR ℂ := IsScalarTower.to₁₃₄ (𝓞 K) B ZR ℂ
  haveI : IsScalarTower S ZR ℂ := IsScalarTower.to₁₃₄ S B ZR ℂ
  haveI := curvePointAlgebra_arithmeticTower C σ U hU g q
  refine ⟨(δ.restrictScalars (𝓞 K)).compAlgebraMap S, fun s => ?_⟩
  rfl

end ArithCoh.Jorgenson.OmegaAdjKaehler
