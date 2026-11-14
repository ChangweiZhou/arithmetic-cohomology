import RequestProject.Jorgenson.OmegaAdjKaehler.FibreDerivations
import RequestProject.Jorgenson.OmegaAdjKaehler.SectionPointAlgebras

/-! Extend an ORIGINAL arithmetic affine point derivation to the actual
complex-fibre principal open. The target action is the same genuine point's
complex residue field throughout quotient/base change/localization. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Archimedean.AffineSchemePoint
open ArithCoh.Geom
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : C.X.Opens) (hU : IsAffineOpen U)
variable (g : Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U))
variable (q : AffineSchemePoint (complexFibreMap C σ) ((complexFibre C σ).basicOpen g))

/-- The original curve section ring acts on the actual complex residue field
through geometric pullback and the same point evaluation. -/
def curvePointAlgebra : Algebra Γ(C.X, U) ℂ :=
  letI := affineSectionAlgebra (complexFibreMap C σ) (complexFibreι C σ ⁻¹ᵁ U)
  ((pointSectionAlgHom (complexFibreMap C σ) _ (complexFibreAffine_isAffineOpen C σ U hU) (mapOfLE (complexFibreMap C σ) (((complexFibre C σ)).basicOpen_le g) q)).toRingHom.comp
    ((complexFibreι C σ).app U).hom).toAlgebra

/-- The original arithmetic scalar action and the actual curve section
point action form a scalar tower; compatibility is proved from geometry. -/
theorem curvePointAlgebra_arithmeticTower :
    letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
    letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
    letI := curvePointAlgebra C σ U hU g q
    IsScalarTower (𝓞 K) Γ(C.X, U) ℂ := by
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
  letI := affineSectionAlgebra (complexFibreMap C σ) (complexFibreι C σ ⁻¹ᵁ U)
  letI := fibreSectionAlgebra C σ U
  letI := fibreArithAlgebra C σ U
  letI := pointSectionAlgebra (complexFibreMap C σ) _ (complexFibreAffine_isAffineOpen C σ U hU) (mapOfLE (complexFibreMap C σ) (((complexFibre C σ)).basicOpen_le g) q)
  letI := curvePointAlgebra C σ U hU g q
  haveI := complexFibreAffine_isScalarTower_arith C σ U
  haveI := complexFibreAffine_isScalarTower_complex C σ U hU
  haveI := pointSectionAlgebra_scalarTower (complexFibreMap C σ) _ (complexFibreAffine_isAffineOpen C σ U hU) (mapOfLE (complexFibreMap C σ) (((complexFibre C σ)).basicOpen_le g) q)
  haveI : IsScalarTower (𝓞 K) Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) ℂ := IsScalarTower.to₁₃₄ (𝓞 K) ℂ Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) ℂ
  haveI : IsScalarTower Γ(C.X, U) Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact IsScalarTower.to₁₂₄ (𝓞 K) Γ(C.X, U) Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) ℂ

/-- Construct the complex-fibre point derivation and its exact value on every
ORIGINAL arithmetic section. The pushout and localization are the actual
geometric ones; no extension map or scalar equality is assumed. -/
def extendCurvePointDerivation
    (d : letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
      letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
      letI := curvePointAlgebra C σ U hU g q
      Derivation (𝓞 K) Γ(C.X, U) ℂ) :
    letI := affineSectionAlgebra (complexFibreMap C σ) ((complexFibre C σ).basicOpen g)
    letI := pointSectionAlgebra (complexFibreMap C σ) ((complexFibre C σ).basicOpen g) ((complexFibreAffine_isAffineOpen C σ U hU).basicOpen g) q
    {δ : Derivation ℂ Γ((complexFibre C σ), ((complexFibre C σ).basicOpen g)) ℂ // ∀ s : Γ(C.X, U),
      δ (resO (((complexFibre C σ)).basicOpen_le g) ((complexFibreι C σ).app U s)) = d s} := by
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI : Algebra (𝓞 K) Γ(C.X, U) := affineScalarAlgebra C U
  letI := affineSectionAlgebra (complexFibreMap C σ) (complexFibreι C σ ⁻¹ᵁ U)
  letI := affineSectionAlgebra (complexFibreMap C σ) ((complexFibre C σ).basicOpen g)
  letI := fibreSectionAlgebra C σ U
  letI := fibreArithAlgebra C σ U
  letI : Algebra Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) Γ((complexFibre C σ), ((complexFibre C σ).basicOpen g)) := (affineSectionRestriction (((complexFibre C σ)).basicOpen_le g)).hom.toAlgebra
  letI := pointSectionAlgebra (complexFibreMap C σ) _ (complexFibreAffine_isAffineOpen C σ U hU) (mapOfLE (complexFibreMap C σ) (((complexFibre C σ)).basicOpen_le g) q)
  letI := pointSectionAlgebra (complexFibreMap C σ) ((complexFibre C σ).basicOpen g) ((complexFibreAffine_isAffineOpen C σ U hU).basicOpen g) q
  letI := curvePointAlgebra C σ U hU g q
  haveI := complexFibreAffine_isScalarTower_arith C σ U
  haveI := complexFibreAffine_isScalarTower_complex C σ U hU
  haveI := pointSectionAlgebra_scalarTower (complexFibreMap C σ) _ (complexFibreAffine_isAffineOpen C σ U hU) (mapOfLE (complexFibreMap C σ) (((complexFibre C σ)).basicOpen_le g) q)
  haveI := pointSectionAlgebra_scalarTower (complexFibreMap C σ) ((complexFibre C σ).basicOpen g) ((complexFibreAffine_isAffineOpen C σ U hU).basicOpen g) q
  haveI : IsScalarTower (𝓞 K) Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) ℂ := IsScalarTower.to₁₃₄ (𝓞 K) ℂ Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) ℂ
  haveI : IsScalarTower Γ(C.X, U) Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := curvePointAlgebra_arithmeticTower C σ U hU g q
  haveI := complexFibreAffine_isPushout C σ U hU
  haveI : IsScalarTower ℂ Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) Γ((complexFibre C σ), ((complexFibre C σ).basicOpen g)) := IsScalarTower.of_algebraMap_eq fun z =>
    (congrArg (fun φ => φ.hom z) (affineSectionScalarMap_restrict (complexFibreMap C σ) (((complexFibre C σ)).basicOpen_le g))).symm
  haveI : IsScalarTower Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) Γ((complexFibre C σ), ((complexFibre C σ).basicOpen g)) ℂ :=
    pointSectionAlgebra_restrictionTower (complexFibreMap C σ) (complexFibreAffine_isAffineOpen C σ U hU) ((complexFibreAffine_isAffineOpen C σ U hU).basicOpen g) (((complexFibre C σ)).basicOpen_le g) q
  haveI := (complexFibreAffine_isAffineOpen C σ U hU).isLocalization_basicOpen g
  let dB := pushoutDerivation (K := ℂ) (S := Γ(C.X, U)) (B := Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U)) d
  refine ⟨localizationDerivation (Submonoid.powers g) dB, fun s => ?_⟩
  change localizationDerivation (Submonoid.powers g) dB
    (algebraMap Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) Γ((complexFibre C σ), ((complexFibre C σ).basicOpen g)) (algebraMap Γ(C.X, U) Γ(complexFibre C σ, complexFibreι C σ ⁻¹ᵁ U) s)) = d s
  rw [localizationDerivation_algebraMap, pushoutDerivation_algebraMap]

end ArithCoh.Jorgenson.OmegaAdjKaehler
