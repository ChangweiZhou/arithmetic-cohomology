import RequestProject.Jorgenson.OmegaAdjKaehler.AmbientPointExtension
import RequestProject.Jorgenson.OmegaAdjKaehler.PointDerivationCross

/-! Detection of an actual fibre point tangent by original ambient coordinates. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Archimedean.AffineSchemePoint
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ) (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V)
  (g : FibreSectionRing C σ V)
  (q : AffineSchemePoint (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g))
local instance detectionClosed : IsClosedImmersion C.embedding := C.closed
local instance detectionComplexAlgebra : Algebra ℂ (PrincipalSectionRing C σ V g) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g)
/-- Original projective coordinates detect every nonzero actual fibre point
variation; this follows from the genuine differential basis and pushout uniqueness. -/
theorem exists_ambient_coordinate_derivative_ne_zero
    (a : Fin (C.dimension + 1)) (ha : V ≤ standardOpen (𝓞 K) C.dimension a)
    : letI := pointSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
        _ ((fibreOpen_isAffine C σ V hV).basicOpen g) q
      ∀ d : Derivation ℂ (PrincipalSectionRing C σ V g) ℂ, d ≠ 0 →
    ∃ i : Fin C.dimension, d (ambientToFibre C σ V
      ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g)
      (resO ha (coordinateSection (𝓞 K) C.dimension a (a.succAbove i)))) ≠ 0 := by
  classical
  letI := pointSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    _ ((fibreOpen_isAffine C σ V hV).basicOpen g) q
  haveI := pointSectionAlgebra_scalarTower (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    _ ((fibreOpen_isAffine C σ V hV).basicOpen g) q
  intro d hd
  by_contra h
  push_neg at h
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI := ambientAlgebra C V
  letI : Algebra (AmbientSectionRing C V) ℂ := (ambientPointEvaluation C σ V hV g q).toAlgebra
  letI := affineScalarAlgebra C.toProjectiveFlatRelativeCurve (curveOpen C V)
  letI := curveSectionAlgebra C V
  letI := curvePointAlgebra C.toProjectiveFlatRelativeCurve σ (curveOpen C V)
    (hV.preimage C.embedding) g q
  haveI := curve_isScalarTower C V
  haveI := curvePointAlgebra_arithmeticTower C.toProjectiveFlatRelativeCurve σ (curveOpen C V)
    (hV.preimage C.embedding) g q
  haveI : IsScalarTower (AmbientSectionRing C V) (CurveSectionRing C V) ℂ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (𝓞 K) (AmbientSectionRing C V) ℂ :=
    IsScalarTower.to₁₂₄ (𝓞 K) (AmbientSectionRing C V) (CurveSectionRing C V) ℂ
  let dA := restrictAmbientPointDerivation C σ V hV g q d
  have he : dA.val.liftKaehlerDifferential = 0 := by
    apply (ambientDifferentialBasis C hV a ha).ext
    intro i
    rw [ambientDifferentialBasis_apply, Derivation.liftKaehlerDifferential_comp_D]
    exact (dA.property _).trans (h i)
  have hz : ∀ r : AmbientSectionRing C V, dA.val r = 0 := by
    intro r
    rw [← Derivation.liftKaehlerDifferential_comp_D, he]
    rfl
  apply hd
  apply derivation_ext_fibre C σ hV g
  intro r
  rw [← dA.property]
  exact hz r

end ArithCoh.Jorgenson.OmegaAdjKaehler
