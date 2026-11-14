import RequestProject.Jorgenson.OmegaAdjKaehler.AtlasData
import RequestProject.Jorgenson.OmegaAdjKaehler.CoordinateFrameTransition

/-! Equality of the original omegaAdj and actual Kähler frame transitions
as algebraic sections, before analytic evaluation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneDualLine
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance algebraicTransitionComplexAlgebra (Z : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) :
    Algebra ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, Z) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) Z
local instance algebraicTransitionClosed : IsClosedImmersion C.embedding := C.closed

theorem normalizedFrame_transition_eq_cotangent
    {c c' : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
    (D : AdjunctionChart C σ hSmooth c) (D' : AdjunctionChart C σ hSmooth c')
    (W : (space (𝓞 K) C.dimension).Opens) (hW : IsAffineOpen W)
    (hWV : W ≤ D.V) (hWV' : W ≤ D'.V)
    (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, fibreOpen C σ W))
    (hZD : (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g ≤ D.dom)
    (hZD' : (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g ≤ D'.dom)
    (hc : (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g ≤
      cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c)
    (hc' : (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g ≤
      cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c') :
    lineTransition D.frame D'.frame _ hZD hZD' =
      lineTransition (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c)
        (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c') _ hc hc' := by
  let Z := (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g
  have hZ := (fibreOpen_isAffine C σ W hW).basicOpen g
  have hZW := (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g
  let b₀ := coordinateDifferentialBasis C.toProjectiveFlatRelativeCurve σ hSmooth c Z hZ hc
  let b₁ := coordinateDifferentialBasis C.toProjectiveFlatRelativeCurve σ hSmooth c' Z hZ hc'
  let κ := b₀.repr (b₁ 0) 0
  have hb₀ := coordinateDifferentialBasis_apply C.toProjectiveFlatRelativeCurve σ hSmooth c Z hZ hc
  have hb₁ := coordinateDifferentialBasis_apply C.toProjectiveFlatRelativeCurve σ hSmooth c' Z hZ hc'
  obtain ⟨δ1, hδ1⟩ := exists_isAdjunctionDerivation C σ D.j D.a hW (hWV.trans D.hj)
    (hWV.trans D.ha) g
  obtain ⟨δ2, hδ2⟩ := exists_isAdjunctionDerivation C σ D'.j D'.a hW (hWV'.trans D'.hj)
    (hWV'.trans D'.ha) g
  have e1 := D.u_restrict (hZD.trans D.dom_le) hZW hWV δ1 hδ1
  have e2 := D'.u_restrict (hZD'.trans D'.dom_le) hZW hWV' δ2 hδ2
  have hcmp := isAdjunctionDerivation_compare C σ D.j D'.j D.a D'.a hW (hWV.trans D.hj)
    (hWV'.trans D'.hj) (hWV.trans D.ha) (hWV'.trans D'.ha) g δ1 δ2 hδ1 hδ2
  let χ := ambientToFibre C σ W hZW
    (resO (le_inf (hWV.trans D.ha) (hWV'.trans D'.ha))
      ((coordinatePowerCocycle (𝓞 K) C.dimension (-((C.dimension + 1 : ℕ) : ℤ))).transition D.a D'.a) *
      (atlasEquationMatrix C.regularImmersion D.j D'.j hW (hWV.trans D.hj) (hWV'.trans D'.hj)).det)
  change δ1 = χ • δ2 at hcmp
  have hκ : b₁ 0 = κ • b₀ 0 := by
    simpa only [Fin.sum_univ_one] using (b₀.sum_repr (b₁ 0)).symm
  have hd := congrArg δ2.liftKaehlerDifferential hκ
  rw [hb₀, hb₁, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at hd
  change δ2 (affineSectionRestriction (hc'.trans (cotangentFrameDom_le C.toProjectiveFlatRelativeCurve σ hSmooth c'))
    (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth c').coordinate) =
      κ * δ2 (affineSectionRestriction (hc.trans (cotangentFrameDom_le C.toProjectiveFlatRelativeCurve σ hSmooth c))
        (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth c).coordinate) at hd
  have h1 := e1
  rw [hcmp, Derivation.smul_apply, smul_eq_mul] at h1
  have hcancel : resO hZD (↑D.isUnit_u.unit⁻¹) *
      (χ * δ2 (affineSectionRestriction (hc.trans (cotangentFrameDom_le C.toProjectiveFlatRelativeCurve σ hSmooth c))
        (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth c).coordinate)) = 1 := by
    rw [← h1]
    have huval : resO hZD (↑D.isUnit_u.unit) = resO (hZD.trans D.dom_le) D.u := by
      rw [D.isUnit_u.unit_spec, resO_resO]
    rw [← huval, ← map_mul, Units.inv_mul, map_one]
  have hframe : lineTransition D.frame D'.frame Z hZD hZD' = κ := by
    rw [AdjunctionChart.frame, AdjunctionChart.frame, lineTransition_scaleFrame,
      lineTransition_mono', fibre_omegaAdjFrame_transition C σ D.j D'.j D.a D'.a hW
        (hWV.trans D.hj) (hWV'.trans D'.hj) (hWV.trans D.ha) (hWV'.trans D'.ha) hZW]
    change resO hZD (↑D.isUnit_u.unit⁻¹) * resO hZD' (↑D'.isUnit_u.unit) * χ = _
    rw [D'.isUnit_u.unit_spec, resO_resO, e2, hd]
    calc
      _ = (resO hZD (↑D.isUnit_u.unit⁻¹) *
        (χ * δ2 (affineSectionRestriction (hc.trans (cotangentFrameDom_le C.toProjectiveFlatRelativeCurve σ hSmooth c))
          (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth c).coordinate))) * κ := by ring
      _ = _ := by rw [hcancel, one_mul]
  exact hframe.trans (coordinateDifferentialBasis_transition C.toProjectiveFlatRelativeCurve σ hSmooth c c' Z hZ hc hc')

end ArithCoh.Jorgenson.OmegaAdjKaehler
