import RequestProject.Jorgenson.OmegaAdjKaehler.OriginalIsoNormalization
import RequestProject.Jorgenson.OmegaAdjKaehler.CoordinateFrameTransition
import RequestProject.Jorgenson.OmegaAdjKaehler.PointDerivationCross

/-! The actual global map satisfies the quotient-first Jacobian formula
on original arithmetic ambient lifts, before taking residues or norms. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneDualLine
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance jacobianNormalizationAlgebra (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) :
    Algebra ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W

/-- Exact differential coordinate of an original arithmetic ambient lift.
The derivation hypothesis is the existing local algebraic adjunction
property, not a premise about the final sheaf map or its scalar. -/
theorem originalDifferential_coordinate_mul_u
    {c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
    (D : AdjunctionChart C σ hSmooth c)
    (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) (hW : IsAffineOpen W)
    (hD : W ≤ D.dom) (hc : W ≤ cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c)
    (δ : Derivation ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, W)
      Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, W))
    (hδ : IsAdjunctionDerivation C σ D.j D.a D.hj D.ha
      (hD.trans (D.dom_le.trans ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le D.g))) δ)
    (r : Γ(space (𝓞 K) C.dimension, D.V)) :
    (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).e W hc
      (coordinateDifferentialSectionsEquiv C.toProjectiveFlatRelativeCurve σ W hW
        (KaehlerDifferential.D ℂ _ (ambientToFibre C σ D.V
          (hD.trans (D.dom_le.trans ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le D.g))) r))) *
      resO (hD.trans D.dom_le) D.u =
    ambientToFibre C σ D.V
          (hD.trans (D.dom_le.trans ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le D.g))) (ambientJacobian C D.j D.a D.hj D.ha r) := by
  rw [← coordinateDifferentialBasis_repr C.toProjectiveFlatRelativeCurve σ hSmooth c W hW hc]
  have h := pointDerivation_apply_eq_coordinate
    (coordinateDifferentialBasis C.toProjectiveFlatRelativeCurve σ hSmooth c W hW hc)
    _ (coordinateDifferentialBasis_apply C.toProjectiveFlatRelativeCurve σ hSmooth c W hW hc)
    δ (ambientToFibre C σ D.V
          (hD.trans (D.dom_le.trans ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le D.g))) r)
  have hu := D.u_restrict (hD.trans D.dom_le)
    (hD.trans (D.dom_le.trans ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le D.g)))
    (le_refl D.V) δ hδ
  rw [hδ, ← hu] at h
  exact h.symm

/-- Quotient-first Jacobian normalization of the SAME global e on the
original unnormalized arithmetic frame. The identity is valid before
inverting J, so no residue-isometry or nonzero-J endpoint is assumed. -/
theorem omegaAdjKaehlerIso_jacobian_generator
    {c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
    (D : AdjunctionChart C σ hSmooth c)
    (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) (hW : IsAffineOpen W)
    (hD : W ≤ D.dom) (hc : W ≤ cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c)
    (δ : Derivation ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, W)
      Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, W))
    (hδ : IsAdjunctionDerivation C σ D.j D.a D.hj D.ha
      (hD.trans (D.dom_le.trans ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le D.g))) δ)
    (r : Γ(space (𝓞 K) C.dimension, D.V)) :
    ambientToFibre C σ D.V
      (hD.trans (D.dom_le.trans ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le D.g)))
      (ambientJacobian C D.j D.a D.hj D.ha r) •
      ((omegaAdjKaehlerIso C σ hSmooth).hom.app W
        (((fibreFrame C.toProjectiveFlatRelativeCurve σ (omegaAdjFrame C D.j D.a)).e
          W (hD.trans D.dom_le_omega)).symm 1)) =
    coordinateDifferentialSectionsEquiv C.toProjectiveFlatRelativeCurve σ W hW
      (KaehlerDifferential.D ℂ _ (ambientToFibre C σ D.V
        (hD.trans (D.dom_le.trans ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le D.g))) r)) := by
  apply ((cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).e W hc).injective
  rw [map_smul, smul_eq_mul, omegaAdjKaehlerIso_raw_generator C σ hSmooth D W hD hc]
  rw [← originalDifferential_coordinate_mul_u C σ hSmooth D W hW hD hc δ hδ r]
  have hu : resO (hD.trans D.dom_le) D.u = resO hD (↑D.isUnit_u.unit) := by
    rw [D.isUnit_u.unit_spec, resO_resO]
  rw [mul_assoc, hu, ← map_mul]
  simp only [Units.mul_inv, map_one, mul_one]

end ArithCoh.Jorgenson.OmegaAdjKaehler
