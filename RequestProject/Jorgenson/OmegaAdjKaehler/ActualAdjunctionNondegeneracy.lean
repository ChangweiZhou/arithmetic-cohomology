import RequestProject.Jorgenson.OmegaAdjKaehler.ActualJacobianMinor
import RequestProject.Jorgenson.OmegaAdjKaehler.AmbientPointEvaluation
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
local instance nondegenerateComplexAlgebra : Algebra ℂ (PrincipalSectionRing C σ V g) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g)
/-- Actual adjunction derivation is nonzero on the genuine smooth
coordinate at the point. All Jacobian nondegeneracy is derived. -/
theorem actual_adjunction_coordinate_ne_zero
    (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1))
    (hj : V ≤ C.regularImmersion.U j) (ha : V ≤ standardOpen (𝓞 K) C.dimension a)
    (b₁ : Module.Basis (Fin 1) (PrincipalSectionRing C σ V g)
      (KaehlerDifferential ℂ (PrincipalSectionRing C σ V g)))
    (φ : PrincipalSectionRing C σ V g) (hb₁ : b₁ 0 = KaehlerDifferential.D ℂ _ φ)
    (δ : Derivation ℂ (PrincipalSectionRing C σ V g) (PrincipalSectionRing C σ V g))
    (hδ : IsAdjunctionDerivation C σ j a hj ha
      ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) δ) :
    pointSectionAlgHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      _ ((fibreOpen_isAffine C σ V hV).basicOpen g) q (δ φ) ≠ 0 := by
  letI := pointSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    _ ((fibreOpen_isAffine C σ V hV).basicOpen g) q
  haveI := pointSectionAlgebra_scalarTower (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    _ ((fibreOpen_isAffine C σ V hV).basicOpen g) q
  let d := (Algebra.linearMap (PrincipalSectionRing C σ V g) ℂ).compDer δ
  intro hz
  have hdφ : d φ = 0 := hz
  have hd : d = 0 := (derivation_eq_zero_iff_coordinate b₁ φ hb₁ d).2 hdφ
  obtain ⟨i, hi⟩ := exists_actual_jacobian_minor_ne_zero C σ V hV g q j a hj ha b₁ φ hb₁
  apply hi
  rw [ambientPointEvaluation_apply C σ V hV g q, ← hδ]
  change d (ambientToFibre C σ V
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g)
    (resO ha (coordinateSection (𝓞 K) C.dimension a (a.succAbove i)))) = 0
  rw [hd]
  rfl

end ArithCoh.Jorgenson.OmegaAdjKaehler
