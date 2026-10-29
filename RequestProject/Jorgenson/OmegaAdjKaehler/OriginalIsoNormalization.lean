import RequestProject.Jorgenson.OmegaAdjKaehler.OriginalIsoFrameData

/-! Exact scalar of the actual global adjunction isomorphism on the original
arithmetic adjunction frames. This is the normalization input for Deligne's
residue symbol and the shared Faltings residue-pairing comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneDualLine
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
private lemma frame_mono_coordinates {X : Scheme} {F : X.Modules} {U V : X.Opens}
    (A : ModuleTrivialOn F U) (h : V ≤ U) (W : X.Opens) (hW : W ≤ V) (s : Γ(F,W)) :
    (A.mono h).e W hW s = A.e W (hW.trans h) s := rfl

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

/-- The coordinate of the SAME global map in an original unnormalized
adjunction frame is its raw coordinate divided by the actual `δ(φ)` unit. -/
theorem omegaAdjKaehlerIso_raw_coordinates
    {c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
    (D : AdjunctionChart C σ hSmooth c)
    (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens)
    (hD : W ≤ D.dom) (hc : W ≤ cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c)
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C), W)) :
    (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).e W hc
      ((omegaAdjKaehlerIso C σ hSmooth).hom.app W s) =
    resO hD (↑(D.isUnit_u.unit⁻¹)) *
      (fibreFrame C.toProjectiveFlatRelativeCurve σ (omegaAdjFrame C D.j D.a)).e
        W (hD.trans D.dom_le_omega) s := by
  rw [omegaAdjKaehlerIso_chart_coordinates C σ hSmooth D W hD hc]
  unfold AdjunctionChart.frame
  rw [scaleFrame_e, frame_mono_coordinates]

/-- The original frame generator maps to `dφ/δφ`, with no unspecified scalar. -/
theorem omegaAdjKaehlerIso_raw_generator
    {c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
    (D : AdjunctionChart C σ hSmooth c)
    (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens)
    (hD : W ≤ D.dom) (hc : W ≤ cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c) :
    (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).e W hc
      ((omegaAdjKaehlerIso C σ hSmooth).hom.app W
        (((fibreFrame C.toProjectiveFlatRelativeCurve σ (omegaAdjFrame C D.j D.a)).e
          W (hD.trans D.dom_le_omega)).symm 1)) =
    resO hD (↑(D.isUnit_u.unit⁻¹)) := by
  rw [omegaAdjKaehlerIso_raw_coordinates, LinearEquiv.apply_symm_apply, mul_one]

end ArithCoh.Jorgenson.OmegaAdjKaehler
