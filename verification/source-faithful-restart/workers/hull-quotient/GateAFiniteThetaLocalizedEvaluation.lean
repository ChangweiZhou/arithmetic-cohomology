import GateAFiniteThetaActualPowerFractions

/-! SOURCE ONLY. Actual scalar evaluation of the constructed affine fraction
map; this is the required arbitrary-coordinate compatibility for its field
injection proof. No model/tempered-fibre association is inferred. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaLocalizedEvaluation
open TateCurvesTheta GateAFiniteThetaCoordinateEvaluation
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

def pointEvaluation (C : TateParameter K) (h12 : (12 : K) ≠ 0) (u : OffOrbit C) :
    WeierstrassCurve.Affine.CoordinateRing (Curve C) →ₐ[K] K :=
  (Pi.evalAlgHom K (fun _ : OffOrbit C => K) u).comp (evaluationAlg C h12)

def localizedEvaluation (C : TateParameter K) (h12 : (12 : K) ≠ 0)
    (D : WeierstrassCurve.Affine.CoordinateRing (Curve C))
    (u : OffOrbit C) (hD : evaluationAlg C h12 D u ≠ 0) : Localization.Away D →ₐ[K] K :=
  IsLocalization.Away.liftAlgHom D
    (f := pointEvaluation C h12 u) (isUnit_iff_ne_zero.mpr hD)

lemma localizedEvaluation_base (C : TateParameter K) (h12 : (12 : K) ≠ 0)
    (D : WeierstrassCurve.Affine.CoordinateRing (Curve C))
    (u : OffOrbit C) (hD : evaluationAlg C h12 D u ≠ 0)
    (a : WeierstrassCurve.Affine.CoordinateRing (Curve C)) :
    localizedEvaluation C h12 D u hD (algebraMap _ (Localization.Away D) a) =
      evaluationAlg C h12 a u := by
  change IsLocalization.Away.lift D (isUnit_iff_ne_zero.mpr hD)
    (algebraMap _ (Localization.Away D) a) = _
  rw [IsLocalization.Away.lift_eq]
  rfl

lemma localizedEvaluation_invSelf (C : TateParameter K) (h12 : (12 : K) ≠ 0)
    (D : WeierstrassCurve.Affine.CoordinateRing (Curve C))
    (u : OffOrbit C) (hD : evaluationAlg C h12 D u ≠ 0) :
    localizedEvaluation C h12 D u hD (IsLocalization.Away.invSelf D) =
      (evaluationAlg C h12 D u)⁻¹ := by
  have h := congrArg (localizedEvaluation C h12 D u hD)
    (IsLocalization.Away.mul_invSelf D (S := Localization.Away D))
  rw [map_mul,map_one,localizedEvaluation_base] at h
  apply mul_left_cancel₀ hD
  rw [h,mul_inv_cancel₀ hD]

/-- Evaluating the ACTUAL constructed fraction map agrees on every target
coordinate, not only X/Y. Generator compatibility is derived explicitly. -/
theorem localizedEvaluation_fractionMap (T C : TateParameter K) (h12 : (12 : K) ≠ 0)
    (A B D : WeierstrassCurve.Affine.CoordinateRing (Curve C))
    (hrel : GateAKernels.TateFraction.clearedRel T.tateCurve A B D = 0) (hD : D ≠ 0)
    (u : OffOrbit C) (huD : evaluationAlg C h12 D u ≠ 0) (v : OffOrbit T)
    (hA : evaluationAlg C h12 A u = T.X v.1 * evaluationAlg C h12 D u)
    (hB : evaluationAlg C h12 B u = T.Y v.1 * evaluationAlg C h12 D u^2) :
    (localizedEvaluation C h12 D u huD).comp
      (GateAKernels.TateFraction.fractionMap T.tateCurve C.tateCurve A B D hrel hD) =
      pointEvaluation T h12 v := by
  apply GateAKernels.TateFraction.algHom_ext T.tateCurve
  · rw [AlgHom.comp_apply,GateAKernels.TateFraction.fractionMap_xGen]
    simp only [GateAKernels.TateFraction.xFrac,map_mul,localizedEvaluation_base,
      localizedEvaluation_invSelf]
    rw [hA]
    have hx : pointEvaluation T h12 v (GateAKernels.TateFraction.xGen T.tateCurve) = T.X v.1 := by
      change AdjoinRoot.evalEval (T.tatePoint_mem' h12 v.2)
        (AdjoinRoot.of _ (Polynomial.X : Polynomial K)) = _
      change AdjoinRoot.evalEval (T.tatePoint_mem' h12 v.2)
        (AdjoinRoot.mk _ (Polynomial.C (Polynomial.X : Polynomial K))) = _
      rw [AdjoinRoot.evalEval_mk]
      simp [Polynomial.evalEval]
    rw [hx]
    field_simp [huD]
  · rw [AlgHom.comp_apply,GateAKernels.TateFraction.fractionMap_yGen]
    simp only [GateAKernels.TateFraction.yFrac,map_mul,map_pow,localizedEvaluation_base,
      localizedEvaluation_invSelf]
    rw [hB]
    have hy : pointEvaluation T h12 v (GateAKernels.TateFraction.yGen T.tateCurve) = T.Y v.1 := by
      change AdjoinRoot.evalEval (T.tatePoint_mem' h12 v.2) (AdjoinRoot.root _) = _
      change AdjoinRoot.evalEval (T.tatePoint_mem' h12 v.2)
        (AdjoinRoot.mk _ (Polynomial.X : Polynomial (Polynomial K))) = _
      rw [AdjoinRoot.evalEval_mk]
      simp [Polynomial.evalEval]
    rw [hy]
    field_simp [huD]

end Iut.SourceFaithful.GateAFiniteThetaLocalizedEvaluation
#print axioms Iut.SourceFaithful.GateAFiniteThetaLocalizedEvaluation.localizedEvaluation_fractionMap
