import FaltingsRRActualGlobalFrameIsoCoordinates

/-! Named views of the ALREADY constructed adjunction isomorphism's frames.
These expose its exact scalar normalization for the shared Deligne/Faltings
residue consumer, without a new isomorphism or gluing construction. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneDualLine
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

def originalIsoAdjunctionChart (c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :
    AdjunctionChart C σ hSmooth c := Classical.choice (nonempty_adjunctionChart C σ hSmooth c)

abbrev originalIsoDom (c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  (originalIsoAdjunctionChart C σ hSmooth c).dom ⊓
    cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c

def originalIsoOmegaFrame (c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :
    ModuleTrivialOn (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C))
      (originalIsoDom C σ hSmooth c) :=
  (originalIsoAdjunctionChart C σ hSmooth c).frame.mono inf_le_left

def originalIsoCotangentFrame (c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :
    ModuleTrivialOn (complexFibreMap C.toProjectiveFlatRelativeCurve σ).kaehler
      (originalIsoDom C σ hSmooth c) :=
  (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).mono inf_le_right

lemma originalIsoDom_cover : (⨆ c, originalIsoDom C σ hSmooth c) = ⊤ := by
  letI := complexFibreMap_isProper C.toProjectiveFlatRelativeCurve σ
  apply iSup_eq_top_of_algebraPoints (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
  intro p
  have he : IsLocalRing.closedPoint ℂ = (default : Spec (CommRingCat.of ℂ)) :=
    Subsingleton.elim _ _
  refine ⟨p,?_⟩
  rw [he]
  exact ⟨(originalIsoAdjunctionChart C σ hSmooth p).mem_dom,
    cotangentFrameDom_mem C.toProjectiveFlatRelativeCurve σ hSmooth p⟩

lemma originalIsoFrameCocycle :
    lineFrameCocycle (originalIsoDom C σ hSmooth) (originalIsoOmegaFrame C σ hSmooth) =
      lineFrameCocycle (originalIsoDom C σ hSmooth) (originalIsoCotangentFrame C σ hSmooth) := by
  have ht :
      (lineFrameCocycle (originalIsoDom C σ hSmooth) (originalIsoOmegaFrame C σ hSmooth)).transition =
      (lineFrameCocycle (originalIsoDom C σ hSmooth) (originalIsoCotangentFrame C σ hSmooth)).transition := by
    funext c c'
    change lineTransition
      ((originalIsoAdjunctionChart C σ hSmooth c).frame.mono inf_le_left)
      ((originalIsoAdjunctionChart C σ hSmooth c').frame.mono inf_le_left) _ inf_le_left inf_le_right =
      lineTransition
        ((cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).mono inf_le_right)
        ((cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c').mono inf_le_right) _ inf_le_left inf_le_right
    rw [lineTransition_mono', lineTransition_mono']
    exact normalizedFrame_transition_eq_cotangent_on_open C σ hSmooth
      (originalIsoAdjunctionChart C σ hSmooth c) (originalIsoAdjunctionChart C σ hSmooth c') _
      (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
      (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  cases hA : lineFrameCocycle (originalIsoDom C σ hSmooth) (originalIsoOmegaFrame C σ hSmooth) with
  | mk ta ia ca =>
    cases hB : lineFrameCocycle (originalIsoDom C σ hSmooth) (originalIsoCotangentFrame C σ hSmooth) with
    | mk tb ib cb =>
      have he : ta = tb := by simpa only [hA, hB] using ht
      cases he
      rfl

lemma omegaAdjKaehlerIso_eq_originalFrames :
    omegaAdjKaehlerIso C σ hSmooth =
      (lineFrameIso (originalIsoDom C σ hSmooth) (originalIsoOmegaFrame C σ hSmooth)
        (originalIsoDom_cover C σ hSmooth)).symm ≪≫
      eqToIso (congrArg (fun g => chartModule (originalIsoDom C σ hSmooth) g)
        (originalIsoFrameCocycle C σ hSmooth)) ≪≫
      lineFrameIso (originalIsoDom C σ hSmooth) (originalIsoCotangentFrame C σ hSmooth)
        (originalIsoDom_cover C σ hSmooth) := by
  rfl

/-- Exact local coordinates of the SAME actual global isomorphism. -/
theorem omegaAdjKaehlerIso_original_coordinates
    (c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)
    (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens)
    (hW : W ≤ originalIsoDom C σ hSmooth c)
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C), W)) :
    (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).e W (hW.trans inf_le_right)
      ((omegaAdjKaehlerIso C σ hSmooth).hom.app W s) =
    (originalIsoAdjunctionChart C σ hSmooth c).frame.e W (hW.trans inf_le_left) s := by
  rw [omegaAdjKaehlerIso_eq_originalFrames]
  exact lineFrameComparison_coordinates (originalIsoDom C σ hSmooth)
    (originalIsoOmegaFrame C σ hSmooth) (originalIsoCotangentFrame C σ hSmooth)
    (originalIsoDom_cover C σ hSmooth) (originalIsoFrameCocycle C σ hSmooth) c W hW s

/-- Exact normalization in ANY original adjunction chart, with the same
actual global map; no choice of its internal covering changes the scalar. -/
theorem omegaAdjKaehlerIso_chart_coordinates
    {c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
    (D : AdjunctionChart C σ hSmooth c)
    (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens)
    (hD : W ≤ D.dom) (hc : W ≤ cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c)
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C), W)) :
    (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).e W hc
      ((omegaAdjKaehlerIso C σ hSmooth).hom.app W s) = D.frame.e W hD s := by
  rw [omegaAdjKaehlerIso_eq_originalFrames]
  refine lineFrameComparison_other_coordinates (originalIsoDom C σ hSmooth)
    (originalIsoOmegaFrame C σ hSmooth) (originalIsoCotangentFrame C σ hSmooth)
    (originalIsoDom_cover C σ hSmooth) (originalIsoFrameCocycle C σ hSmooth)
    (D.frame.mono (show D.dom ⊓ cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c ≤ D.dom from inf_le_left))
    ((cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).mono inf_le_right)
    ?_ W (le_inf hD hc) s
  intro i Z hi hV
  change lineTransition
    ((originalIsoAdjunctionChart C σ hSmooth i).frame.mono inf_le_left)
    (D.frame.mono inf_le_left) Z hi hV =
    lineTransition ((cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth i).mono inf_le_right)
      ((cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).mono inf_le_right) Z hi hV
  rw [lineTransition_mono', lineTransition_mono']
  exact normalizedFrame_transition_eq_cotangent_on_open C σ hSmooth
    (originalIsoAdjunctionChart C σ hSmooth i) D Z
    (hi.trans inf_le_left) (hV.trans inf_le_left) (hi.trans inf_le_right) (hV.trans inf_le_right)

end ArithCoh.Jorgenson.OmegaAdjKaehler
