import RequestProject.Jorgenson.OmegaAdjKaehler.ArithmeticOverlapNeighborhood
import RequestProject.Jorgenson.OmegaAdjKaehler.AdjunctionGluingCover
import RequestProject.Jorgenson.OmegaAdjKaehler.AtlasExistence
import RequestProject.RelativeCanonical.LineRepresentation

/-! The actual omegaAdj/Kähler sheaf isomorphism on a smooth complex fibre
of the original arithmetic surface, glued from its original adjunction charts. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneDualLine
namespace ArithCoh.Jorgenson.OmegaAdjKaehler

private theorem chartCocycle_eq_of_transition_eq {X : Scheme} {I : Type}
    {U : I → X.Opens} (g h : ChartCocycle U)
    (he : ∀ i j, g.transition i j = h.transition i j) : g = h := by
  cases g with
  | mk tg ig cg =>
    cases h with
    | mk th ih ch =>
      have ht : tg = th := funext fun i => funext fun j => he i j
      cases ht
      rfl

/-- The ORIGINAL arithmetic adjunction line base changed to C_sigma is
isomorphic to the ACTUAL Kähler sheaf. No isomorphism, nondegeneracy,
covering or matching-transition endpoint is supplied as an input. -/
def omegaAdjKaehlerIso {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve)) :
    complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C) ≅
      (complexFibreMap C.toProjectiveFlatRelativeCurve σ).kaehler := by
  let D := fun c => Classical.choice (nonempty_adjunctionChart C σ hSmooth c)
  let U := fun c => (D c).dom ⊓ cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c
  let A := fun c => (D c).frame.mono (show U c ≤ (D c).dom from inf_le_left)
  let B := fun c => (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).mono
    (show U c ≤ cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c from inf_le_right)
  have hU : (⨆ c, U c) = ⊤ := by
    letI := complexFibreMap_isProper C.toProjectiveFlatRelativeCurve σ
    apply iSup_eq_top_of_algebraPoints (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    intro p
    have he : IsLocalRing.closedPoint ℂ = (default : Spec (CommRingCat.of ℂ)) :=
      Subsingleton.elim _ _
    refine ⟨p, ?_⟩
    rw [he]
    exact ⟨(D p).mem_dom, cotangentFrameDom_mem C.toProjectiveFlatRelativeCurve σ hSmooth p⟩
  have hC : lineFrameCocycle U A = lineFrameCocycle U B := by
    apply chartCocycle_eq_of_transition_eq
    intro c c'
    change lineTransition (A c) (A c') (U c ⊓ U c') inf_le_left inf_le_right =
      lineTransition (B c) (B c') (U c ⊓ U c') inf_le_left inf_le_right
    rw [lineTransition_mono', lineTransition_mono']
    exact normalizedFrame_transition_eq_cotangent_on_open C σ hSmooth (D c) (D c')
      (U c ⊓ U c') (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
      (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  exact (lineFrameIso U A hU).symm ≪≫
    eqToIso (congrArg (fun g => chartModule U g) hC) ≪≫ lineFrameIso U B hU

end ArithCoh.Jorgenson.OmegaAdjKaehler
