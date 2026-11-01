import RequestProject.Jorgenson.OmegaAdjKaehler.AlgebraicFrameTransition

/-! Genuine common arithmetic-affine neighborhoods of every scheme point,
used to extend the checked principal-open transition identity. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneDualLine
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance arithmeticOverlapClosed : IsClosedImmersion C.embedding := C.closed

structure ArithmeticOverlapNeighborhood
    {c c' : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
    (D : AdjunctionChart C σ hSmooth c) (D' : AdjunctionChart C σ hSmooth c')
    (Z : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) (x : Z) where
  W : (space (𝓞 K) C.dimension).Opens
  hW : IsAffineOpen W
  hWV : W ≤ D.V
  hWV' : W ≤ D'.V
  g : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, fibreOpen C σ W)
  le : (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g ≤ Z
  mem : x.val ∈ (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g

theorem nonempty_arithmeticOverlapNeighborhood
    {c c' : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
    (D : AdjunctionChart C σ hSmooth c) (D' : AdjunctionChart C σ hSmooth c')
    (Z : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens)
    (hZD : Z ≤ D.dom) (hZD' : Z ≤ D'.dom) (x : Z) :
    Nonempty (ArithmeticOverlapNeighborhood C σ hSmooth D D' Z x) := by
  have hxV : C.embedding ((complexFibreι C.toProjectiveFlatRelativeCurve σ) x.val) ∈ D.V :=
    (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le D.g (D.dom_le (hZD x.property))
  have hxV' : C.embedding ((complexFibreι C.toProjectiveFlatRelativeCurve σ) x.val) ∈ D'.V :=
    (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le D'.g (D'.dom_le (hZD' x.property))
  obtain ⟨f, hf, hxf⟩ := D.hV.exists_basicOpen_le
    ⟨_, (show _ ∈ D.V ⊓ D'.V from ⟨hxV, hxV'⟩)⟩ hxV
  have hW := D.hV.basicOpen f
  have hWV := hf.trans inf_le_left
  have hWV' := hf.trans inf_le_right
  have hxW : x.val ∈ fibreOpen C σ ((space (𝓞 K) C.dimension).basicOpen f) := hxf
  obtain ⟨g, hg, hxg⟩ := (fibreOpen_isAffine C σ _ hW).exists_basicOpen_le x hxW
  exact ⟨⟨_, hW, hWV, hWV', g, hg, hxg⟩⟩

/-- On every scheme-open overlap, original normalized adjunction frames and
actual cotangent frames have equal algebraic transitions. -/
theorem normalizedFrame_transition_eq_cotangent_on_open
    {c c' : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
    (D : AdjunctionChart C σ hSmooth c) (D' : AdjunctionChart C σ hSmooth c')
    (Z : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens)
    (hZD : Z ≤ D.dom) (hZD' : Z ≤ D'.dom)
    (hc : Z ≤ cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c)
    (hc' : Z ≤ cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c') :
    lineTransition D.frame D'.frame Z hZD hZD' =
      lineTransition (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c)
        (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c') Z hc hc' := by
  classical
  let N := fun x : Z => Classical.choice
    (nonempty_arithmeticOverlapNeighborhood C σ hSmooth D D' Z hZD hZD' x)
  let U := fun x : Z => (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen (N x).g
  have hU : Z ≤ ⨆ x : Z, U x := by
    intro x hx
    exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, (N ⟨x, hx⟩).mem⟩
  refine TopCat.Sheaf.eq_of_locally_eq'
    (complexFibre C.toProjectiveFlatRelativeCurve σ).sheaf U Z
    (fun x => homOfLE (N x).le) hU _ _ (fun x => ?_)
  change resO (N x).le _ = resO (N x).le _
  rw [lineTransition_res, lineTransition_res]
  exact normalizedFrame_transition_eq_cotangent C σ hSmooth D D' (N x).W (N x).hW
    (N x).hWV (N x).hWV' (N x).g ((N x).le.trans hZD) ((N x).le.trans hZD')
    ((N x).le.trans hc) ((N x).le.trans hc')

end ArithCoh.Jorgenson.OmegaAdjKaehler
