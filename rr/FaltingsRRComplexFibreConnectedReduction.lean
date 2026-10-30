import RequestProject.Archimedean.ComplexFibreScalarHolomorphicConstants
import RequestProject.Archimedean.ComplexFibreOpenAlgebraicLineCoefficients
import RequestProject.Archimedean.ComplexFibreAlgebraicLineSections
import RequestProject.RelativeCanonical.LocalLineFramesCore
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Analytic half of the connectedness proof for the literal complex fibre.

Regular sections of the pulled-back arithmetic unit line on an algebraic open
`W` are evaluated at genuine complex points through a fixed global frame. The
evaluation is holomorphic on the inverse image of `W` (by the existing analytic
coefficient theorem). If the point space were disconnected, a section regular
off one point of one clopen piece would be locally constant on the other,
compact piece. Two algebraic inputs are isolated as explicit hypotheses of the
reduction theorem: an identity principle (a section whose values vanish near a
point is zero) and the existence of a non-constant section regular off a
single point. No connectedness is assumed. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Topology TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Geom ArithCoh.Projective
open scoped Classical

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance connectedReductionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The pulled-back arithmetic unit line on the complex fibre. -/
abbrev complexUnitLine : (complexFibre C σ).Modules :=
  complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)

/-- The canonical global frame of the pulled-back unit line. -/
def complexUnitLineFrame : ModuleTrivialOn (complexUnitLine C σ) ⊤ :=
  lineCoordinatesOfRestrictionIso
    ((Scheme.Modules.restrictFunctor (⊤ : (complexFibre C σ).Opens).ι).mapIso
        (pullbackUnitIso (complexFibreι C σ)) ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback (⊤ : (complexFibre C σ).Opens).ι).app _ ≪≫
        pullbackUnitIso (⊤ : (complexFibre C σ).Opens).ι)

/-- Pointwise value of a section on an algebraic open, in the global frame;
zero off the open. -/
def complexUnitLineEval (W : (complexFibre C σ).Opens) (s : Γ(complexUnitLine C σ, W))
    (p : ComplexRationalPoint C σ) : ℂ :=
  if h : p.val default ∈ W then
    complexOpenLineSectionAt C σ (complexUnitLineFrame C σ) s p h (Set.mem_univ _)
  else 0

theorem complexUnitLineEval_of_mem (W : (complexFibre C σ).Opens)
    (s : Γ(complexUnitLine C σ, W)) (p : ComplexRationalPoint C σ) (h : p.val default ∈ W) :
    complexUnitLineEval C σ W s p =
      complexOpenLineSectionAt C σ (complexUnitLineFrame C σ) s p h (Set.mem_univ _) := by
  simp only [complexUnitLineEval, dif_pos h]

theorem complexUnitLineEval_sub (W : (complexFibre C σ).Opens)
    (s t : Γ(complexUnitLine C σ, W)) (p : ComplexRationalPoint C σ) :
    complexUnitLineEval C σ W (s - t) p =
      complexUnitLineEval C σ W s p - complexUnitLineEval C σ W t p := by
  by_cases h : p.val default ∈ W
  · simp only [complexUnitLineEval, dif_pos h, complexOpenLineSectionAt,
      AffineSchemePoint.sectionEvaluation, map_sub]
  · simp only [complexUnitLineEval, dif_neg h, sub_zero]

/-- The constant section with value `c` on an algebraic open. -/
def complexUnitLineConst (W : (complexFibre C σ).Opens) (c : ℂ) :
    Γ(complexUnitLine C σ, W) :=
  ((complexUnitLineFrame C σ).e W le_top).symm
    ((affineSectionScalarMap (complexFibreMap C σ) W).hom c)

theorem complexUnitLineEval_const (W : (complexFibre C σ).Opens) (c : ℂ)
    (p : ComplexRationalPoint C σ) (h : p.val default ∈ W) :
    complexUnitLineEval C σ W (complexUnitLineConst C σ W c) p = c := by
  rw [complexUnitLineEval_of_mem C σ W _ p h]
  unfold complexOpenLineSectionAt
  have hres := (complexUnitLineFrame C σ).res W (W ⊓ ⊤) le_top inf_le_left
    (complexUnitLineConst C σ W c)
  have hres' : (complexUnitLineFrame C σ).e (W ⊓ ⊤) inf_le_right
      (resL (complexUnitLine C σ) inf_le_left (complexUnitLineConst C σ W c)) =
      resO inf_le_left ((affineSectionScalarMap (complexFibreMap C σ) W).hom c) := by
    rw [complexUnitLineConst, LinearEquiv.apply_symm_apply] at hres
    exact hres
  rw [hres']
  have hscalar : resO (X := complexFibre C σ) (inf_le_left : W ⊓ ⊤ ≤ W)
      ((affineSectionScalarMap (complexFibreMap C σ) W).hom c) =
      (affineSectionScalarMap (complexFibreMap C σ) (W ⊓ ⊤)).hom c := by
    rw [← affineSectionScalarMap_restrict (complexFibreMap C σ) (inf_le_left : W ⊓ ⊤ ≤ W)]
    rfl
  rw [hscalar]
  exact sectionEvaluation_affineSectionScalarMap _ _ c

section Holomorphic

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

private theorem complexOpenLineSectionAt_congr_point
    {W : (complexFibre C σ).Opens} (s : Γ(complexUnitLine C σ, W))
    {p q : ComplexRationalPoint C σ} (hpq : p = q) (hp : p.val default ∈ W)
    (hp' : p.val default ∈ (⊤ : (complexFibre C σ).Opens))
    (hq : q.val default ∈ W) (hq' : q.val default ∈ (⊤ : (complexFibre C σ).Opens)) :
    complexOpenLineSectionAt C σ (complexUnitLineFrame C σ) s p hp hp' =
      complexOpenLineSectionAt C σ (complexUnitLineFrame C σ) s q hq hq' := by
  subst hpq
  rfl

/-- Algebraic sections are holomorphic on the inverse image of their open. -/
theorem complexUnitLineEval_mdifferentiableAt (W : (complexFibre C σ).Opens)
    (s : Γ(complexUnitLine C σ, W)) (p : ComplexRationalPoint C σ)
    (hp : p.val default ∈ W) :
    letI := complexFibreChartedSpace C σ hSmooth
    MDifferentiableAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ)
      (complexUnitLineEval C σ W s) p := by
  letI := complexFibreChartedSpace C σ hSmooth
  letI := complexFibreComplexManifold C σ hSmooth
  let i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf) :=
    { center := p
      frameOpen := ⊤
      frame := complexUnitLineFrame C σ
      center_mem := Set.mem_univ _ }
  let φ := complexFibreOpenLineFrameChart C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreAlgebraicOpenPreimage C σ W) i
  let c := complexFibreOpenAlgebraicLineCoefficient C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) W s i
  have hpφ : p ∈ φ.source :=
    ⟨⟨complexFibreGlobalChartAt_mem_source C σ hSmooth p, Set.mem_univ _⟩, hp⟩
  have hφ : ∀ q, φ q = complexFibreGlobalChartAt C σ hSmooth p q := fun _ => rfl
  have hc : AnalyticOnNhd ℂ c φ.target :=
    complexFibreOpenAlgebraicLineCoefficient_analyticOnNhd C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) W s i
  have hdiff : DifferentiableAt ℂ c (complexFibreGlobalChartAt C σ hSmooth p p) := by
    rw [← hφ]
    exact (hc (φ p) (φ.map_source hpφ)).differentiableAt
  have hchart : MDifferentiableAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ)
      (complexFibreGlobalChartAt C σ hSmooth p) p :=
    mdifferentiableAt_atlas (I := modelWithCornersSelf ℂ ℂ) (Set.mem_range_self p)
      (complexFibreGlobalChartAt_mem_source C σ hSmooth p)
  have hcomp := hdiff.comp_mdifferentiableAt hchart
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [φ.open_source.mem_nhds hpφ] with q hq
  have hqt : φ q ∈ φ.target := φ.map_source hq
  have hqW : q.val default ∈ W := hq.2
  change complexUnitLineEval C σ W s q = c (φ q)
  rw [complexUnitLineEval_of_mem C σ W s q hqW]
  change _ = complexFibreOpenAlgebraicLineCoefficient C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) W s i (φ q)
  rw [complexFibreOpenAlgebraicLineCoefficient_apply C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) W s i (φ q) hqt]
  exact complexOpenLineSectionAt_congr_point C σ s (φ.left_inv hq).symm _ _ _ _

end Holomorphic

/-- **Analytic reduction.** Connectedness of the complex points follows from an
algebraic identity principle and from the existence, for each point `x`, of a
non-constant regular section on an open containing every other point. -/
theorem complexRationalPoint_preconnected_of_identity_of_pole
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hId : ∀ (W : (complexFibre C σ).Opens) (s : Γ(complexUnitLine C σ, W))
      (v : ComplexRationalPoint C σ), v.val default ∈ W →
      (∀ᶠ q in 𝓝 v, complexUnitLineEval C σ W s q = 0) → s = 0)
    (hPole : ∀ x : ComplexRationalPoint C σ, ∃ W : (complexFibre C σ).Opens,
      (∀ q : ComplexRationalPoint C σ, q ≠ x → q.val default ∈ W) ∧
        ∃ s : Γ(complexUnitLine C σ, W), ∀ c : ℂ, s ≠ complexUnitLineConst C σ W c) :
    PreconnectedSpace (ComplexRationalPoint C σ) := by
  classical
  letI := complexFibreChartedSpace C σ hSmooth
  letI := complexFibreComplexManifold C σ hSmooth
  letI := complexRationalPoint_compactSpace C σ
  rw [preconnectedSpace_iff_clopen]
  intro U hU
  by_contra hne
  push_neg at hne
  obtain ⟨hU0, hU1⟩ := hne
  obtain ⟨x, hx⟩ := hU0
  obtain ⟨v, hv⟩ : ∃ v, v ∉ U := by
    by_contra h
    push_neg at h
    exact hU1 (Set.eq_univ_of_forall h)
  obtain ⟨W, hW, s, hs⟩ := hPole x
  have hVW : ∀ q, q ∉ U → q.val default ∈ W := fun q hq =>
    hW q (fun h => hq (h ▸ hx))
  let G : ComplexRationalPoint C σ → ℂ := fun q =>
    if q ∈ U then 0 else complexUnitLineEval C σ W s q
  have hG : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) G := by
    intro q
    by_cases hq : q ∈ U
    · apply (mdifferentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hU.isOpen.mem_nhds hq] with r hr
      simp only [G, if_pos hr]
    · apply (complexUnitLineEval_mdifferentiableAt C σ hSmooth W s q
        (hVW q hq)).congr_of_eventuallyEq
      filter_upwards [hU.compl.isOpen.mem_nhds hq] with r hr
      simp only [G, if_neg hr]
  have hloc : IsLocallyConstant G := hG.isLocallyConstant
  let c := G v
  have hev : ∀ᶠ q in 𝓝 v, complexUnitLineEval C σ W
      (s - complexUnitLineConst C σ W c) q = 0 := by
    filter_upwards [(hloc.isOpen_fiber c).mem_nhds (show G v = c from rfl),
      hU.compl.isOpen.mem_nhds hv] with q hq hqU
    have hqU' : q ∉ U := hqU
    rw [complexUnitLineEval_sub, complexUnitLineEval_const C σ W c q (hVW q hqU')]
    have : G q = c := hq
    simp only [G, if_neg hqU'] at this
    rw [this, sub_self]
  have h0 := hId W _ v (hVW v hv) hev
  exact hs c (sub_eq_zero.mp h0)

end ArithCoh.Faltings.RiemannRochConstruction
