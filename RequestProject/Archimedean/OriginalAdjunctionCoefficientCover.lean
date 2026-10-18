import RequestProject.Archimedean.PrincipalAdjunctionKappa
import RequestProject.Archimedean.ComplexFibreOriginalPrincipalAdjunctionExistence

/-! A genuine original frame and its center admit a common principal chart on
which the normalized original adjunction has the constructed analytic nonzero
coefficient. All adjunction, quotient-basis, and common-refinement data are
produced here. The all-section law remains the checked
`PrincipalAdjunctionKappa.actualSectionDifferentialEquiv_evaluation`, applied
to these witnesses and the displayed coefficient identity. This is a local
existence statement, not refinement descent. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunctionExistence
open ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement
open ArithCoh.Archimedean.CommonRefinedAdjunctionSections
open ArithCoh.Archimedean.PrincipalAdjunctionKappa

namespace ArithCoh.Archimedean.OriginalAdjunctionCoefficientCover

variable {K : Type} [Field K] [NumberField K]

/-- Every genuine center with an actual original frame admits the constructed
local coefficient, with no supplied quotient basis or adjunction refinement. -/
theorem exists_originalFrameCoefficient
    (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (p : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)
    (V : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens)
    (A : ModuleTrivialOn (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) V)
    (hpV : p.val default ∈ V) :
    ∃ (i : Fin (C.dimension + 1)) (a : chartRing C.toProjectiveFlatRelativeCurve σ i)
      (r : principalRing C σ i a) (k : C.regularImmersion.ι)
      (b : Spec (localizedRing C σ i a r) ⟶ (conormalCover C k).toScheme)
      (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
          (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
        complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C k).ι)
      (q : Module.Basis (Fin 1) (localizedRing C σ i a r)
        (nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r)))
      (t : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth p),
      let W := (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen t
      ∃ (hRange : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
          (principalRestriction C σ i a ≫ localizationMap C σ i a r)).opensRange)
        (hFrame : W ≤ V) (x0 : ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve σ W),
        ComplexFibreAffinePoint.toComplexRationalPoint C.toProjectiveFlatRelativeCurve σ W x0 = p ∧
        let hAffine := (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).isAffineOpen.basicOpen t
        let j := (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le t
        let d := complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth p W j t rfl x0
        ∃ κ : ℂ → ℂ,
          κ = actualFrameCoefficient C σ i a r k b h hSmooth q W hAffine hRange p j t rfl x0 A hFrame ∧
          0 ∈ d.target ∧ AnalyticOnNhd ℂ κ d.target ∧ (∀ z ∈ d.target, κ z ≠ 0) := by
  let x := p.val default
  have hCover : (C.embedding (complexFibreι C.toProjectiveFlatRelativeCurve σ x)) ∈
      ⨆ i, ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i := by
    rw [ArithCoh.Projective.standardOpen_covers]
    trivial
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hCover
  have hx : x ∈ complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i := hxi
  obtain ⟨a, _hxa, r, k, point, b, h, q, _J, hpoint, _hJ⟩ :=
    exists_originalPrincipalAdjunction C σ i hSmooth x hx
  let f := refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r)
  let D := complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p
  have hxU : x ∈ D.affineOpen := by
    change p.val default ∈ D.affineOpen
    have he : D.affineOpen.ι (D.center.val default) = p.val default :=
      congrArg (fun y : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ => y.val default) D.anchor
    exact (congrArg (fun y : complexFibre C.toProjectiveFlatRelativeCurve σ => y ∈ D.affineOpen) he).mp
      (D.center.val default).property
  have hxRange : x ∈ f.opensRange := ⟨point, hpoint⟩
  obtain ⟨t, hxt, htV, htRange⟩ := exists_commonBasicOpen f D.isAffineOpen x hxU hpV hxRange
  let W := (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen t
  have hprange : Set.range p.val ⊆ Set.range W.ι := by
    rintro y ⟨z, rfl⟩
    refine ⟨⟨p.val z, ?_⟩, rfl⟩
    simpa only [Subsingleton.elim z default] using hxt
  let lift := IsOpenImmersion.lift W.ι p.val hprange
  have hfac : lift ≫ W.ι = p.val := IsOpenImmersion.lift_fac W.ι p.val hprange
  let x0 : ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve σ W :=
    ⟨lift, by rw [← Category.assoc, hfac]; exact p.property⟩
  have hx0 : ComplexFibreAffinePoint.toComplexRationalPoint C.toProjectiveFlatRelativeCurve σ W x0 = p :=
    Subtype.ext hfac
  let j := (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le t
  have hmap : AffineSchemePoint.mapOfLE (complexFibreMap C.toProjectiveFlatRelativeCurve σ) j x0 = D.center := by
    apply ComplexFibreAffinePoint.toComplexRationalPoint_injective C.toProjectiveFlatRelativeCurve σ D.affineOpen
    apply Subtype.ext
    change (lift ≫ (complexFibre C.toProjectiveFlatRelativeCurve σ).homOfLE j) ≫ D.affineOpen.ι = _
    rw [Category.assoc, Scheme.homOfLE_ι, hfac]
    exact (congrArg Subtype.val D.anchor).symm
  let d := complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth p W j t rfl x0
  have hsource : x0 ∈ d.source := by
    change x0 ∈ Set.univ ∧ AffineSchemePoint.mapOfLE (complexFibreMap C.toProjectiveFlatRelativeCurve σ) j x0 ∈ D.chart.source
    exact ⟨Set.mem_univ _, hmap.symm ▸ D.mem_source⟩
  have hzero : d x0 = 0 := by
    change D.chart (AffineSchemePoint.mapOfLE (complexFibreMap C.toProjectiveFlatRelativeCurve σ) j x0) = 0
    rw [hmap, D.map_center]
  have htarget : 0 ∈ d.target := hzero ▸ d.map_source hsource
  have H := actualFrameCoefficient_spec C σ i a r k b h hSmooth q W (D.isAffineOpen.basicOpen t)
    htRange p ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le t) t rfl x0 A htV
  rcases H with ⟨hAnalytic, hNonzero, _hSection⟩
  refine ⟨i, a, r, k, b, h, q, t, htRange, htV, x0, hx0,
    actualFrameCoefficient C σ i a r k b h hSmooth q W (D.isAffineOpen.basicOpen t)
      htRange p j t rfl x0 A htV, rfl, htarget, hAnalytic, ?_⟩
  intro z hz
  exact hNonzero z hz

end ArithCoh.Archimedean.OriginalAdjunctionCoefficientCover
