import RequestProject.Archimedean.ComplexFibreOriginalPrincipalAdjunctionExistence
import RequestProject.Archimedean.CommonAdjunctionAnalyticRefinement
import RequestProject.Archimedean.ComplexFibreCartierGreenWeight

/-!
SOURCE ONLY / UNCOMPILED. The original Green germ and normalized adjunction
share a SMALLER principal affine neighborhood. The existence proof is the
unchanged geometric prefix of OriginalAdjunctionCoefficientCover's
exists_originalFrameCoefficient, with its unused frame/coefficient receiver
removed. The norm coefficient readback uses the original inclusion of points
and structure-sheaf restriction. No new adjunction or Green metric is made.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunctionExistence
open ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement
open scoped Topology
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]

/-- Apply the existing actual adjunction cover to a point of the frozen
Green open V, then take a principal open of the SAME canonical analytic chart
inside V and that adjunction chart. V itself need not fit any adjunction chart. -/
theorem actualRRGreenGerm_originalAdjunctionRefinement
    (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (p : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)
    (V : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens)
    (hpV : p.val default ∈ V) :
    ∃ (i : Fin (C.dimension + 1)) (a : chartRing C.toProjectiveFlatRelativeCurve σ i)
      (r : principalRing C σ i a) (k : C.regularImmersion.ι)
      (b : Spec (localizedRing C σ i a r) ⟶ (conormalCover C k).toScheme)
      (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
          (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
        complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C k).ι)
      (q : Module.Basis (Fin 1) (localizedRing C σ i a r)
        (nestedKaehlerModule C σ i (principalRestriction C σ i a)
          (localizationMap C σ i a r)))
      (t : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth p),
      let W := (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen t
      ∃ (hRange : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
          (principalRestriction C σ i a ≫ localizationMap C σ i a r)).opensRange)
        (hV : W ≤ V) (x0 : ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve σ W),
        ComplexFibreAffinePoint.toComplexRationalPoint C.toProjectiveFlatRelativeCurve σ W x0 = p ∧
        0 ∈ (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth p W
          ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le t) t rfl x0).target ∧
        Set.range p.val ⊆ (W : Set (complexFibre C.toProjectiveFlatRelativeCurve σ)) := by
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
  refine ⟨i,a,r,k,b,h,q,t,htRange,htV,x0,hx0,htarget,?_⟩
  rintro y ⟨z,rfl⟩
  simpa only [Subsingleton.elim z default] using hxt

section CoefficientRestriction
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (p : ComplexRationalPoint C σ)
  (U W : (complexFibre C σ).Opens)
  (iU : U ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (iW : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (aU aW : ComplexFibreChartSectionRing C σ hSmooth p)
  (hU : U = (complexFibre C σ).basicOpen aU)
  (hW : W = (complexFibre C σ).basicOpen aW)
  (rU : ComplexFibreAffinePoint C σ U) (rW : ComplexFibreAffinePoint C σ W)
  (hWU : W ≤ U)
local notation "ψU" => complexFibrePrincipalChart C σ hSmooth p U iU aU hU rU
local notation "ψW" => complexFibrePrincipalChart C σ hSmooth p W iW aW hW rW
variable
  (hzeroU : (0 : ℂ) ∈ (complexFibrePrincipalChart C σ hSmooth p U iU aU hU rU).target)
  (hzeroW : (0 : ℂ) ∈ (complexFibrePrincipalChart C σ hSmooth p W iW aW hW rW).target)
attribute [local instance] ArithCoh.Archimedean.principalKaehlerSectionAlgebra
include hzeroU hzeroW

/-- Both principal inverses include into the SAME original Green-chart
inverse. The actual section restriction therefore has the same analytic germ. -/
theorem actualRRGreenEquation_restriction_eventuallyEq
    (s : ComplexFibreOpenSectionRing C σ U) :
    (fun z => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W iW aW hW rW z
      ((complexFibre C σ).presheaf.map (homOfLE hWU).op s)) =ᶠ[𝓝 (0 : ℂ)]
    (fun z => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p U iU aU hU rU z s) := by
  refine Filter.eventually_of_mem (Filter.inter_mem ((ψU).open_target.mem_nhds hzeroU)
    ((ψW).open_target.mem_nhds hzeroW)) ?_
  rintro z ⟨hzU, hzW⟩
  beta_reduce
  have hpoint : AffineSchemePoint.mapOfLE (complexFibreMap C σ) hWU ((ψW).symm z) =
      (ψU).symm z := by
    apply ComplexFibreAffinePoint.toComplexRationalPoint_injective C σ U
    rw [complexFibreAffinePoint_toGlobal_mapOfLE,
      complexFibrePrincipalChart_symm_toGlobal_eq_green C σ hSmooth p W iW aW hW rW z hzW,
      complexFibrePrincipalChart_symm_toGlobal_eq_green C σ hSmooth p U iU aU hU rU z hzU]
  rw [complexFibrePrincipalChartEvaluationAlgHom_apply,
    complexFibrePrincipalChartEvaluationAlgHom_apply]
  change AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) ((ψW).symm z)
    (affineSectionRestriction hWU s) = _
  rw [← AffineSchemePoint.sectionEvaluation_mapOfLE, hpoint]

/-- In particular the first jet of tG is unchanged, not multiplied by an
unrecorded coordinate-transition scalar: both charts use the same canonical z. -/
theorem actualRRGreenEquation_restriction_deriv
    (s : ComplexFibreOpenSectionRing C σ U) :
    deriv (fun z => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W iW aW hW rW z
      ((complexFibre C σ).presheaf.map (homOfLE hWU).op s)) 0 =
    deriv (fun z => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p U iU aU hU rU z s) 0 :=
  (actualRRGreenEquation_restriction_eventuallyEq C σ hSmooth p U W iU iW aU aW
    hU hW rU rW hWU hzeroU hzeroW s).deriv_eq

/-- The ORIGINAL regularized Green coefficient at the pole is unchanged by
this actual common affine restriction. This is the precise coefficient needed
by the canonical metric's dfG calculation. -/
theorem actualRRGreenCoefficient_restrict
    (s : ComplexFibreOpenSectionRing C σ U) :
    complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected p W iW aW hW rW
      ((complexFibre C σ).presheaf.map (homOfLE hWU).op s) 0 =
    complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected p U iU aU hU rU s 0 := by
  have hUcoef := complexFibreCartierGreenNormCoefficient_pole
    C σ hSmooth P A hConnected p U iU aU hU rU s
  have hWcoef := complexFibreCartierGreenNormCoefficient_pole
    C σ hSmooth P A hConnected p W iW aW hW rW
    ((complexFibre C σ).presheaf.map (homOfLE hWU).op s)
  rw [complexFibreCartierGreen_chartPole_eq_zero] at hUcoef hWcoef
  rw [hUcoef,hWcoef,
    actualRRGreenEquation_restriction_deriv C σ hSmooth p U W iU iW aU aW
      hU hW rU rW hWU hzeroU hzeroW s]
end CoefficientRestriction
end ArithCoh.Faltings.RiemannRochConstruction
