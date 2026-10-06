module

public import RequestProject.Archimedean.ComplexFibreChartedSpace
public import RequestProject.Archimedean.CommonPrincipalChartTransition

/-!
# Analytic full transitions of the fixed global complex-fibre charts

The fixed chosen affine charts are compared by literal restriction to a common
principal open. Their restricted transition has an actual open source contained
in the source of the full global transition, and the two maps agree there.
Every point of the full overlap belongs to such a principal neighborhood.

Consequently the full transition and its inverse are analytic on their genuine
domains. The topology is the existing explicit complex-rational-point topology,
and the only geometric hypothesis is smooth relative dimension one of the
generic-fibre map. No charts are reselected, and no compatibility or manifold
structure is assumed. Separation, countability, compactness, and the construction
of Dolbeault forms and currents are separate obligations.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Topology
open ArithCoh.Curves

namespace ArithCoh.Archimedean

open AffineSchemePoint

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Restriction preserves the literal global complex-rational point. -/
@[simp]
theorem ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE
    {U V : (complexFibre C σ).Opens} (i : V ≤ U)
    (r : ComplexFibreAffinePoint C σ V) :
    ComplexFibreAffinePoint.toComplexRationalPoint C σ U
        (mapOfLE (complexFibreMap C σ) i r) =
      ComplexFibreAffinePoint.toComplexRationalPoint C σ V r := by
  apply Subtype.ext
  exact mapOfLE_comp_ι (complexFibreMap C σ) i r

/-- The fixed global inverse is the literal restricted inverse followed by inclusion,
on the actual restricted target. -/
theorem complexFibreGlobalChartAt_restrictChart_symm
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) {W : (complexFibre C σ).Opens}
    (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (hi : IsOpenEmbedding (mapOfLE (complexFibreMap C σ) i))
    (r : ComplexFibreAffinePoint C σ W) {z : ℂ}
    (hz : z ∈ (restrictChart (complexFibreMap C σ) i hi r
      (complexFibreChosenChart C σ hSmooth p).chart).target) :
    letI := complexRationalPointTopology C σ
    (complexFibreGlobalChartAt C σ hSmooth p).symm z =
      ComplexFibreAffinePoint.toComplexRationalPoint C σ W
        ((restrictChart (complexFibreMap C σ) i hi r
          (complexFibreChosenChart C σ hSmooth p).chart).symm z) := by
  letI := complexRationalPointTopology C σ
  change ComplexFibreAffinePoint.toComplexRationalPoint C σ
      (complexFibreChosenChart C σ hSmooth p).affineOpen
      ((complexFibreChosenChart C σ hSmooth p).chart.symm z) = _
  rw [← mapOfLE_restrictChart_symm (complexFibreMap C σ) i hi r
    (complexFibreChosenChart C σ hSmooth p).chart hz]
  exact ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE C σ i _

/-- An actual common restriction has transition source contained in the full global source. -/
theorem complexFibreGlobalChartAt_restrictTransition_source_subset
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) {W : (complexFibre C σ).Opens}
    (i₀ : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (i₁ : W ≤ (complexFibreChosenChart C σ hSmooth q).affineOpen)
    (hi₀ : IsOpenEmbedding (mapOfLE (complexFibreMap C σ) i₀))
    (hi₁ : IsOpenEmbedding (mapOfLE (complexFibreMap C σ) i₁))
    (r : ComplexFibreAffinePoint C σ W) :
    letI := complexRationalPointTopology C σ
    let d₀ := restrictChart (complexFibreMap C σ) i₀ hi₀ r
      (complexFibreChosenChart C σ hSmooth p).chart
    let d₁ := restrictChart (complexFibreMap C σ) i₁ hi₁ r
      (complexFibreChosenChart C σ hSmooth q).chart
    (d₀.symm.trans d₁).source ⊆
      ((complexFibreGlobalChartAt C σ hSmooth p).symm.trans
        (complexFibreGlobalChartAt C σ hSmooth q)).source := by
  letI := complexRationalPointTopology C σ
  dsimp only
  let d₀ := restrictChart (complexFibreMap C σ) i₀ hi₀ r
    (complexFibreChosenChart C σ hSmooth p).chart
  let d₁ := restrictChart (complexFibreMap C σ) i₁ hi₁ r
    (complexFibreChosenChart C σ hSmooth q).chart
  intro z hz
  change z ∈ d₀.target ∧ d₀.symm z ∈ d₁.source at hz
  change z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target ∧
    (complexFibreGlobalChartAt C σ hSmooth p).symm z ∈
      (complexFibreGlobalChartAt C σ hSmooth q).source
  refine ⟨hz.1.1, ?_⟩
  rw [complexFibreGlobalChartAt_restrictChart_symm C σ hSmooth p i₀ hi₀ r hz.1]
  change ComplexFibreAffinePoint.toComplexRationalPoint C σ W (d₀.symm z) ∈
    ComplexFibreAffinePoint.toComplexRationalPoint C σ
      (complexFibreChosenChart C σ hSmooth q).affineOpen ''
        (complexFibreChosenChart C σ hSmooth q).chart.source
  exact ⟨mapOfLE (complexFibreMap C σ) i₁ (d₀.symm z), hz.2.2,
    ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE C σ i₁ _⟩

/-- The literal restricted transition agrees with the fixed full transition on the
restricted first target, hence in particular on the restricted transition source. -/
theorem complexFibreGlobalChartAt_restrictTransition_eqOn
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) {W : (complexFibre C σ).Opens}
    (i₀ : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (i₁ : W ≤ (complexFibreChosenChart C σ hSmooth q).affineOpen)
    (hi₀ : IsOpenEmbedding (mapOfLE (complexFibreMap C σ) i₀))
    (hi₁ : IsOpenEmbedding (mapOfLE (complexFibreMap C σ) i₁))
    (r : ComplexFibreAffinePoint C σ W) :
    letI := complexRationalPointTopology C σ
    let d₀ := restrictChart (complexFibreMap C σ) i₀ hi₀ r
      (complexFibreChosenChart C σ hSmooth p).chart
    let d₁ := restrictChart (complexFibreMap C σ) i₁ hi₁ r
      (complexFibreChosenChart C σ hSmooth q).chart
    Set.EqOn (d₀.symm.trans d₁)
      ((complexFibreGlobalChartAt C σ hSmooth p).symm.trans
        (complexFibreGlobalChartAt C σ hSmooth q)) d₀.target := by
  letI := complexRationalPointTopology C σ
  dsimp only
  let d₀ := restrictChart (complexFibreMap C σ) i₀ hi₀ r
    (complexFibreChosenChart C σ hSmooth p).chart
  let d₁ := restrictChart (complexFibreMap C σ) i₁ hi₁ r
    (complexFibreChosenChart C σ hSmooth q).chart
  intro z hz
  change d₁ (d₀.symm z) = complexFibreGlobalChartAt C σ hSmooth q
    ((complexFibreGlobalChartAt C σ hSmooth p).symm z)
  rw [complexFibreGlobalChartAt_restrictChart_symm C σ hSmooth p i₀ hi₀ r hz]
  rw [← ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE C σ i₁ (d₀.symm z)]
  rw [complexFibreGlobalChartAt_apply]
  rfl

/-- Every point of the full fixed transition has a literal common-principal transition
neighborhood. Its source is genuinely open, lies in the full source, and carries the same map.
Both analytic directions are derived from the retained regular coordinates and evaluations. -/
theorem complexFibreGlobalChartAt_transition_exists_commonPrincipal
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let D₀ := complexFibreChosenChart C σ hSmooth p
    let D₁ := complexFibreChosenChart C σ hSmooth q
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    z ∈ T.source →
    ∃ (W : (complexFibre C σ).Opens) (i₀ : W ≤ D₀.affineOpen) (i₁ : W ≤ D₁.affineOpen)
      (a : Γ(complexFibre C σ, D₀.affineOpen))
      (b : Γ(complexFibre C σ, D₁.affineOpen))
      (hW₀ : W = (complexFibre C σ).basicOpen a)
      (hW₁ : W = (complexFibre C σ).basicOpen b)
      (r : ComplexFibreAffinePoint C σ W),
      let hi₀ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
        D₀.isAffineOpen a i₀ hW₀
      let hi₁ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
        D₁.isAffineOpen b i₁ hW₁
      let d₀ := restrictChart (complexFibreMap C σ) i₀ hi₀ r D₀.chart
      let d₁ := restrictChart (complexFibreMap C σ) i₁ hi₁ r D₁.chart
      let G := d₀.symm.trans d₁
      d₀ r = z ∧ r ∈ d₀.source ∧ r ∈ d₁.source ∧
      z ∈ G.source ∧ IsOpen G.source ∧ G.source ⊆ T.source ∧
      Set.EqOn G T G.source ∧ AnalyticOnNhd ℂ G G.source ∧
      AnalyticOnNhd ℂ G.symm G.target := by
  letI := complexRationalPointTopology C σ
  dsimp only
  let D₀ := complexFibreChosenChart C σ hSmooth p
  let D₁ := complexFibreChosenChart C σ hSmooth q
  let φ₀ := complexFibreGlobalChartAt C σ hSmooth p
  let φ₁ := complexFibreGlobalChartAt C σ hSmooth q
  let T := φ₀.symm.trans φ₁
  intro hz
  change z ∈ φ₀.target ∧ φ₀.symm z ∈ φ₁.source at hz
  have hz₀ : z ∈ D₀.chart.target := hz.1
  let p₀ := D₀.chart.symm z
  have hp₀ : p₀ ∈ D₀.chart.source := D₀.chart.map_target hz₀
  have hsource : φ₀.symm z ∈
      ComplexFibreAffinePoint.toComplexRationalPoint C σ D₁.affineOpen ''
        D₁.chart.source := hz.2
  obtain ⟨p₁, hp₁, hpoint⟩ := hsource
  have hp : p₀.1 ≫ D₀.affineOpen.ι = p₁.1 ≫ D₁.affineOpen.ι :=
    congrArg Subtype.val hpoint.symm
  obtain ⟨W, i₀, i₁, a, b, hW₀, hW₁, r, hr₀, hr₁, hlocal⟩ :=
    exists_commonPrincipal_chartTransition (complexFibreMap C σ)
      D₀.isAffineOpen D₁.isAffineOpen D₀.chart D₁.chart D₀.coordinate D₁.coordinate
      (sectionEvaluation (complexFibreMap C σ) D₀.center D₀.coordinate)
      (sectionEvaluation (complexFibreMap C σ) D₁.center D₁.coordinate)
      D₀.regularCoordinate D₁.regularCoordinate
      D₀.analytic_inverse_evaluation D₁.analytic_inverse_evaluation
      p₀ p₁ hp hp₀ hp₁
  let hi₀ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
    D₀.isAffineOpen a i₀ hW₀
  let hi₁ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
    D₁.isAffineOpen b i₁ hW₁
  let d₀ := restrictChart (complexFibreMap C σ) i₀ hi₀ r D₀.chart
  let d₁ := restrictChart (complexFibreMap C σ) i₁ hi₁ r D₁.chart
  let G := d₀.symm.trans d₁
  change r ∈ d₀.source ∧ r ∈ d₁.source ∧ d₀ r ∈ G.source ∧
    G (d₀ r) = d₁ r ∧ AnalyticOnNhd ℂ G G.source ∧
    AnalyticOnNhd ℂ G.symm G.target at hlocal
  obtain ⟨hs₀, hs₁, hzr, htr, hAn, hAnInv⟩ := hlocal
  have hanchor : d₀ r = z := by
    change D₀.chart (mapOfLE (complexFibreMap C σ) i₀ r) = z
    rw [hr₀]
    exact D₀.chart.right_inv hz₀
  refine ⟨W, i₀, i₁, a, b, hW₀, hW₁, r, hanchor, hs₀, hs₁,
    ?_, G.open_source, ?_, ?_, hAn, hAnInv⟩
  · simpa only [hanchor] using hzr
  · exact complexFibreGlobalChartAt_restrictTransition_source_subset C σ hSmooth p q
      i₀ i₁ hi₀ hi₁ r
  · intro w hw
    exact complexFibreGlobalChartAt_restrictTransition_eqOn C σ hSmooth p q
      i₀ i₁ hi₀ hi₁ r hw.1

/-- The full transition of the fixed global charts is analytic on its entire actual source. -/
theorem complexFibreGlobalChartAt_transition_analyticOnNhd
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    AnalyticOnNhd ℂ
      ((complexFibreGlobalChartAt C σ hSmooth p).symm.trans
        (complexFibreGlobalChartAt C σ hSmooth q))
      ((complexFibreGlobalChartAt C σ hSmooth p).symm.trans
        (complexFibreGlobalChartAt C σ hSmooth q)).source := by
  letI := complexRationalPointTopology C σ
  intro z hz
  obtain ⟨W, i₀, i₁, a, b, hW₀, hW₁, r, hlocal⟩ :=
    complexFibreGlobalChartAt_transition_exists_commonPrincipal C σ hSmooth p q z hz
  obtain ⟨hanchor, hs₀, hs₁, hzG, hopen, hsub, heq, hAn, hAnInv⟩ := hlocal
  exact (AnalyticOnNhd.congr hopen hAn heq) z hzG

/-- The inverse of the same full transition is analytic on its actual target. -/
theorem complexFibreGlobalChartAt_transition_symm_analyticOnNhd
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    AnalyticOnNhd ℂ
      ((complexFibreGlobalChartAt C σ hSmooth p).symm.trans
        (complexFibreGlobalChartAt C σ hSmooth q)).symm
      ((complexFibreGlobalChartAt C σ hSmooth p).symm.trans
        (complexFibreGlobalChartAt C σ hSmooth q)).target := by
  letI := complexRationalPointTopology C σ
  exact complexFibreGlobalChartAt_transition_analyticOnNhd C σ hSmooth q p

/-- Both analytic directions of every fixed full chart transition, with no compatibility input. -/
theorem complexFibreGlobalChartAt_transition_analyticOnNhd_both
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    AnalyticOnNhd ℂ T T.source ∧ AnalyticOnNhd ℂ T.symm T.target := by
  letI := complexRationalPointTopology C σ
  exact ⟨complexFibreGlobalChartAt_transition_analyticOnNhd C σ hSmooth p q,
    complexFibreGlobalChartAt_transition_symm_analyticOnNhd C σ hSmooth p q⟩

end ArithCoh.Archimedean
