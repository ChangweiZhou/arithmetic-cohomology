module

public import RequestProject.Archimedean.ComplexFibrePointLineTransitions

/-!
# Genuine frame coefficients on complete global chart overlaps

The coefficient is the actual algebraic frame transition evaluated at the
inverse image of a coordinate. Its domain is the literal source of the
transition between the two frame-subordinate charts; it is zero elsewhere.
The coordinate convention is `i-coordinate = g_ij * j-coordinate`.

Nonvanishing, inverse, and cocycle identities are proved from actual section
evaluation. Local agreement with the existing common-principal coefficient
then proves holomorphicity on the complete overlap.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Topology
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

open AffineSchemePoint

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

/-- Actual evaluated frame coefficient, explicitly zero outside the genuine overlap. -/
def complexFibreLineFrameCoefficient (i j : ComplexFibreLineFrameChartIndex C σ L) :
    ℂ → ℂ := by
  classical
  letI := complexRationalPointTopology C σ
  let φi := complexFibreLineFrameChart C σ hSmooth L i
  let φj := complexFibreLineFrameChart C σ hSmooth L j
  exact fun z => if hz : z ∈ (φi.symm.trans φj).source then
    complexLineTransitionAt C σ i.frame j.frame (φi.symm z) hz.1.2 hz.2.2 else 0

/-- On its actual domain the coefficient is exactly the evaluated sheaf transition. -/
theorem complexFibreLineFrameCoefficient_eq_at
    (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let φi := complexFibreLineFrameChart C σ hSmooth L i
    let φj := complexFibreLineFrameChart C σ hSmooth L j
    ∀ hz : z ∈ (φi.symm.trans φj).source,
      complexFibreLineFrameCoefficient C σ hSmooth L i j z =
        complexLineTransitionAt C σ i.frame j.frame (φi.symm z) hz.1.2 hz.2.2 := by
  letI := complexRationalPointTopology C σ
  dsimp only
  intro hz
  simp only [complexFibreLineFrameCoefficient, dif_pos hz]

/-- The extension off the overlap is literally zero. -/
theorem complexFibreLineFrameCoefficient_eq_zero_off_overlap
    (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    z ∉ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source →
      complexFibreLineFrameCoefficient C σ hSmooth L i j z = 0 := by
  letI := complexRationalPointTopology C σ
  intro hz
  simp only [complexFibreLineFrameCoefficient, dif_neg hz]

/-- Nonvanishing holds on the full actual overlap. -/
theorem complexFibreLineFrameCoefficient_ne_zero
    (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source →
      complexFibreLineFrameCoefficient C σ hSmooth L i j z ≠ 0 := by
  letI := complexRationalPointTopology C σ
  intro hz
  rw [complexFibreLineFrameCoefficient_eq_at C σ hSmooth L i j z hz]
  exact complexLineTransitionAt_ne_zero C σ i.frame j.frame _ _ _

/-- At a point in both chart sources the coefficient evaluates that very point. -/
theorem complexFibreLineFrameCoefficient_apply
    (i j : ComplexFibreLineFrameChartIndex C σ L) (p : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    let φi := complexFibreLineFrameChart C σ hSmooth L i
    let φj := complexFibreLineFrameChart C σ hSmooth L j
    ∀ (hi : p ∈ φi.source) (hj : p ∈ φj.source),
      complexFibreLineFrameCoefficient C σ hSmooth L i j (φi p) =
        complexLineTransitionAt C σ i.frame j.frame p hi.2 hj.2 := by
  letI := complexRationalPointTopology C σ
  dsimp only
  let φi := complexFibreLineFrameChart C σ hSmooth L i
  let φj := complexFibreLineFrameChart C σ hSmooth L j
  intro hi hj
  have hz : φi p ∈ (φi.symm.trans φj).source := by
    change φi p ∈ φi.target ∧ φi.symm (φi p) ∈ φj.source
    refine ⟨φi.map_source hi, ?_⟩
    simpa only [φi.left_inv hi] using hj
  rw [complexFibreLineFrameCoefficient_eq_at C σ hSmooth L i j (φi p) hz]
  change complexLineTransitionAt C σ i.frame j.frame (φi.symm (φi p)) _ _ = _
  simp only [φi.left_inv hi]

/-- A frame chart's self-coefficient is one on its entire genuine target. -/
theorem complexFibreLineFrameCoefficient_self
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target →
      complexFibreLineFrameCoefficient C σ hSmooth L i i z = 1 := by
  letI := complexRationalPointTopology C σ
  let φi := complexFibreLineFrameChart C σ hSmooth L i
  intro hz
  rw [complexFibreLineFrameCoefficient_eq_at C σ hSmooth L i i z
    ⟨hz, φi.map_target hz⟩]
  exact complexLineTransitionAt_self C σ i.frame _ _

/-- Opposite coefficients multiply to one after the literal chart transition. -/
theorem complexFibreLineFrameCoefficient_mul_reverse_transport
    (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let T := (complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)
    z ∈ T.source →
      complexFibreLineFrameCoefficient C σ hSmooth L i j z *
        complexFibreLineFrameCoefficient C σ hSmooth L j i (T z) = 1 := by
  letI := complexRationalPointTopology C σ
  dsimp only
  let φi := complexFibreLineFrameChart C σ hSmooth L i
  let φj := complexFibreLineFrameChart C σ hSmooth L j
  intro hz
  have hi := φi.map_target hz.1
  have hj := hz.2
  have h := complexFibreLineFrameCoefficient_apply C σ hSmooth L i j (φi.symm z) hi hj
  rw [φi.right_inv hz.1] at h
  change complexFibreLineFrameCoefficient C σ hSmooth L i j z *
    complexFibreLineFrameCoefficient C σ hSmooth L j i (φj (φi.symm z)) = 1
  rw [h, complexFibreLineFrameCoefficient_apply C σ hSmooth L j i (φi.symm z) hj hi]
  exact complexLineTransitionAt_mul_reverse C σ i.frame j.frame _ _ _

/-- The three-frame cocycle holds on the actual triple chart overlap. -/
theorem complexFibreLineFrameCoefficient_comp_transport
    (i j k : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let φi := complexFibreLineFrameChart C σ hSmooth L i
    let φj := complexFibreLineFrameChart C σ hSmooth L j
    let φk := complexFibreLineFrameChart C σ hSmooth L k
    z ∈ (φi.symm.trans φj).source → φi.symm z ∈ φk.source →
      complexFibreLineFrameCoefficient C σ hSmooth L i j z *
          complexFibreLineFrameCoefficient C σ hSmooth L j k ((φi.symm.trans φj) z) =
        complexFibreLineFrameCoefficient C σ hSmooth L i k z := by
  letI := complexRationalPointTopology C σ
  dsimp only
  let φi := complexFibreLineFrameChart C σ hSmooth L i
  let φj := complexFibreLineFrameChart C σ hSmooth L j
  intro hz hk
  have hi := φi.map_target hz.1
  have hj := hz.2
  have hij := complexFibreLineFrameCoefficient_apply C σ hSmooth L i j (φi.symm z) hi hj
  have hik := complexFibreLineFrameCoefficient_apply C σ hSmooth L i k (φi.symm z) hi hk
  rw [φi.right_inv hz.1] at hij hik
  change complexFibreLineFrameCoefficient C σ hSmooth L i j z *
      complexFibreLineFrameCoefficient C σ hSmooth L j k (φj (φi.symm z)) =
    complexFibreLineFrameCoefficient C σ hSmooth L i k z
  rw [hij, hik, complexFibreLineFrameCoefficient_apply C σ hSmooth L j k (φi.symm z) hj hk]
  exact complexLineTransitionAt_comp C σ i.frame j.frame k.frame _ _ _ _

/-- A common restricted chart inside both frame opens lies in the genuine
frame-subordinate overlap, including its frame-domain conditions. -/
theorem complexFibreLineFrameCoefficient_restrict_source_subset
    (i j : ComplexFibreLineFrameChartIndex C σ L)
    {W : (complexFibre C σ).Opens} (hU : W ≤ i.frameOpen) (hV : W ≤ j.frameOpen)
    (i₀ : W ≤ (complexFibreChosenChart C σ hSmooth i.center).affineOpen)
    (i₁ : W ≤ (complexFibreChosenChart C σ hSmooth j.center).affineOpen)
    (hi₀ : IsOpenEmbedding (mapOfLE (complexFibreMap C σ) i₀))
    (hi₁ : IsOpenEmbedding (mapOfLE (complexFibreMap C σ) i₁))
    (r : ComplexFibreAffinePoint C σ W) :
    letI := complexRationalPointTopology C σ
    let d₀ := restrictChart (complexFibreMap C σ) i₀ hi₀ r
      (complexFibreChosenChart C σ hSmooth i.center).chart
    let d₁ := restrictChart (complexFibreMap C σ) i₁ hi₁ r
      (complexFibreChosenChart C σ hSmooth j.center).chart
    (d₀.symm.trans d₁).source ⊆
      ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)).source := by
  letI := complexRationalPointTopology C σ
  dsimp only
  intro z hz
  have hg := complexFibreGlobalChartAt_restrictTransition_source_subset C σ hSmooth
    i.center j.center i₀ i₁ hi₀ hi₁ r hz
  refine ⟨⟨hg.1, ?_⟩, ⟨hg.2, ?_⟩⟩
  · change ((complexFibreGlobalChartAt C σ hSmooth i.center).symm z).val default ∈ i.frameOpen
    rw [complexFibreGlobalChartAt_restrictChart_symm C σ hSmooth i.center i₀ hi₀ r hz.1]
    exact hU ((((restrictChart (complexFibreMap C σ) i₀ hi₀ r
      (complexFibreChosenChart C σ hSmooth i.center).chart).symm z).val default).property)
  · change ((complexFibreGlobalChartAt C σ hSmooth i.center).symm z).val default ∈ j.frameOpen
    rw [complexFibreGlobalChartAt_restrictChart_symm C σ hSmooth i.center i₀ hi₀ r hz.1]
    exact hV ((((restrictChart (complexFibreMap C σ) i₀ hi₀ r
      (complexFibreChosenChart C σ hSmooth i.center).chart).symm z).val default).property)

/-- On the complete restricted overlap the genuine global coefficient agrees
with evaluation of the actual restricted algebraic transition. -/
theorem complexFibreLineFrameCoefficient_eqOn_commonPrincipal
    (i j : ComplexFibreLineFrameChartIndex C σ L)
    {W : (complexFibre C σ).Opens} (hU : W ≤ i.frameOpen) (hV : W ≤ j.frameOpen)
    (i₀ : W ≤ (complexFibreChosenChart C σ hSmooth i.center).affineOpen)
    (i₁ : W ≤ (complexFibreChosenChart C σ hSmooth j.center).affineOpen)
    (hi₀ : IsOpenEmbedding (mapOfLE (complexFibreMap C σ) i₀))
    (hi₁ : IsOpenEmbedding (mapOfLE (complexFibreMap C σ) i₁))
    (r : ComplexFibreAffinePoint C σ W) :
    letI := complexRationalPointTopology C σ
    let d₀ := restrictChart (complexFibreMap C σ) i₀ hi₀ r
      (complexFibreChosenChart C σ hSmooth i.center).chart
    let d₁ := restrictChart (complexFibreMap C σ) i₁ hi₁ r
      (complexFibreChosenChart C σ hSmooth j.center).chart
    Set.EqOn (lineTransitionInChart (complexFibreMap C σ) i.frame j.frame W hU hV d₀)
      (complexFibreLineFrameCoefficient C σ hSmooth L i j) (d₀.symm.trans d₁).source := by
  letI := complexRationalPointTopology C σ
  dsimp only
  intro z hz
  have hfull := complexFibreLineFrameCoefficient_restrict_source_subset C σ hSmooth L
    i j hU hV i₀ i₁ hi₀ hi₁ r hz
  rw [complexFibreLineFrameCoefficient_eq_at C σ hSmooth L i j z hfull]
  symm
  apply complexLineTransitionAt_eq_evaluated C σ i.frame j.frame _ _ _ W hU hV
  exact (complexFibreGlobalChartAt_restrictChart_symm C σ hSmooth i.center
    i₀ hi₀ r hz.1).symm

/-- Localization and the actual common-principal comparison prove analyticity
of the evaluated coefficient on the entire genuine overlap. -/
theorem complexFibreLineFrameCoefficient_analyticOnNhd
    (i j : ComplexFibreLineFrameChartIndex C σ L) :
    letI := complexRationalPointTopology C σ
    let T := (complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)
    AnalyticOnNhd ℂ (complexFibreLineFrameCoefficient C σ hSmooth L i j) T.source := by
  letI := complexRationalPointTopology C σ
  dsimp only
  let D₀ := complexFibreChosenChart C σ hSmooth i.center
  let D₁ := complexFibreChosenChart C σ hSmooth j.center
  let φi := complexFibreLineFrameChart C σ hSmooth L i
  let φj := complexFibreLineFrameChart C σ hSmooth L j
  intro z hz
  change z ∈ φi.target ∧ φi.symm z ∈ φj.source at hz
  have hz₀ : z ∈ D₀.chart.target := hz.1.1
  let q₀ := D₀.chart.symm z
  have hq₀ : q₀ ∈ D₀.chart.source := D₀.chart.map_target hz₀
  have hsource : φi.symm z ∈
      ComplexFibreAffinePoint.toComplexRationalPoint C σ D₁.affineOpen ''
        D₁.chart.source := hz.2.1
  obtain ⟨q₁, hq₁, hpoint⟩ := hsource
  have hp : q₀.1 ≫ D₀.affineOpen.ι = q₁.1 ≫ D₁.affineOpen.ι :=
    congrArg Subtype.val hpoint.symm
  obtain ⟨W, i₀, i₁, hU, hV, a, b, hW₀, hW₁, r, hr₀, hr₁, hlocal⟩ :=
    complexLineTransition_exists_commonPrincipal C σ hSmooth L i.center j.center
      i.frame j.frame q₀ q₁ hp hq₀ hq₁ hz.1.2 hz.2.2
  let hi₀ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
    D₀.isAffineOpen a i₀ hW₀
  let hi₁ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
    D₁.isAffineOpen b i₁ hW₁
  let d₀ := restrictChart (complexFibreMap C σ) i₀ hi₀ r D₀.chart
  let d₁ := restrictChart (complexFibreMap C σ) i₁ hi₁ r D₁.chart
  let G := d₀.symm.trans d₁
  obtain ⟨hs₀, hs₁, hzr, hopen, hAn, hAnRev, hnz, hnzRev, hInv⟩ := hlocal
  have hanchor : d₀ r = z := by
    change D₀.chart (mapOfLE (complexFibreMap C σ) i₀ r) = z
    rw [hr₀]
    exact D₀.chart.right_inv hz₀
  have hzG : z ∈ G.source := by
    change d₀ r ∈ G.source at hzr
    simpa only [hanchor] using hzr
  have hAnG : AnalyticOnNhd ℂ
      (lineTransitionInChart (complexFibreMap C σ) i.frame j.frame W hU hV d₀)
      G.source := hAn.mono (fun _ hw => hw.1)
  have heq := complexFibreLineFrameCoefficient_eqOn_commonPrincipal C σ hSmooth L
    i j hU hV i₀ i₁ hi₀ hi₁ r
  exact (AnalyticOnNhd.congr G.open_source hAnG heq) z hzG

end ArithCoh.Archimedean
