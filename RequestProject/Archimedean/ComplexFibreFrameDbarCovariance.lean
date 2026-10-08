module

public import RequestProject.Archimedean.ComplexFibreLineTransitions
public import RequestProject.Archimedean.CommonPrincipalChartTransition
public import RequestProject.Archimedean.ChartFrameDbarCovariance

/-!
# Dolbeault covariance for the actual complex coefficient sheaf

The frame multipliers are the genuine transitions of `complexLine C σ L`,
evaluated in principal restrictions of the chosen complex-fibre charts.
Localization and the chosen charts' proved inverse-evaluation properties
supply their complex derivatives. Regular coordinates likewise supply the
complex derivative of the literal coordinate change `d₀.symm.trans d₁`.

Consequently a coefficient agreement on the actual overlap differentiates
into the weighted scalar and continuous real-linear `(0,1)`-form laws.
Only ordinary real differentiability of the target coefficient is assumed;
transition analyticity and the differentiated agreement are conclusions.
These statements are local and do not construct global cohomology or a
metric comparison.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Filter
open scoped Topology

namespace ArithCoh.Archimedean

open ArithCoh.Curves ArithCoh.RelativeCanonical AffineSchemePoint

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

section SingleChart

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (L : C.X.Modules) (p : ComplexRationalPoint C σ)
  {U V W : (complexFibre C σ).Opens}
  (A : ModuleTrivialOn (complexLine C σ L) U)
  (B : ModuleTrivialOn (complexLine C σ L) V)
  (hU : W ≤ U) (hV : W ≤ V)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : Γ(complexFibre C σ, (complexFibreChosenChart C σ hSmooth p).affineOpen))
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)

/-- The actual frame multiplier has a complex derivative throughout the
restricted target, proved from regular-section evaluation. -/
theorem complexLineTransition_hasDerivAt (z : ℂ) :
    let D := complexFibreChosenChart C σ hSmooth p
    let hi := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
      D.isAffineOpen a i hW
    let d := restrictChart (complexFibreMap C σ) i hi r D.chart
    let g := lineTransitionInChart (complexFibreMap C σ) A B W hU hV d
    z ∈ d.target → HasDerivAt g (deriv g z) z := by
  dsimp only
  intro hz
  exact ((analyticOnNhd_lineTransitionInChart_restrict (complexFibreMap C σ)
    A B hU hV (complexFibreChosenChart C σ hSmooth p).isAffineOpen a i hW r
    (complexFibreChosenChart C σ hSmooth p).chart
    (complexFibreChosenChart C σ hSmooth p).analytic_inverse_evaluation)
      z hz).differentiableAt.hasDerivAt

/-- Multiplication by the genuine frame transition commutes with local dbar.
The scalar frame convention is `A-coordinate = g_AB * B-coordinate`. -/
theorem complexLineTransition_localDbar_mul (v : ℂ → ℂ) (z : ℂ) :
    let D := complexFibreChosenChart C σ hSmooth p
    let hi := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
      D.isAffineOpen a i hW
    let d := restrictChart (complexFibreMap C σ) i hi r D.chart
    let g := lineTransitionInChart (complexFibreMap C σ) A B W hU hV d
    z ∈ d.target → DifferentiableAt ℝ v z →
      localDbar (fun w => g w * v w) z = g z * localDbar v z := by
  dsimp only
  intro hz hv
  have hg := complexLineTransition_hasDerivAt C σ hSmooth L p A B hU hV i a hW r z hz
  simpa only [mul_comm] using localDbar_mul_of_hasDerivAt hv hg

end SingleChart

section CommonPrincipal

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p₀ p₁ : ComplexRationalPoint C σ)
  {W : (complexFibre C σ).Opens}
  (i₀ : W ≤ (complexFibreChosenChart C σ hSmooth p₀).affineOpen)
  (i₁ : W ≤ (complexFibreChosenChart C σ hSmooth p₁).affineOpen)
  (a : Γ(complexFibre C σ, (complexFibreChosenChart C σ hSmooth p₀).affineOpen))
  (b : Γ(complexFibre C σ, (complexFibreChosenChart C σ hSmooth p₁).affineOpen))
  (hW₀ : W = (complexFibre C σ).basicOpen a)
  (hW₁ : W = (complexFibre C σ).basicOpen b)
  (r : ComplexFibreAffinePoint C σ W)

/-- The literal transition between the two principal-restricted chosen charts
has its actual complex derivative on the genuine transition source. -/
theorem complexFibreChosenChart_commonPrincipal_hasDerivAt (z : ℂ) :
    let D₀ := complexFibreChosenChart C σ hSmooth p₀
    let D₁ := complexFibreChosenChart C σ hSmooth p₁
    let hi₀ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
      D₀.isAffineOpen a i₀ hW₀
    let hi₁ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
      D₁.isAffineOpen b i₁ hW₁
    let d₀ := restrictChart (complexFibreMap C σ) i₀ hi₀ r D₀.chart
    let d₁ := restrictChart (complexFibreMap C σ) i₁ hi₁ r D₁.chart
    let T := d₀.symm.trans d₁
    z ∈ T.source → HasDerivAt (T : ℂ → ℂ) (deriv T z) z := by
  dsimp only
  intro hz
  let D₀ := complexFibreChosenChart C σ hSmooth p₀
  let D₁ := complexFibreChosenChart C σ hSmooth p₁
  have h := analyticOnNhd_commonPrincipalTransition (complexFibreMap C σ)
    D₀.isAffineOpen D₁.isAffineOpen a b i₀ i₁ hW₀ hW₁ r D₀.chart D₁.chart
    D₀.coordinate D₁.coordinate
    (sectionEvaluation (complexFibreMap C σ) D₀.center D₀.coordinate)
    (sectionEvaluation (complexFibreMap C σ) D₁.center D₁.coordinate)
    D₀.regularCoordinate D₁.regularCoordinate
    D₀.analytic_inverse_evaluation D₁.analytic_inverse_evaluation
  exact (h.1 z hz).differentiableAt.hasDerivAt

variable (L : C.X.Modules) {U V : (complexFibre C σ).Opens}
  (A : ModuleTrivialOn (complexLine C σ L) U)
  (B : ModuleTrivialOn (complexLine C σ L) V)
  (hU : W ≤ U) (hV : W ≤ V)

/-- Ordinary coefficient agreement on the actual overlap implies the weighted
dbar coefficient law. Neither multiplier nor coordinate analyticity is an input. -/
theorem complexLineTransition_localDbar_covariance (f v : ℂ → ℂ) (z : ℂ) :
    let D₀ := complexFibreChosenChart C σ hSmooth p₀
    let D₁ := complexFibreChosenChart C σ hSmooth p₁
    let hi₀ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
      D₀.isAffineOpen a i₀ hW₀
    let hi₁ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
      D₁.isAffineOpen b i₁ hW₁
    let d₀ := restrictChart (complexFibreMap C σ) i₀ hi₀ r D₀.chart
    let d₁ := restrictChart (complexFibreMap C σ) i₁ hi₁ r D₁.chart
    let T := d₀.symm.trans d₁
    let g := lineTransitionInChart (complexFibreMap C σ) A B W hU hV d₀
    z ∈ T.source → DifferentiableAt ℝ v (T z) →
      Set.EqOn f (fun w => g w * v (T w)) T.source →
      localDbar f z = g z * localDbar v (T z) * star (deriv T z) := by
  dsimp only
  intro hz hv hfg
  have hT := complexFibreChosenChart_commonPrincipal_hasDerivAt C σ hSmooth
    p₀ p₁ i₀ i₁ a b hW₀ hW₁ r z hz
  have hg := complexLineTransition_hasDerivAt C σ hSmooth L p₀ A B hU hV
    i₀ a hW₀ r z hz.1
  apply localDbar_frame_covariance (ht := hv) (hT := hT) (hg := hg)
  filter_upwards [((restrictChart (complexFibreMap C σ) i₀
    (isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
      (complexFibreChosenChart C σ hSmooth p₀).isAffineOpen a i₀ hW₀)
    r (complexFibreChosenChart C σ hSmooth p₀).chart).symm.trans
      (restrictChart (complexFibreMap C σ) i₁
        (isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
          (complexFibreChosenChart C σ hSmooth p₁).isAffineOpen b i₁ hW₁)
        r (complexFibreChosenChart C σ hSmooth p₁).chart)).open_source.mem_nhds hz]
    with w hw
  exact hfg hw

/-- The same actual frame and coordinate change gives equality of literal
continuous real-linear `(0,1)` forms under real-derivative pullback. -/
theorem complexLineTransition_localDbarForm_covariance (f v : ℂ → ℂ) (z : ℂ) :
    let D₀ := complexFibreChosenChart C σ hSmooth p₀
    let D₁ := complexFibreChosenChart C σ hSmooth p₁
    let hi₀ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
      D₀.isAffineOpen a i₀ hW₀
    let hi₁ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
      D₁.isAffineOpen b i₁ hW₁
    let d₀ := restrictChart (complexFibreMap C σ) i₀ hi₀ r D₀.chart
    let d₁ := restrictChart (complexFibreMap C σ) i₁ hi₁ r D₁.chart
    let T := d₀.symm.trans d₁
    let g := lineTransitionInChart (complexFibreMap C σ) A B W hU hV d₀
    z ∈ T.source → DifferentiableAt ℝ v (T z) →
      Set.EqOn f (fun w => g w * v (T w)) T.source →
      localDbarForm f z = g z • (localDbarForm v (T z)).comp (fderiv ℝ T z) := by
  dsimp only
  intro hz hv hfg
  have hT := complexFibreChosenChart_commonPrincipal_hasDerivAt C σ hSmooth
    p₀ p₁ i₀ i₁ a b hW₀ hW₁ r z hz
  have hg := complexLineTransition_hasDerivAt C σ hSmooth L p₀ A B hU hV
    i₀ a hW₀ r z hz.1
  apply localDbarForm_frame_covariance (ht := hv) (hT := hT) (hg := hg)
  filter_upwards [((restrictChart (complexFibreMap C σ) i₀
    (isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
      (complexFibreChosenChart C σ hSmooth p₀).isAffineOpen a i₀ hW₀)
    r (complexFibreChosenChart C σ hSmooth p₀).chart).symm.trans
      (restrictChart (complexFibreMap C σ) i₁
        (isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
          (complexFibreChosenChart C σ hSmooth p₁).isAffineOpen b i₁ hW₁)
        r (complexFibreChosenChart C σ hSmooth p₁).chart)).open_source.mem_nhds hz]
    with w hw
  exact hfg hw

end CommonPrincipal

end ArithCoh.Archimedean
