module

public import RequestProject.Archimedean.ChartLineTransitions
public import RequestProject.Archimedean.ComplexFibreChosenChart

/-!
# Holomorphic frame transitions of the actual complex coefficient sheaf

For the actual pullback `complexLine C σ L`, genuine algebraic frame changes
are evaluated in the already constructed complex-fibre charts. Their analytic
regularity is proved from localization, and their nonvanishing and inverse
identities are proved from the reverse algebraic frame change.

At every genuine point belonging to two chart sources and two frame domains,
the endpoint constructs a common principal refinement inside both frame
domains. The retained coordinate changes use the literal restricted charts.
The hypotheses keep generic-fibre smooth relative dimension one, the genuine
frames, and membership in their actual domains explicit.

This is a local analytification bridge. It does not yet construct the total
analytic line bundle, smooth coefficient-valued forms, or their differential.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField

namespace ArithCoh.Archimedean

open ArithCoh.Curves ArithCoh.RelativeCanonical AffineSchemePoint

/-- A common principal neighborhood can also be required to lie in any given
open neighborhood. This will enforce the actual algebraic frame domains. -/
theorem exists_commonPrincipal_le_open
    {X : Scheme.{0}} {U V P : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (x : X) (hxU : x ∈ U) (hxV : x ∈ V) (hxP : x ∈ P) :
    ∃ (a : Γ(X, U)) (b : Γ(X, V)),
      X.basicOpen a = X.basicOpen b ∧ X.basicOpen a ≤ P ∧ x ∈ X.basicOpen a := by
  obtain ⟨b, hbP, hxb⟩ := hV.exists_basicOpen_le ⟨x, hxP⟩ hxV
  obtain ⟨a, c, hac, hxa⟩ :=
    exists_basicOpen_le_affine_inter hU (hV.basicOpen b) x ⟨hxU, hxb⟩
  obtain ⟨b', hb'⟩ := IsAffineOpen.basicOpen_basicOpen_is_basicOpen hV b c
  refine ⟨a, b', hac.trans hb'.symm, ?_, hxa⟩
  rw [hac]
  exact (X.basicOpen_le c).trans hbP

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Actual local scalar frames are obtained from the proved rank-one pullback,
not supplied by a new analytic bundle interface. -/
theorem complexLine_exists_scalarFrame (L : C.X.Modules) (hL : LocallyRankOne L)
    (p : ComplexRationalPoint C σ) :
    ∃ U : (complexFibre C σ).Opens, p.1 default ∈ U ∧
      Nonempty (ModuleTrivialOn (complexLine C σ L) U) := by
  obtain ⟨U, hp, ⟨e⟩⟩ := complexLine_locallyRankOne C σ L hL (p.1 default)
  exact ⟨U, hp, ⟨lineCoordinatesOfRestrictionIso e⟩⟩

/-- Both opposite genuine frame coefficients are analytic and nonzero in the
two restricted chosen charts. Their product, after the literal coordinate
transition, is one on its actual source. No line-transition analyticity or
inverse identity is an input. -/
theorem complexLineTransition_analyticOnNhd_commonPrincipal
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (L : C.X.Modules) (p₀ p₁ : ComplexRationalPoint C σ)
    {U V W : (complexFibre C σ).Opens}
    (A : ModuleTrivialOn (complexLine C σ L) U)
    (B : ModuleTrivialOn (complexLine C σ L) V)
    (hU : W ≤ U) (hV : W ≤ V)
    (i₀ : W ≤ (complexFibreChosenChart C σ hSmooth p₀).affineOpen)
    (i₁ : W ≤ (complexFibreChosenChart C σ hSmooth p₁).affineOpen)
    (a : Γ(complexFibre C σ, (complexFibreChosenChart C σ hSmooth p₀).affineOpen))
    (b : Γ(complexFibre C σ, (complexFibreChosenChart C σ hSmooth p₁).affineOpen))
    (hW₀ : W = (complexFibre C σ).basicOpen a)
    (hW₁ : W = (complexFibre C σ).basicOpen b)
    (r : ComplexFibreAffinePoint C σ W) :
    let D₀ := complexFibreChosenChart C σ hSmooth p₀
    let D₁ := complexFibreChosenChart C σ hSmooth p₁
    let hi₀ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
      D₀.isAffineOpen a i₀ hW₀
    let hi₁ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
      D₁.isAffineOpen b i₁ hW₁
    let d₀ := restrictChart (complexFibreMap C σ) i₀ hi₀ r D₀.chart
    let d₁ := restrictChart (complexFibreMap C σ) i₁ hi₁ r D₁.chart
    let g₀₁ := lineTransitionInChart (complexFibreMap C σ) A B W hU hV d₀
    let g₁₀ := lineTransitionInChart (complexFibreMap C σ) B A W hV hU d₁
    AnalyticOnNhd ℂ g₀₁ d₀.target ∧ AnalyticOnNhd ℂ g₁₀ d₁.target ∧
      (∀ z ∈ d₀.target, g₀₁ z ≠ 0) ∧ (∀ z ∈ d₁.target, g₁₀ z ≠ 0) ∧
      ∀ z ∈ (d₀.symm.trans d₁).source, g₀₁ z * g₁₀ ((d₀.symm.trans d₁) z) = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact analyticOnNhd_lineTransitionInChart_restrict (complexFibreMap C σ) A B hU hV
      (complexFibreChosenChart C σ hSmooth p₀).isAffineOpen a i₀ hW₀ r
      (complexFibreChosenChart C σ hSmooth p₀).chart
      (complexFibreChosenChart C σ hSmooth p₀).analytic_inverse_evaluation
  · exact analyticOnNhd_lineTransitionInChart_restrict (complexFibreMap C σ) B A hV hU
      (complexFibreChosenChart C σ hSmooth p₁).isAffineOpen b i₁ hW₁ r
      (complexFibreChosenChart C σ hSmooth p₁).chart
      (complexFibreChosenChart C σ hSmooth p₁).analytic_inverse_evaluation
  · intro z _
    exact lineTransitionInChart_ne_zero (complexFibreMap C σ) A B W hU hV _ z
  · intro z _
    exact lineTransitionInChart_ne_zero (complexFibreMap C σ) B A W hV hU _ z
  · intro z hz
    exact lineTransitionInChart_mul_reverse_transport (complexFibreMap C σ)
      A B W hU hV _ _ hz

/-- A genuine common chart point in both algebraic frame domains produces a
common principal restriction with nonempty actual overlap and holomorphic,
nowhere-zero coefficient transitions. The frame domains need not themselves
be affine or coincide with the chosen affine chart domains. -/
theorem complexLineTransition_exists_commonPrincipal
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (L : C.X.Modules) (p₀ p₁ : ComplexRationalPoint C σ)
    {U V : (complexFibre C σ).Opens}
    (A : ModuleTrivialOn (complexLine C σ L) U)
    (B : ModuleTrivialOn (complexLine C σ L) V)
    (q₀ : ComplexFibreAffinePoint C σ (complexFibreChosenChart C σ hSmooth p₀).affineOpen)
    (q₁ : ComplexFibreAffinePoint C σ (complexFibreChosenChart C σ hSmooth p₁).affineOpen)
    (hp : q₀.1 ≫ (complexFibreChosenChart C σ hSmooth p₀).affineOpen.ι =
      q₁.1 ≫ (complexFibreChosenChart C σ hSmooth p₁).affineOpen.ι)
    (hq₀ : q₀ ∈ (complexFibreChosenChart C σ hSmooth p₀).chart.source)
    (hq₁ : q₁ ∈ (complexFibreChosenChart C σ hSmooth p₁).chart.source)
    (hA : (q₀.1 ≫ (complexFibreChosenChart C σ hSmooth p₀).affineOpen.ι) default ∈ U)
    (hB : (q₀.1 ≫ (complexFibreChosenChart C σ hSmooth p₀).affineOpen.ι) default ∈ V) :
    let D₀ := complexFibreChosenChart C σ hSmooth p₀
    let D₁ := complexFibreChosenChart C σ hSmooth p₁
    ∃ (W : (complexFibre C σ).Opens) (i₀ : W ≤ D₀.affineOpen) (i₁ : W ≤ D₁.affineOpen)
      (hU : W ≤ U) (hV : W ≤ V)
      (a : Γ(complexFibre C σ, D₀.affineOpen))
      (b : Γ(complexFibre C σ, D₁.affineOpen))
      (hW₀ : W = (complexFibre C σ).basicOpen a)
      (hW₁ : W = (complexFibre C σ).basicOpen b)
      (r : ComplexFibreAffinePoint C σ W),
      mapOfLE (complexFibreMap C σ) i₀ r = q₀ ∧
      mapOfLE (complexFibreMap C σ) i₁ r = q₁ ∧
      (let hi₀ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
         D₀.isAffineOpen a i₀ hW₀
       let hi₁ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
         D₁.isAffineOpen b i₁ hW₁
       let d₀ := restrictChart (complexFibreMap C σ) i₀ hi₀ r D₀.chart
       let d₁ := restrictChart (complexFibreMap C σ) i₁ hi₁ r D₁.chart
       let g₀₁ := lineTransitionInChart (complexFibreMap C σ) A B W hU hV d₀
       let g₁₀ := lineTransitionInChart (complexFibreMap C σ) B A W hV hU d₁
       r ∈ d₀.source ∧ r ∈ d₁.source ∧ d₀ r ∈ (d₀.symm.trans d₁).source ∧
       IsOpen (d₀.symm.trans d₁).source ∧
       AnalyticOnNhd ℂ g₀₁ d₀.target ∧ AnalyticOnNhd ℂ g₁₀ d₁.target ∧
       (∀ z ∈ d₀.target, g₀₁ z ≠ 0) ∧ (∀ z ∈ d₁.target, g₁₀ z ≠ 0) ∧
       ∀ z ∈ (d₀.symm.trans d₁).source,
         g₀₁ z * g₁₀ ((d₀.symm.trans d₁) z) = 1) := by
  dsimp only
  let D₀ := complexFibreChosenChart C σ hSmooth p₀
  let D₁ := complexFibreChosenChart C σ hSmooth p₁
  let x : complexFibre C σ := (q₀.1 ≫ D₀.affineOpen.ι) default
  have hx₀ : x ∈ D₀.affineOpen := (q₀.1 default).property
  have hx₁ : x ∈ D₁.affineOpen := by
    change (q₀.1 ≫ D₀.affineOpen.ι) default ∈ D₁.affineOpen
    rw [hp]
    exact (q₁.1 default).property
  obtain ⟨a, b, hab, hAB, hx⟩ := exists_commonPrincipal_le_open
    D₀.isAffineOpen D₁.isAffineOpen x hx₀ hx₁ (show x ∈ U ⊓ V from ⟨hA, hB⟩)
  let W := (complexFibre C σ).basicOpen a
  have i₀ : W ≤ D₀.affineOpen := (complexFibre C σ).basicOpen_le a
  have i₁ : W ≤ D₁.affineOpen := by
    change (complexFibre C σ).basicOpen a ≤ D₁.affineOpen
    rw [hab]
    exact (complexFibre C σ).basicOpen_le b
  have hU : W ≤ U := hAB.trans inf_le_left
  have hV : W ≤ V := hAB.trans inf_le_right
  obtain ⟨r, hr⟩ := exists_affineSchemePoint_of_mem (complexFibreMap C σ) W
    (q₀.1 ≫ D₀.affineOpen.ι) (by simpa only [Category.assoc] using q₀.2) hx
  have hr₀ : mapOfLE (complexFibreMap C σ) i₀ r = q₀ := by
    apply Subtype.ext
    apply (cancel_mono D₀.affineOpen.ι).1
    change (mapOfLE (complexFibreMap C σ) i₀ r).1 ≫ D₀.affineOpen.ι =
      q₀.1 ≫ D₀.affineOpen.ι
    rw [mapOfLE_comp_ι]
    exact hr
  have hr₁ : mapOfLE (complexFibreMap C σ) i₁ r = q₁ := by
    apply Subtype.ext
    apply (cancel_mono D₁.affineOpen.ι).1
    change (mapOfLE (complexFibreMap C σ) i₁ r).1 ≫ D₁.affineOpen.ι =
      q₁.1 ≫ D₁.affineOpen.ι
    rw [mapOfLE_comp_ι]
    exact hr.trans hp
  refine ⟨W, i₀, i₁, hU, hV, a, b, rfl, hab, r, hr₀, hr₁, ?_⟩
  let hi₀ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
    D₀.isAffineOpen a i₀ rfl
  let hi₁ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
    D₁.isAffineOpen b i₁ hab
  let d₀ := restrictChart (complexFibreMap C σ) i₀ hi₀ r D₀.chart
  let d₁ := restrictChart (complexFibreMap C σ) i₁ hi₁ r D₁.chart
  have hs₀ : r ∈ d₀.source := by
    change r ∈ Set.univ ∧ mapOfLE (complexFibreMap C σ) i₀ r ∈ D₀.chart.source
    exact ⟨Set.mem_univ _, hr₀.symm ▸ hq₀⟩
  have hs₁ : r ∈ d₁.source := by
    change r ∈ Set.univ ∧ mapOfLE (complexFibreMap C σ) i₁ r ∈ D₁.chart.source
    exact ⟨Set.mem_univ _, hr₁.symm ▸ hq₁⟩
  refine ⟨hs₀, hs₁, ?_, (d₀.symm.trans d₁).open_source, ?_⟩
  · change d₀ r ∈ d₀.target ∧ d₀.symm (d₀ r) ∈ d₁.source
    refine ⟨d₀.map_source hs₀, ?_⟩
    rw [d₀.left_inv hs₀]
    exact hs₁
  · exact complexLineTransition_analyticOnNhd_commonPrincipal C σ hSmooth L p₀ p₁
      A B hU hV i₀ i₁ a b rfl hab r

end ArithCoh.Archimedean
