module
public import RequestProject.Parshin.PrymBoundaryAnalytic.AnalyticEvenDescent
public import RequestProject.Parshin.PrymBoundaryAnalytic.RamifiedPullback
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymBoundaryAnalytic

/-- End-to-end local branched-form statement. Analyticity and actual deck
anti-invariance construct the downstairs analytic coefficient. Nonvanishing
then proves a genuine simple pole, its leading limit, and the pullback identity.
No descent, pole order, or leading coefficient is supplied as a hypothesis. -/
theorem antiInvariantGerm_ramified_quadratic (a : ℂ → ℂ)
    (ha : AnalyticAt ℂ a 0)
    (hanti : ∀ᶠ w in 𝓝 (0 : ℂ), a (-w)*(-1) = -a w) (ha0 : a 0 ≠ 0) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ φ 0 = a 0 ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), a w = φ (w^2)) ∧
      MeromorphicAt (ramifiedQuadraticCoefficient φ) 0 ∧
      meromorphicOrderAt (ramifiedQuadraticCoefficient φ) 0 = (-1 : ℤ) ∧
      Tendsto (fun z : ℂ => z*ramifiedQuadraticCoefficient φ z)
        (𝓝[≠] 0) (𝓝 (a 0^2/4)) ∧
      a 0^2/4 ≠ 0 ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        ramifiedQuadraticCoefficient φ (branchCoordinate w)*(2*w)^2 = a w^2 := by
  obtain ⟨φ,hφ,hφ0,heq⟩ :=
    analyticAntiInvariantDifferential_germ_descent_value a ha hanti
  have hn : φ 0 ≠ 0 := by simpa only [hφ0] using ha0
  have hlim := ramifiedQuadratic_leading_limit φ hφ.continuousAt
  rw [hφ0] at hlim
  refine ⟨φ,hφ,hφ0,heq,ramifiedQuadratic_meromorphicAt φ hφ,
    ramifiedQuadratic_order φ hφ hn,hlim,?_,?_⟩
  · exact div_ne_zero (pow_ne_zero 2 ha0) (by norm_num)
  · filter_upwards [heq.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hw0
    simpa only [antiFormCoefficient,branchCoordinate,← hw] using
      ramifiedQuadratic_pullback φ w (show w ≠ 0 from hw0)

end ArithCoh.Parshin.PrymBoundaryAnalytic
