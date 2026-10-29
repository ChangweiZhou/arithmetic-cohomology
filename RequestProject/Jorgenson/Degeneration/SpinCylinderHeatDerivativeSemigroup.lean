module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderRadialHeatDerivative
public import RequestProject.Jorgenson.Degeneration.SpinRadialModeHeatInvariance

/-! Original radial heat differentiation composes with the SAME native heat
semigroup and is the literal weak radial derivative against every core test. -/
@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialModeHeatFreeDerivative_add (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (u : RadialL2) :
    radialModeHeatFreeDerivative ℓ hℓ n (add_pos hs ht) u =
      radialModeHeatFreeDerivative ℓ hℓ n hs (radialModeHeat ℓ hℓ n t u) :=
  (closedFactor ℓ 0 hℓ).mem_graph_snd_inj
    (radialModeHeatFreeDerivative_graph ℓ hℓ n (add_pos hs ht) u)
    (radialModeHeatFreeDerivative_graph ℓ hℓ n hs (radialModeHeat ℓ hℓ n t u))
    (radialModeHeat_add ℓ hℓ n hs ht u)

theorem cylinderRadialHeatDerivative_add (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    cylinderRadialHeatDerivative ℓ hℓ (add_pos hs ht) =
      (cylinderRadialHeatDerivative ℓ hℓ hs).comp (cylinderHeatPositiveTime ℓ hℓ t) := by
  apply ContinuousLinearMap.ext
  intro u
  apply cylinderSeparationUnitary.symm.injective
  apply lp.ext
  funext n
  simp only [cylinderSeparationUnitary_symm_apply,ContinuousLinearMap.comp_apply,
    cylinderRadialHeatDerivative_coefficient,cylinderHeat_coefficient ℓ hℓ ht]
  exact radialModeHeatFreeDerivative_add ℓ hℓ n hs ht (cylinderCoefficientL2 n u)

theorem cylinderRadialHeatDerivative_half (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    cylinderRadialHeatDerivative ℓ hℓ ht =
      (cylinderRadialHeatDerivative ℓ hℓ (half_pos ht)).comp (cylinderHeatPositiveTime ℓ hℓ (t / 2)) := by
  simpa only [add_halves] using cylinderRadialHeatDerivative_add ℓ hℓ (half_pos ht) (half_pos ht)

theorem testAdjoint_zero_eq_neg_deriv (ℓ : ℝ) (hℓ : ℓ ≠ 0) (f : RadialTest) :
    testAdjoint ℓ 0 hℓ f = -testDeriv f := by
  ext r
  simp only [testAdjoint_apply,testDeriv_apply,superpotential,zero_div,Complex.ofReal_zero,zero_mul,sub_zero]
  rfl

theorem cylinderRadialHeatDerivative_weak_mode_test (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : CylinderL2) (n : ℤ) (f : RadialTest) :
    inner ℂ (cylinderCoefficientL2 n (cylinderRadialHeatDerivative ℓ hℓ ht u)) (testL2 f) =
      -inner ℂ (cylinderCoefficientL2 n (cylinderHeatPositiveTime ℓ hℓ t u)) (testL2 (testDeriv f)) := by
  have hg := cylinderRadialHeatDerivative_original_graph ℓ hℓ ht u n
  rw [closedFactor_graph] at hg
  have hi := factorClosedGraph_weak_identity ℓ 0 hℓ hg f
  have he : testL2 (testAdjoint ℓ 0 hℓ f) = -testL2 (testDeriv f) := by
    rw [testAdjoint_zero_eq_neg_deriv]
    exact testL2Linear.map_neg (testDeriv f)
  rw [he,inner_neg_right] at hi
  exact hi

end ArithCoh.Jorgenson.Degeneration.Spin
