module

public import RequestProject.Archimedean.ChartStokes
public import RequestProject.Archimedean.ChartComplementaryWirtingerCovariance
public import RequestProject.Archimedean.ComplexFibrePartitionDbar

/-!
# Compact-test Stokes against an actual holomorphic coefficient

A test function times a coefficient analytic on its chart is an actual
globally smooth, compactly supported test function. Its derivative integrates
to zero by real integration by parts against the constant one. The genuine
Wirtinger product rule identifies this derivative with dbar(f) times the
holomorphic coefficient on the chart; both derivatives vanish off the chart.

No extra cutoff, global Stokes premise, or assumed boundary pairing is used.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set
open scoped Distributions ContDiff

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

/-- Every directional derivative of a genuine smooth compact test is
integrable on the complex plane. -/
theorem integrable_test_fderiv (f : 𝓓(Ω, ℂ)) (v : ℂ) :
    Integrable (fun z => fderiv ℝ f z v) :=
  ((contDiff_infty_iff_fderiv.mp f.contDiff).2.continuous.clm_apply
    continuous_const).integrable_of_hasCompactSupport
      (f.hasCompactSupport.fderiv_apply ℝ v)

/-- Real integration by parts against the constant one gives the zero
integral of each directional derivative, with no auxiliary test cutoff. -/
theorem integral_test_fderiv_eq_zero (f : 𝓓(Ω, ℂ)) (v : ℂ) :
    (∫ z, fderiv ℝ f z v) = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : ℂ => (1 : ℂ)) (g := (f : ℂ → ℂ)) (v := v)
    (by simp)
    (by simpa only [one_mul] using integrable_test_fderiv f v)
    (by simpa only [one_mul] using
      f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
    (differentiable_const (1 : ℂ)) (contDiff_infty_iff_fderiv.mp f.contDiff).1
  simpa using h

/-- The literal project-normalized Wirtinger derivative of a genuine test
has zero integral. -/
theorem integral_test_localDbar_eq_zero (f : 𝓓(Ω, ℂ)) :
    (∫ z, localDbar f z) = 0 := by
  have heq : localDbar f = fun z =>
      (2 : ℂ)⁻¹ * fderiv ℝ f z 1 +
        ((2 : ℂ)⁻¹ * Complex.I) * fderiv ℝ f z Complex.I := by
    funext z
    simp only [localDbar, dbarCoefficient_apply]
    ring
  rw [heq, integral_add
    ((integrable_test_fderiv f 1).const_mul _)
    ((integrable_test_fderiv f Complex.I).const_mul _)]
  simp only [integral_const_mul, integral_test_fderiv_eq_zero, mul_zero, add_zero]

/-- The actual compact product has exactly the expected dbar coefficient
everywhere, including outside the chart target. -/
theorem chartSupportedComplexCoefficientTest_localDbar_of_analyticOnNhd
    (f : 𝓓(Ω, ℂ)) (h : ℂ → ℂ) (hh : AnalyticOnNhd ℂ h Ω) (z : ℂ) :
    localDbar
      (chartSupportedComplexCoefficientTest f h
        ((hh.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ)) z =
      localDbar f z * h z := by
  let q := chartSupportedComplexCoefficientTest f h
    ((hh.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ)
  change localDbar q z = localDbar f z * h z
  by_cases hz : z ∈ Ω
  · change localDbar (fun w => f w * h w) z = _
    exact localDbar_mul_of_hasDerivAt
      ((contDiff_infty_iff_fderiv.mp f.contDiff).1 z)
      ((hh z hz).differentiableAt.hasDerivAt)
  · have hqzero : localDbar q z = 0 := by
      change (chartDbar Ω q) z = 0
      exact image_eq_zero_of_notMem_tsupport
        (fun hs => hz ((chartDbar Ω q).tsupport_subset hs))
    have hfzero : localDbar f z = 0 := by
      change (chartDbar Ω f) z = 0
      exact image_eq_zero_of_notMem_tsupport
        (fun hs => hz ((chartDbar Ω f).tsupport_subset hs))
    rw [hqzero, hfzero, zero_mul]

/-- The mixed test/holomorphic derivative integrand is genuinely integrable. -/
theorem integrable_localDbar_test_mul_analytic
    (f : 𝓓(Ω, ℂ)) (h : ℂ → ℂ) (hh : AnalyticOnNhd ℂ h Ω) :
    Integrable (fun z => localDbar f z * h z) := by
  let q := chartSupportedComplexCoefficientTest f h
    ((hh.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ)
  have heq : (fun z => localDbar f z * h z) = (chartDbar Ω q : ℂ → ℂ) := by
    funext z
    exact (chartSupportedComplexCoefficientTest_localDbar_of_analyticOnNhd f h hh z).symm
  rw [heq]
  exact (chartDbar Ω q).contDiff.continuous.integrable_of_hasCompactSupport
    (chartDbar Ω q).hasCompactSupport

/-- Actual compact-test Stokes against a holomorphic complementary
coefficient, without requiring that coefficient to have compact support. -/
theorem integral_localDbar_test_mul_analytic_eq_zero
    (f : 𝓓(Ω, ℂ)) (h : ℂ → ℂ) (hh : AnalyticOnNhd ℂ h Ω) :
    (∫ z, localDbar f z * h z) = 0 := by
  let q := chartSupportedComplexCoefficientTest f h
    ((hh.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ)
  have heq : (fun z => localDbar f z * h z) = localDbar q := by
    funext z
    exact (chartSupportedComplexCoefficientTest_localDbar_of_analyticOnNhd f h hh z).symm
  rw [heq]
  exact integral_test_localDbar_eq_zero q

/-- The same vanishing for the literal wedge with the fixed project
orientation dbarz wedge dz = 2i. -/
theorem integral_test_dbar_wedge_holomorphic_eq_zero
    (f : 𝓓(Ω, ℂ)) (h : ℂ → ℂ) (hh : AnalyticOnNhd ℂ h Ω) :
    (∫ z, orientedCoefficient
      (wedgeOne (form01 (localDbar f z)) (form10 (h z)))) = 0 := by
  simp only [complementary_wedge_coefficient, integral_const_mul,
    integral_localDbar_test_mul_analytic_eq_zero f h hh, mul_zero]

end ArithCoh.Archimedean

