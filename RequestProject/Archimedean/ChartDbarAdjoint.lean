module

public import RequestProject.Archimedean.ChartDbarEnergy

/-!
# The actual flat chart formal adjoint and Laplacian

The Hermitian pairing integrates the literal test functions against complex
plane volume, conjugate linear in the first argument. Its formal adjoint is
`-partial`, where `partial = (D_1 - i D_i)/2`. The composite is the negative
Euclidean Laplacian divided by four. These are local compact-support results;
the global line metric, Hilbert graph domain and closed operator remain separate.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory
open scoped Distributions ContDiff

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

/-- The complementary Wirtinger derivative on the actual chart test space. -/
def chartDpartial (Ω : Opens ℂ) : 𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, ℂ) :=
  (2 : ℂ)⁻¹ • (chartDirectional Ω 1 - Complex.I • chartDirectional Ω Complex.I)

@[simp] theorem chartDpartial_apply (f : 𝓓(Ω, ℂ)) (z : ℂ) :
    chartDpartial Ω f z =
      (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) := rfl

theorem chartDbar_eq_directional (Ω : Opens ℂ) :
    chartDbar Ω =
      (2 : ℂ)⁻¹ • (chartDirectional Ω 1 + Complex.I • chartDirectional Ω Complex.I) := by
  ext f z
  rfl

/-- Hermitian pairing in the flat chart measure, conjugate linear on the left. -/
def chartHermitianPair (f g : 𝓓(Ω, ℂ)) : ℂ := ∫ z, star (f z) * g z

theorem integrable_test_conj_mul (f g : 𝓓(Ω, ℂ)) :
    Integrable (fun z => star (f z) * g z) := by
  simpa only [mul_comm] using integrable_test_mul_conj g f

theorem chartHermitianPair_add_left (f g h : 𝓓(Ω, ℂ)) :
    chartHermitianPair (f + g) h = chartHermitianPair f h + chartHermitianPair g h := by
  change (∫ z, star (f z + g z) * h z) = _
  simp only [chartHermitianPair, star_add, add_mul]
  exact integral_add (integrable_test_conj_mul f h) (integrable_test_conj_mul g h)

theorem chartHermitianPair_add_right (f g h : 𝓓(Ω, ℂ)) :
    chartHermitianPair f (g + h) = chartHermitianPair f g + chartHermitianPair f h := by
  change (∫ z, star (f z) * (g z + h z)) = _
  simp only [chartHermitianPair, mul_add]
  exact integral_add (integrable_test_conj_mul f g) (integrable_test_conj_mul f h)

theorem chartHermitianPair_smul_left (c : ℂ) (f g : 𝓓(Ω, ℂ)) :
    chartHermitianPair (c • f) g = star c * chartHermitianPair f g := by
  change (∫ z, star (c * f z) * g z) = _
  simp only [chartHermitianPair, star_mul, mul_assoc, mul_comm (star (f _)) (star c)]
  exact integral_const_mul _ _

theorem chartHermitianPair_smul_right (c : ℂ) (f g : 𝓓(Ω, ℂ)) :
    chartHermitianPair f (c • g) = c * chartHermitianPair f g := by
  change (∫ z, star (f z) * (c * g z)) = _
  unfold chartHermitianPair
  simp_rw [mul_left_comm (star (f _)) c]
  exact integral_const_mul _ _

/-- The actual real directional derivative is skew adjoint on test functions. -/
theorem chartHermitianPair_directional (f g : 𝓓(Ω, ℂ)) (v : ℂ) :
    chartHermitianPair (chartDirectional Ω v f) g =
      -chartHermitianPair f (chartDirectional Ω v g) := by
  have h := test_directional_integration_by_parts (chartConj Ω f) g v
  simp only [chartConj_apply, chartConj_fderiv] at h
  change (∫ z, star (fderiv ℝ f z v) * g z) =
    -(∫ z, star (f z) * fderiv ℝ g z v)
  simpa only [neg_neg] using congrArg Neg.neg h.symm

/-- The Euclidean formal adjoint is derived from the genuine Hermitian pairing. -/
theorem chartDbar_formalAdjoint (f g : 𝓓(Ω, ℂ)) :
    chartHermitianPair (chartDbar Ω f) g =
      chartHermitianPair f (-(chartDpartial Ω g)) := by
  rw [chartDbar_eq_directional]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    chartHermitianPair_smul_left, chartHermitianPair_add_left,
    chartHermitianPair_directional, map_inv₀, Complex.star_def, Complex.conj_ofNat,
    Complex.conj_I]
  rw [show -(chartDpartial Ω g) =
      -(2 : ℂ)⁻¹ • (chartDirectional Ω 1 g + (-Complex.I) • chartDirectional Ω Complex.I g)
      by simp [chartDpartial, sub_eq_add_neg, neg_smul, add_comm]]
  rw [chartHermitianPair_smul_right, chartHermitianPair_add_right,
    chartHermitianPair_smul_right]
  ring

/-- The Laplacian is the sum of actual second real coordinate derivatives. -/
def chartLaplacian (Ω : Opens ℂ) : 𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, ℂ) :=
  (chartDirectional Ω 1).comp (chartDirectional Ω 1) +
    (chartDirectional Ω Complex.I).comp (chartDirectional Ω Complex.I)

/-- Cancellation of the mixed derivatives gives the precise Laplacian factor. -/
theorem chartDpartial_dbar (f : 𝓓(Ω, ℂ)) :
    chartDpartial Ω (chartDbar Ω f) = (4 : ℂ)⁻¹ • chartLaplacian Ω f := by
  rw [chartDbar_eq_directional]
  unfold chartDpartial chartLaplacian
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, map_smul, map_add]
  rw [chartDirectional_comm f 1 Complex.I]
  apply TestFunction.ext
  intro z
  change (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ *
    (chartDirectional Ω 1 (chartDirectional Ω 1 f) z -
      Complex.I * chartDirectional Ω 1 (chartDirectional Ω Complex.I f) z) +
    Complex.I * ((2 : ℂ)⁻¹ *
      (chartDirectional Ω 1 (chartDirectional Ω Complex.I f) z -
        Complex.I * chartDirectional Ω Complex.I (chartDirectional Ω Complex.I f) z))) =
    (4 : ℂ)⁻¹ * (chartDirectional Ω 1 (chartDirectional Ω 1 f) z +
      chartDirectional Ω Complex.I (chartDirectional Ω Complex.I f) z)
  norm_num
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The flat chart adjoint composite is the negative Laplacian divided by four. -/
theorem chartDbar_adjoint_comp (f : 𝓓(Ω, ℂ)) :
    -(chartDpartial Ω (chartDbar Ω f)) = -(4 : ℂ)⁻¹ • chartLaplacian Ω f := by
  rw [chartDpartial_dbar, neg_smul]

end ArithCoh.Archimedean
