module

public import RequestProject.Archimedean.ChartHeatNormalizedDiagonalJets
public import RequestProject.Archimedean.ChartHeatGaussianQuadraticContractions
public import Mathlib.Tactic.FieldSimp

/-! Source preparation: exact spatial integration of the actual quadratic
first-correction jet. All moments come from the planar Gaussian contraction
producer. No coefficient or asymptotic formula is an assumption. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

/-- The six spatial contractions of a generic first-correction quadratic jet. -/
theorem integral_chartHeatFirstQuadraticJet_gaussian {a : ℝ} (ha : 0 < a)
    (v : ℝ) (L N : ℂ →L[ℝ] ℂ) (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (D : ℂ) :
    (∫ r : ℂ,
      ((1 / 2 : ℂ) * B r r * ((-1 + a * (1-v) * ‖r‖ ^ 2 : ℝ) : ℂ) +
        (a : ℂ) * N r * r) * (Real.exp (-a * ‖r‖ ^ 2) : ℂ) +
      (L r * ((-1 + a * (1-v) * ‖r‖ ^ 2 : ℝ) : ℂ) + (a : ℂ) * D * r) *
        (-(v : ℂ) * L r * (‖r‖ ^ 2 : ℝ) * (Real.exp (-a * ‖r‖ ^ 2) : ℂ))) =
      ((Real.pi * (1-2*v) / (4*a^2) : ℝ) : ℂ) * (B 1 1 + B Complex.I Complex.I) +
      ((Real.pi / (2*a) : ℝ) : ℂ) * (N 1 + Complex.I * N Complex.I) +
      ((Real.pi * v * (-2+3*v) / a^3 : ℝ) : ℂ) * (L 1 * L 1 + L Complex.I * L Complex.I) +
      ((-Real.pi * v / a^2 : ℝ) : ℂ) * D * (L 1 + Complex.I * L Complex.I) := by
  let idC : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ
  let F (n : ℕ) (r : ℂ) := B r r * ((‖r‖ ^ (2*n) * Real.exp (-a * ‖r‖ ^ 2) : ℝ) : ℂ)
  let G (n : ℕ) (r : ℂ) := (L r * L r) * ((‖r‖ ^ (2*n) * Real.exp (-a * ‖r‖ ^ 2) : ℝ) : ℂ)
  let J (n : ℕ) (r : ℂ) := (L r * idC r) * ((‖r‖ ^ (2*n) * Real.exp (-a * ‖r‖ ^ 2) : ℝ) : ℂ)
  let K (r : ℂ) := (N r * idC r) * ((‖r‖ ^ (2*0) * Real.exp (-a * ‖r‖ ^ 2) : ℝ) : ℂ)
  have hF (n : ℕ) : Integrable (F n) := integrable_chartHeatGaussian_bilinear_weighted ha n B
  have hG (n : ℕ) : Integrable (G n) := integrable_chartHeatGaussian_linear_product_weighted ha n L L
  have hJ (n : ℕ) : Integrable (J n) := integrable_chartHeatGaussian_linear_product_weighted ha n L idC
  have hK : Integrable K := integrable_chartHeatGaussian_linear_product_weighted ha 0 N idC
  have hsplit (r : ℂ) :
      ((1 / 2 : ℂ) * B r r * ((-1 + a * (1-v) * ‖r‖ ^ 2 : ℝ) : ℂ) +
        (a : ℂ) * N r * r) * (Real.exp (-a * ‖r‖ ^ 2) : ℂ) +
      (L r * ((-1 + a * (1-v) * ‖r‖ ^ 2 : ℝ) : ℂ) + (a : ℂ) * D * r) *
        (-(v : ℂ) * L r * (‖r‖ ^ 2 : ℝ) * (Real.exp (-a * ‖r‖ ^ 2) : ℂ)) =
      (-1/2 : ℂ) * F 0 r + ((a*(1-v)/2 : ℝ) : ℂ) * F 1 r +
        (a : ℂ) * K r + (v : ℂ) * G 1 r +
        ((-a*v*(1-v) : ℝ) : ℂ) * G 2 r + ((-a*v : ℝ) : ℂ) * D * J 1 r := by
    dsimp [F, G, J, K, idC]
    push_cast
    ring
  have h1 := (hF 0).const_mul (-1/2 : ℂ)
  have h2 := (hF 1).const_mul (((a*(1-v)/2 : ℝ) : ℂ))
  have h3 := hK.const_mul (a : ℂ)
  have h4 := (hG 1).const_mul (v : ℂ)
  have h5 := (hG 2).const_mul (((-a*v*(1-v) : ℝ) : ℂ))
  have h6 := (hJ 1).const_mul (((-a*v : ℝ) : ℂ) * D)
  have h12 : Integrable (fun r : ℂ =>
      (-1/2 : ℂ) * F 0 r + ((a*(1-v)/2 : ℝ) : ℂ) * F 1 r) := h1.add h2
  have h123 : Integrable (fun r : ℂ =>
      (-1/2 : ℂ) * F 0 r + ((a*(1-v)/2 : ℝ) : ℂ) * F 1 r +
        (a : ℂ) * K r) := h12.add h3
  have h1234 : Integrable (fun r : ℂ =>
      (-1/2 : ℂ) * F 0 r + ((a*(1-v)/2 : ℝ) : ℂ) * F 1 r +
        (a : ℂ) * K r + (v : ℂ) * G 1 r) := h123.add h4
  have h12345 : Integrable (fun r : ℂ =>
      (-1/2 : ℂ) * F 0 r + ((a*(1-v)/2 : ℝ) : ℂ) * F 1 r +
        (a : ℂ) * K r + (v : ℂ) * G 1 r +
        ((-a*v*(1-v) : ℝ) : ℂ) * G 2 r) := h1234.add h5
  have hi2 : (∫ r : ℂ, (-1/2 : ℂ) * F 0 r + ((a*(1-v)/2 : ℝ) : ℂ) * F 1 r) =
      (∫ r : ℂ, (-1/2 : ℂ) * F 0 r) + ∫ r : ℂ, ((a*(1-v)/2 : ℝ) : ℂ) * F 1 r :=
    integral_add h1 h2
  have hi3 : (∫ r : ℂ, (-1/2 : ℂ) * F 0 r + ((a*(1-v)/2 : ℝ) : ℂ) * F 1 r + (a : ℂ) * K r) =
      (∫ r : ℂ, (-1/2 : ℂ) * F 0 r + ((a*(1-v)/2 : ℝ) : ℂ) * F 1 r) + ∫ r : ℂ, (a : ℂ) * K r :=
    integral_add h12 h3
  have hi4 : (∫ r : ℂ, (-1/2 : ℂ) * F 0 r + ((a*(1-v)/2 : ℝ) : ℂ) * F 1 r + (a : ℂ) * K r + (v : ℂ) * G 1 r) =
      (∫ r : ℂ, (-1/2 : ℂ) * F 0 r + ((a*(1-v)/2 : ℝ) : ℂ) * F 1 r + (a : ℂ) * K r) + ∫ r : ℂ, (v : ℂ) * G 1 r :=
    integral_add h123 h4
  have hi5 : (∫ r : ℂ, (-1/2 : ℂ) * F 0 r + ((a*(1-v)/2 : ℝ) : ℂ) * F 1 r + (a : ℂ) * K r + (v : ℂ) * G 1 r + ((-a*v*(1-v) : ℝ) : ℂ) * G 2 r) =
      (∫ r : ℂ, (-1/2 : ℂ) * F 0 r + ((a*(1-v)/2 : ℝ) : ℂ) * F 1 r + (a : ℂ) * K r + (v : ℂ) * G 1 r) + ∫ r : ℂ, ((-a*v*(1-v) : ℝ) : ℂ) * G 2 r :=
    integral_add h1234 h5
  have hi6 : (∫ r : ℂ, (-1/2 : ℂ) * F 0 r + ((a*(1-v)/2 : ℝ) : ℂ) * F 1 r + (a : ℂ) * K r + (v : ℂ) * G 1 r + ((-a*v*(1-v) : ℝ) : ℂ) * G 2 r + ((-a*v : ℝ) : ℂ) * D * J 1 r) =
      (∫ r : ℂ, (-1/2 : ℂ) * F 0 r + ((a*(1-v)/2 : ℝ) : ℂ) * F 1 r + (a : ℂ) * K r + (v : ℂ) * G 1 r + ((-a*v*(1-v) : ℝ) : ℂ) * G 2 r) + ∫ r : ℂ, ((-a*v : ℝ) : ℂ) * D * J 1 r :=
    integral_add h12345 h6
  simp_rw [hsplit]
  rw [hi6, hi5, hi4, hi3, hi2]
  simp only [integral_const_mul]
  dsimp only [F, G, J, K]
  rw [integral_chartHeatGaussian_bilinear_weighted ha 0 B,
    integral_chartHeatGaussian_bilinear_weighted ha 1 B,
    integral_chartHeatGaussian_linear_product_weighted ha 0 N idC,
    integral_chartHeatGaussian_linear_product_weighted ha 1 L L,
    integral_chartHeatGaussian_linear_product_weighted ha 2 L L,
    integral_chartHeatGaussian_linear_product_weighted ha 1 L idC]
  dsimp [idC]
  norm_num [Nat.factorial]
  push_cast
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp [haC]
  ring

/-- Actual Frechet-coordinate evaluation of the spatial quadratic jet. -/
theorem integral_chartHeatNormalizedDiagonalQuadraticJet {A H : ℂ → ℝ}
    {x : ℂ} (hA : 0 < A x) (v : ℝ) :
    (∫ r : ℂ, chartHeatNormalizedDiagonalQuadraticJet A H x v r) =
      ((Real.pi * (1-2*v) / (4*(A x)^2) : ℝ) : ℂ) *
        ((fderiv ℝ (fderiv ℝ A) x 1 1 +
          fderiv ℝ (fderiv ℝ A) x Complex.I Complex.I : ℝ) : ℂ) +
      ((Real.pi / (2*A x) : ℝ) : ℂ) *
        (fderiv ℝ (chartHeatLogMetricDerivative H) x 1 +
          Complex.I * fderiv ℝ (chartHeatLogMetricDerivative H) x Complex.I) +
      ((Real.pi * v * (-2+3*v) / (A x)^3 : ℝ) : ℂ) *
        (((fderiv ℝ A x 1)^2 + (fderiv ℝ A x Complex.I)^2 : ℝ) : ℂ) +
      ((-Real.pi * v / (A x)^2 : ℝ) : ℂ) * chartHeatLogMetricDerivative H x *
        ((fderiv ℝ A x 1 : ℂ) + Complex.I * (fderiv ℝ A x Complex.I : ℂ)) := by
  let L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (fderiv ℝ A x)
  let N := fderiv ℝ (chartHeatLogMetricDerivative H) x
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    ((ContinuousLinearMap.compL ℝ ℂ ℝ ℂ) Complex.ofRealCLM).comp (fderiv ℝ (fderiv ℝ A) x)
  have he : v * A x + (1-v) * A x = A x := by ring
  have h := integral_chartHeatFirstQuadraticJet_gaussian hA v L N B
    (chartHeatLogMetricDerivative H x)
  convert h using 1
  · apply integral_congr_ae
    filter_upwards [] with r
    dsimp [L, N, B]
    unfold chartHeatNormalizedDiagonalQuadraticJet
      chartHeatNormalizedAmplitudeQuadraticJet chartHeatNormalizedAmplitudeLinearJet
      chartHeatNormalizedExponentialLinearJet chartHeatNormalizedDiagonalExponential
    rw [he]
    push_cast
    ring
  · dsimp [L, N, B]
    push_cast
    ring


end ArithCoh.Archimedean
