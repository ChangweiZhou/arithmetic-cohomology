module

public import RequestProject.Jorgenson.ForwardFlatTorusFourierModes

/-!
# Literal differential expression on finite trigonometric polynomials

UNCOMPILED CANDIDATE. Actual finite sums are differentiated before the
eigenpair graph is formed. This supplies the finite test-domain equation,
not an assumption that an arbitrary closed operator is diagonal.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

variable {ι : Type*}

def flatPlanePolynomial (s : Finset ι) (u v : ι → ℝ) (c : ι → ℂ) (x y : ℝ) : ℂ :=
  ∑ i ∈ s, c i * flatPlaneWave (u i) (v i) x y

theorem hasDerivAt_flatPlanePolynomial_x (s : Finset ι) (u v : ι → ℝ)
    (c : ι → ℂ) (x y : ℝ) :
    HasDerivAt (fun r => flatPlanePolynomial s u v c r y)
      (flatPlanePolynomial s u v (fun i => c i * flatFrequency (u i)) x y) x := by
  simpa only [flatPlanePolynomial, mul_assoc] using
    HasDerivAt.fun_sum (u := s) (fun i _ =>
      (hasDerivAt_flatPlaneWave_x (u i) (v i) x y).const_mul (c i))

theorem hasDerivAt_flatPlanePolynomial_y (s : Finset ι) (u v : ι → ℝ)
    (c : ι → ℂ) (x y : ℝ) :
    HasDerivAt (fun r => flatPlanePolynomial s u v c x r)
      (flatPlanePolynomial s u v (fun i => c i * flatFrequency (v i)) x y) y := by
  simpa only [flatPlanePolynomial, mul_assoc] using
    HasDerivAt.fun_sum (u := s) (fun i _ =>
      (hasDerivAt_flatPlaneWave_y (u i) (v i) x y).const_mul (c i))

theorem flatPlanePolynomial_deriv_x (s : Finset ι) (u v : ι → ℝ)
    (c : ι → ℂ) (x y : ℝ) :
    deriv (fun r => flatPlanePolynomial s u v c r y) x =
      flatPlanePolynomial s u v (fun i => c i * flatFrequency (u i)) x y :=
  (hasDerivAt_flatPlanePolynomial_x s u v c x y).deriv

theorem flatPlanePolynomial_deriv_y (s : Finset ι) (u v : ι → ℝ)
    (c : ι → ℂ) (x y : ℝ) :
    deriv (fun r => flatPlanePolynomial s u v c x r) y =
      flatPlanePolynomial s u v (fun i => c i * flatFrequency (v i)) x y :=
  (hasDerivAt_flatPlanePolynomial_y s u v c x y).deriv

theorem flatPlanePolynomial_deriv_xx (s : Finset ι) (u v : ι → ℝ)
    (c : ι → ℂ) (x y : ℝ) :
    deriv (fun r => deriv (fun z => flatPlanePolynomial s u v c z y) r) x =
      flatPlanePolynomial s u v (fun i => c i * flatFrequency (u i) ^ 2) x y := by
  simp_rw [flatPlanePolynomial_deriv_x]
  simp only [flatPlanePolynomial, pow_two, mul_assoc]

theorem flatPlanePolynomial_deriv_yy (s : Finset ι) (u v : ι → ℝ)
    (c : ι → ℂ) (x y : ℝ) :
    deriv (fun r => deriv (fun z => flatPlanePolynomial s u v c x z) r) y =
      flatPlanePolynomial s u v (fun i => c i * flatFrequency (v i) ^ 2) x y := by
  simp_rw [flatPlanePolynomial_deriv_y]
  simp only [flatPlanePolynomial, pow_two, mul_assoc]

theorem flatPlanePolynomial_deriv_xy (s : Finset ι) (u v : ι → ℝ)
    (c : ι → ℂ) (x y : ℝ) :
    deriv (fun r => deriv (fun z => flatPlanePolynomial s u v c r z) y) x =
      flatPlanePolynomial s u v
        (fun i => c i * (flatFrequency (v i) * flatFrequency (u i))) x y := by
  simp_rw [flatPlanePolynomial_deriv_y, flatPlanePolynomial_deriv_x]
  simp only [flatPlanePolynomial, mul_assoc]

/-- Finite real-frequency wave combinations satisfy the differential
equation with their exact mode coefficients. Integer frequencies descend
to the actual quotient torus in the separate quotient-basis bridge. -/
theorem flatTorusLaplacian_polynomial (a b : ℝ) (s : Finset ι) (u v : ι → ℝ)
    (c : ι → ℂ) (x y : ℝ) :
    flatTorusLaplacian a b (flatPlanePolynomial s u v c) x y =
      flatPlanePolynomial s u v
        (fun i => c i * (flatTorusEigenvalue a b (u i) (v i) : ℂ)) x y := by
  calc
    _ = ∑ i ∈ s, c i * flatTorusLaplacian a b (flatPlaneWave (u i) (v i)) x y := by
      unfold flatTorusLaplacian
      rw [flatPlanePolynomial_deriv_xx, flatPlanePolynomial_deriv_xy,
        flatPlanePolynomial_deriv_yy]
      simp_rw [flatPlaneWave_deriv_xx, flatPlaneWave_deriv_xy, flatPlaneWave_deriv_yy]
      simp only [flatPlanePolynomial, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp_rw [flatTorusLaplacian_planeWave]
      simp only [flatPlanePolynomial, mul_assoc]

end ArithCoh.Jorgenson.ForwardFlatTorus
