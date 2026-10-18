module

public import RequestProject.Jorgenson.ForwardFlatTorusSmoothGraph

/-! Finite quotient Fourier polynomials have genuine continuous C2
coordinate derivatives. This is the dense smooth-domain producer. -/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

theorem flatTorusPolynomial_hasPartial0 (s : Finset FlatTorusFrequency)
    (c : FlatTorusFrequency → ℂ) :
    FlatTorusHasPartial0 (flatTorusPolynomial s c)
      (flatTorusPolynomial s (fun k => c k * flatFrequency (k 0))) := by
  intro y x
  let v : ℝ := Quotient.out y
  have hy : (v : UnitAddCircle) = y := Quotient.out_eq y
  have h := hasDerivAt_flatPlanePolynomial_x s (fun k => (k 0 : ℝ))
    (fun k => (k 1 : ℝ)) c x v
  simpa only [← flatTorusPolynomial_pullback, flatTorusPullback_eq_vec, hy] using h

theorem flatTorusPolynomial_hasPartial1 (s : Finset FlatTorusFrequency)
    (c : FlatTorusFrequency → ℂ) :
    FlatTorusHasPartial1 (flatTorusPolynomial s c)
      (flatTorusPolynomial s (fun k => c k * flatFrequency (k 1))) := by
  intro x y
  let u : ℝ := Quotient.out x
  have hx : (u : UnitAddCircle) = x := Quotient.out_eq x
  have h := hasDerivAt_flatPlanePolynomial_y s (fun k => (k 0 : ℝ))
    (fun k => (k 1 : ℝ)) c u y
  simpa only [← flatTorusPolynomial_pullback, flatTorusPullback_eq_vec, hx] using h

/-- Actual derivative data, constructed for every finite polynomial. -/
def flatTorusPolynomialC2 (s : Finset FlatTorusFrequency)
    (c : FlatTorusFrequency → ℂ) : FlatTorusC2Derivatives (flatTorusPolynomial s c) where
  dx := flatTorusPolynomial s (fun k => c k * flatFrequency (k 0))
  dy := flatTorusPolynomial s (fun k => c k * flatFrequency (k 1))
  dxx := flatTorusPolynomial s (fun k => (c k * flatFrequency (k 0)) * flatFrequency (k 0))
  dxy := flatTorusPolynomial s (fun k => (c k * flatFrequency (k 1)) * flatFrequency (k 0))
  dyy := flatTorusPolynomial s (fun k => (c k * flatFrequency (k 1)) * flatFrequency (k 1))
  has_dx := flatTorusPolynomial_hasPartial0 s c
  has_dy := flatTorusPolynomial_hasPartial1 s c
  has_dxx := flatTorusPolynomial_hasPartial0 s _
  has_dxy := flatTorusPolynomial_hasPartial0 s _
  has_dyy := flatTorusPolynomial_hasPartial1 s _

/-- The C2 differential value agrees with the already checked literal value. -/
theorem flatTorusPolynomialC2_laplacian (a b : ℝ) (s : Finset FlatTorusFrequency)
    (c : FlatTorusFrequency → ℂ) :
    flatTorusC2Laplacian a b (flatTorusPolynomialC2 s c) =
      flatTorusDifferentialPolynomial a b s c := by
  ext z
  exact (flatTorusC2Laplacian_eq_differentialValue a b (flatTorusPolynomialC2 s c) z).symm

end ArithCoh.Jorgenson.ForwardFlatTorus
