import RequestProject.Jorgenson.ForwardFlatTorusTrigPolynomial

open ArithCoh.Jorgenson.ForwardFlatTorus

#check hasDerivAt_flatPlanePolynomial_x
#check hasDerivAt_flatPlanePolynomial_y
#check flatPlanePolynomial_deriv_x
#check flatPlanePolynomial_deriv_y
#check flatPlanePolynomial_deriv_xx
#check flatPlanePolynomial_deriv_yy
#check flatPlanePolynomial_deriv_xy
#check flatTorusLaplacian_polynomial
#print axioms hasDerivAt_flatPlanePolynomial_x
#print axioms hasDerivAt_flatPlanePolynomial_y
#print axioms flatPlanePolynomial_deriv_x
#print axioms flatPlanePolynomial_deriv_y
#print axioms flatPlanePolynomial_deriv_xx
#print axioms flatPlanePolynomial_deriv_yy
#print axioms flatPlanePolynomial_deriv_xy
#print axioms flatTorusLaplacian_polynomial

example (a b x y : ℝ) (u v : ℕ → ℝ) (c : ℕ → ℂ) :
    flatTorusLaplacian a b (flatPlanePolynomial ∅ u v c) x y = 0 := by
  rw [flatTorusLaplacian_polynomial]
  simp [flatPlanePolynomial]

example (a b u v x y : ℝ) (c : ℂ) :
    flatTorusLaplacian a b
      (flatPlanePolynomial ({0} : Finset ℕ) (fun _ => u) (fun _ => v) (fun _ => c)) x y =
      (c * (flatTorusEigenvalue a b u v : ℂ)) * flatPlaneWave u v x y := by
  rw [flatTorusLaplacian_polynomial]
  simp [flatPlanePolynomial]
