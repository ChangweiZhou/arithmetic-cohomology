import RequestProject.Jorgenson.ForwardFlatTorusDifferentialPolynomial

open ArithCoh.Jorgenson.ForwardFlatTorus

#check flatTorusRealLift_spec
#check flatTorusPullback_realLift
#check flatTorusPolynomial_pullback
#check flatTorusDifferentialValue_polynomial
#check flatTorusDifferentialPolynomial
#check flatTorusDifferentialPolynomial_eq
#print axioms flatTorusRealLift_spec
#print axioms flatTorusPullback_realLift
#print axioms flatTorusPolynomial_pullback
#print axioms flatTorusDifferentialValue_polynomial
#print axioms flatTorusDifferentialPolynomial
#print axioms flatTorusDifferentialPolynomial_eq

example (a b : ℝ) (z : UnitAddTorus (Fin 2)) :
    flatTorusDifferentialValue a b (flatTorusPolynomial ∅ (fun _ => 0)) z = 0 := by
  rw [flatTorusDifferentialValue_polynomial]
  simp [flatTorusPolynomial]

example (a b : ℝ) (k : Fin 2 → ℤ) (z : UnitAddTorus (Fin 2)) :
    flatTorusDifferentialValue a b (UnitAddTorus.mFourier k) z =
      (flatTorusEigenvalue a b (k 0) (k 1) : ℂ) * UnitAddTorus.mFourier k z := by
  unfold flatTorusDifferentialValue
  rw [flatTorusFourier_laplacian, flatTorusPullback_realLift]
