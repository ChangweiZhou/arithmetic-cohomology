import RequestProject.Jorgenson.ForwardCircleFourierDerivative

open ArithCoh.Jorgenson.ForwardFlatTorus

#check unitCircle_fourierCoeff_derivative
#print axioms unitCircle_fourierCoeff_derivative
#check unitCircle_fourierCoeff_secondDerivative
#print axioms unitCircle_fourierCoeff_secondDerivative

example (f g : C(UnitAddCircle, ℂ))
    (hfg : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f (y : UnitAddCircle))
      (g (x : UnitAddCircle)) x) : fourierCoeff g 0 = 0 := by
  simpa using unitCircle_fourierCoeff_derivative f g hfg 0
