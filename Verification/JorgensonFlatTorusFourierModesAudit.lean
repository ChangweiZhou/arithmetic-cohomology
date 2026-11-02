import RequestProject.Jorgenson.ForwardFlatTorusFourierModes

open ArithCoh.Jorgenson.ForwardFlatTorus

#check hasDerivAt_flatPlaneWave_x
#check hasDerivAt_flatPlaneWave_y
#check flatPlaneWave_deriv_x
#check flatPlaneWave_deriv_y
#check flatPlaneWave_deriv_xx
#check flatPlaneWave_deriv_yy
#check flatPlaneWave_deriv_xy
#check flatPlaneWave_add_one_x
#check flatPlaneWave_add_one_y
#check flatPlaneWave_periodic_x
#check flatPlaneWave_periodic_y
#check flatTorusLaplacian_planeWave
#check flatTorusEigenvalue_pos
#print axioms hasDerivAt_flatPlaneWave_x
#print axioms hasDerivAt_flatPlaneWave_y
#print axioms flatPlaneWave_deriv_x
#print axioms flatPlaneWave_deriv_y
#print axioms flatPlaneWave_deriv_xx
#print axioms flatPlaneWave_deriv_yy
#print axioms flatPlaneWave_deriv_xy
#print axioms flatPlaneWave_add_one_x
#print axioms flatPlaneWave_add_one_y
#print axioms flatPlaneWave_periodic_x
#print axioms flatPlaneWave_periodic_y
#print axioms flatTorusLaplacian_planeWave
#print axioms flatTorusEigenvalue_pos

example (a b x y : ℝ) : flatTorusLaplacian a b (flatPlaneWave 0 0) x y = 0 := by
  rw [flatTorusLaplacian_planeWave]
  simp [flatTorusEigenvalue]

example (x y : ℝ) : flatTorusLaplacian 0 1 (flatPlaneWave 1 0) x y =
    ((4 * Real.pi ^ 2 : ℝ) : ℂ) * flatPlaneWave 1 0 x y := by
  rw [flatTorusLaplacian_planeWave]
  norm_num [flatTorusEigenvalue]
