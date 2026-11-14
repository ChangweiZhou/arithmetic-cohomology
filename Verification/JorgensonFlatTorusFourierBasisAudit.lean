import RequestProject.Jorgenson.ForwardFlatTorusFourierBasis

open ArithCoh.Jorgenson.ForwardFlatTorus

#check flatTorusFourier_pullback
#check flatTorusFourier_laplacian
#check flatTorusFourier_complete_eigenmodes
#print axioms flatTorusFourier_pullback
#print axioms flatTorusFourier_laplacian
#print axioms flatTorusFourier_complete_eigenmodes

example (x y : ℝ) :
    flatTorusPullback (UnitAddTorus.mFourier (0 : Fin 2 → ℤ)) x y = 1 := by
  rw [flatTorusFourier_pullback]
  simp [flatPlaneWave]

example (a b x y : ℝ) :
    flatTorusLaplacian a b
      (flatTorusPullback (UnitAddTorus.mFourier (0 : Fin 2 → ℤ))) x y = 0 := by
  rw [flatTorusFourier_laplacian]
  simp [flatTorusEigenvalue]
