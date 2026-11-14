import RequestProject.Jorgenson.ForwardFlatTorusFourierDerivatives
import RequestProject.Jorgenson.ForwardFlatTorusClosedLaplacian

open ArithCoh.Jorgenson.ForwardFlatTorus

#print axioms flatTorus_fourierCoeff_partial0
#print axioms flatTorus_fourierCoeff_partial1

example (f g : C(UnitAddTorus (Fin 2), ℂ))
    (hfg : ∀ y : UnitAddCircle, ∀ x : ℝ,
      HasDerivAt (fun z : ℝ => f ![(z : UnitAddCircle), y])
        (g ![(x : UnitAddCircle), y]) x) :
    UnitAddTorus.mFourierCoeff g (0 : Fin 2 → ℤ) = 0 := by
  simpa using flatTorus_fourierCoeff_partial0 f g hfg 0

#print axioms flatTorusClosedLaplacian_selfAdjoint
