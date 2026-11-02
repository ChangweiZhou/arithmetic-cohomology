import RequestProject.Jorgenson.ForwardFlatTorusFourierFubini

#print axioms ArithCoh.Jorgenson.ForwardFlatTorus.flatTorus_fourierCoeff_iterated0
#print axioms ArithCoh.Jorgenson.ForwardFlatTorus.flatTorus_fourierCoeff_iterated1

open ArithCoh.Jorgenson.ForwardFlatTorus
open MeasureTheory
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

example (f : C(UnitAddTorus (Fin 2), ℂ)) :
    UnitAddTorus.mFourierCoeff f (0 : Fin 2 → ℤ) =
      ∫ y : UnitAddCircle, fourier (-(0 : ℤ)) y * fourierCoeff (flatTorusSlice0 f y) 0 :=
  flatTorus_fourierCoeff_iterated0 f 0
