module

public import RequestProject.Jorgenson.ForwardFlatTorusFourierFubini
public import RequestProject.Jorgenson.ForwardCircleFourierDerivative

/-! Actual real partial derivatives on the quotient torus yield the
computed Fourier multipliers, by circle integration by parts and Fubini. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance flatFourierDerivativesMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance flatFourierDerivativesProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem flatTorus_fourierCoeff_partial0 (f g : C(UnitAddTorus (Fin 2), ℂ))
    (hfg : ∀ y : UnitAddCircle, ∀ x : ℝ,
      HasDerivAt (fun z : ℝ => f ![(z : UnitAddCircle), y])
        (g ![(x : UnitAddCircle), y]) x) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff g k =
      (2 * (Real.pi : ℂ) * Complex.I * (k 0 : ℂ)) * UnitAddTorus.mFourierCoeff f k := by
  have hd (y : UnitAddCircle) := unitCircle_fourierCoeff_derivative
    (flatTorusSlice0 f y) (flatTorusSlice0 g y) (hfg y) (k 0)
  rw [flatTorus_fourierCoeff_iterated0, flatTorus_fourierCoeff_iterated0]
  simp_rw [hd]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  ring

theorem flatTorus_fourierCoeff_partial1 (f g : C(UnitAddTorus (Fin 2), ℂ))
    (hfg : ∀ x : UnitAddCircle, ∀ y : ℝ,
      HasDerivAt (fun z : ℝ => f ![x, (z : UnitAddCircle)])
        (g ![x, (y : UnitAddCircle)]) y) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff g k =
      (2 * (Real.pi : ℂ) * Complex.I * (k 1 : ℂ)) * UnitAddTorus.mFourierCoeff f k := by
  have hd (x : UnitAddCircle) := unitCircle_fourierCoeff_derivative
    (flatTorusSlice1 f x) (flatTorusSlice1 g x) (hfg x) (k 1)
  rw [flatTorus_fourierCoeff_iterated1, flatTorus_fourierCoeff_iterated1]
  simp_rw [hd]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

end ArithCoh.Jorgenson.ForwardFlatTorus
