module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Tactic.FinCases

/-! The actual two-dimensional Haar Fourier coefficient as iterated
one-dimensional circle Fourier coefficients. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance flatFourierFubiniMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance flatFourierFubiniProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The first-coordinate slice of an actual continuous quotient function. -/
def flatTorusSlice0 (f : C(UnitAddTorus (Fin 2), ℂ)) (y : UnitAddCircle) :
    C(UnitAddCircle, ℂ) where
  toFun x := f ![x, y]
  continuous_toFun := f.continuous.comp (continuous_pi (by
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const))

/-- The second-coordinate slice of an actual continuous quotient function. -/
def flatTorusSlice1 (f : C(UnitAddTorus (Fin 2), ℂ)) (x : UnitAddCircle) :
    C(UnitAddCircle, ℂ) where
  toFun y := f ![x, y]
  continuous_toFun := f.continuous.comp (continuous_pi (by
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_id))

private theorem continuous_pair_coords :
    Continuous (fun p : UnitAddCircle × UnitAddCircle => (![p.1, p.2] : UnitAddTorus (Fin 2))) :=
  continuous_pi (by
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd)

private theorem fourierCoeff_prod_integral (f : C(UnitAddTorus (Fin 2), ℂ))
    (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff f k = ∫ p : UnitAddCircle × UnitAddCircle,
      (fourier (-(k 0)) p.1 * fourier (-(k 1)) p.2) * f ![p.1, p.2] := by
  rw [UnitAddTorus.mFourierCoeff,
    ← (volume_preserving_finTwoArrow UnitAddCircle).symm.integral_comp']
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    Pi.neg_apply, smul_eq_mul] <;> rfl

private theorem fourierCoeff_prod_integrable (f : C(UnitAddTorus (Fin 2), ℂ))
    (k : Fin 2 → ℤ) :
    Integrable (fun p : UnitAddCircle × UnitAddCircle =>
      (fourier (-(k 0)) p.1 * fourier (-(k 1)) p.2) * f ![p.1, p.2]) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (((fourier (-(k 0))).continuous.comp continuous_fst).mul
      ((fourier (-(k 1))).continuous.comp continuous_snd)).mul
      (f.continuous.comp continuous_pair_coords)
  · exact HasCompactSupport.of_compactSpace _

/-- Fubini in the first coordinate for the actual probability-Haar coefficient. -/
theorem flatTorus_fourierCoeff_iterated0 (f : C(UnitAddTorus (Fin 2), ℂ))
    (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff f k = ∫ y : UnitAddCircle,
      fourier (-(k 1)) y * fourierCoeff (flatTorusSlice0 f y) (k 0) := by
  rw [fourierCoeff_prod_integral, Measure.volume_eq_prod]
  rw [integral_prod_symm _ (by
    simpa only [Measure.volume_eq_prod] using fourierCoeff_prod_integrable f k)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [fourierCoeff, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [flatTorusSlice0, ContinuousMap.coe_mk, smul_eq_mul]
  rw [mul_assoc, mul_left_comm]

/-- Fubini in the second coordinate for the actual probability-Haar coefficient. -/
theorem flatTorus_fourierCoeff_iterated1 (f : C(UnitAddTorus (Fin 2), ℂ))
    (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff f k = ∫ x : UnitAddCircle,
      fourier (-(k 0)) x * fourierCoeff (flatTorusSlice1 f x) (k 1) := by
  rw [fourierCoeff_prod_integral, Measure.volume_eq_prod]
  rw [integral_prod _ (by
    simpa only [Measure.volume_eq_prod] using fourierCoeff_prod_integrable f k)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [fourierCoeff, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [flatTorusSlice1, ContinuousMap.coe_mk, smul_eq_mul]
  exact mul_assoc _ _ _

end ArithCoh.Jorgenson.ForwardFlatTorus
