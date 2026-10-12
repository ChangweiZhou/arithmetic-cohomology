module

public import Mathlib.Analysis.Fourier.AddCircle

set_option autoImplicit false

/-!
# The actual two-sided circle boundary space for Wentworth §3

The angular coordinate has period `2 * π`, so `fourier n θ = exp (I * n * θ)`.
`H` uses probability Haar measure `dθ/(2π)`, not arc length. The explicit
measure identity below records the factor `2π`; at radius ε, arc length is
`ε dθ`. Frequencies range over all of ℤ and scalars are ℂ.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open MeasureTheory
open scoped ENNReal Real

instance anglePeriodPositive : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

abbrev Angle := AddCircle (2 * Real.pi)
abbrev H := Lp ℂ 2 (AddCircle.haarAddCircle : Measure Angle)
abbrev Coeff := lp (fun _ : ℤ => ℂ) 2

/-- The genuine circle Fourier transform, with both orientations. -/
def transform : H ≃ₗᵢ[ℂ] Coeff := fourierBasis.repr

/-- An element of the actual L² boundary space, represented by `exp (I*n*θ)`. -/
def mode (n : ℤ) : H := fourierBasis n

def coeff (f : H) (n : ℤ) : ℂ := transform f n

@[simp] theorem coeff_eq_integral (f : H) (n : ℤ) :
    coeff f n = fourierCoeff f n := fourierBasis_repr f n

theorem mode_ae (n : ℤ) :
    (mode n : Angle → ℂ) =ᵐ[AddCircle.haarAddCircle] fourier n := by
  simpa only [mode, coe_fourierBasis] using
    (coeFn_fourierLp (T := 2 * Real.pi) 2 n)

/-- This normalization is essential for the paper's determinant/length factor. -/
theorem angular_volume_eq :
    (volume : Measure Angle) = ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle :=
  AddCircle.volume_eq_smul_haarAddCircle

/-- Arc length on the radius-ε circle in the angular parametrization. -/
def arcLength (ε : ℝ) : Measure Angle := ENNReal.ofReal ε • volume

theorem arcLength_eq (ε : ℝ) (hε : 0 ≤ ε) :
    arcLength ε = ENNReal.ofReal (2 * Real.pi * ε) • AddCircle.haarAddCircle := by
  rw [arcLength, angular_volume_eq, smul_smul, ← ENNReal.ofReal_mul hε]
  congr 2
  ring

@[simp] theorem transform_mode (n : ℤ) :
    transform (mode n) = lp.single 2 n 1 := HilbertBasis.repr_self fourierBasis n

@[simp] theorem coeff_mode (m n : ℤ) :
    coeff (mode m) n = if m = n then 1 else 0 := by
  simp only [coeff, transform_mode, lp.single_apply, Pi.single_apply, eq_comm]

@[simp] theorem coeff_add (f g : H) (n : ℤ) : coeff (f + g) n = coeff f n + coeff g n := by
  simp only [coeff, map_add, lp.coeFn_add, Pi.add_apply]

@[simp] theorem coeff_smul (c : ℂ) (f : H) (n : ℤ) : coeff (c • f) n = c * coeff f n := by
  simp only [coeff, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

@[simp] theorem coeff_zero (n : ℤ) : coeff (0 : H) n = 0 := by simp [coeff]

theorem coeff_ext {f g : H} (h : ∀ n, coeff f n = coeff g n) : f = g :=
  transform.injective (lp.ext (funext h))

/-- Parseval in the Hilbert norm, including both signs and the zero mode. -/
theorem norm_sq_eq (f : H) : ‖f‖ ^ 2 = ∑' n : ℤ, ‖coeff f n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ENNReal))
    (by norm_num : 0 < (2 : ENNReal).toReal) (transform f)
  simpa [coeff, Real.rpow_natCast] using h

/-- The coefficient map is continuous on genuine boundary L². -/
theorem continuous_coeff (n : ℤ) : Continuous (fun f : H => coeff f n) :=
  (continuous_apply n).comp
    (lp.uniformContinuous_coe.continuous.comp transform.continuous)

end ArithCoh.Archimedean.WentworthCircle

end
