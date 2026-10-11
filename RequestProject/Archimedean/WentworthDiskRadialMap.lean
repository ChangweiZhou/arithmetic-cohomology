module

public import RequestProject.Archimedean.WentworthDiskFieldSeries
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option autoImplicit false

/-! Uniformly convergent genuine circle Fourier series are identified pointwise
with the actual harmonic field on every strictly interior concentric circle. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCircle
open MeasureTheory
attribute [-simp] coeff_eq_integral

def radialModeMap (f : H) (q : ℝ) (n : ℤ) : C(Angle, ℂ) :=
  (coeff f n * (((q ^ n.natAbs : ℝ) : ℂ))) • fourier n

theorem summable_geometric_natAbs (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => q ^ n.natAbs) := by
  have hn : Summable (fun n : ℕ => q ^ n) :=
    summable_geometric_of_abs_lt_one (by simpa only [abs_of_nonneg hq0] using hq1)
  apply Summable.of_nat_of_neg
  · simpa only [Int.natAbs_natCast] using hn
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hn

/-- Uniform convergence follows from the actual L² coefficient bound and the
strictly interior geometric factor; no smooth boundary data are assumed. -/
theorem summable_radialModeMap (f : H) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (radialModeMap f q) := by
  have hs := (summable_geometric_natAbs q hq0 hq1).mul_left ‖f‖
  apply hs.of_norm_bounded
  intro n
  simpa only [radialModeMap, norm_smul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq0 n.natAbs), fourier_norm, mul_one] using
    mul_le_mul_of_nonneg_right (coeff_norm_le f n) (pow_nonneg hq0 n.natAbs)

/-- A continuous circle function obtained by uniformly convergent signed modes. -/
def radialBoundaryMap (f : H) (q : ℝ) : C(Angle, ℂ) := ∑' n : ℤ, radialModeMap f q n

/-- This continuous function is the restriction of the literal constructed
harmonic field, at the original physical radius r inside the disk of radius ε. -/
theorem radialBoundaryMap_eq_field (f : H) (ε : ℝ) (hε : 0 < ε)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < ε) (θ : Angle) :
    radialBoundaryMap f (r / ε) θ = diskFourierField f ε ((r : ℂ) * fourier 1 θ) := by
  have hq0 : 0 ≤ r / ε := div_nonneg hr0 hε.le
  have hq1 : r / ε < 1 := (div_lt_one hε).mpr hr1
  have hs := (ContinuousMap.evalCLM ℂ θ).hasSum (summable_radialModeMap f (r / ε) hq0 hq1).hasSum
  have hz : ‖(r : ℂ) * fourier 1 θ‖ < ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      norm_fourier_one, mul_one]
    exact hr1
  change HasSum _ (radialBoundaryMap f (r / ε) θ) at hs
  apply hs.unique
  convert diskFourierField_hasSum f ε hε _ hz using 1
  funext n
  change (coeff f n * ((((r / ε) ^ n.natAbs : ℝ) : ℂ))) * fourier n θ =
    coeff f n * diskMode n ε ((r : ℂ) * fourier 1 θ)
  rw [diskMode_polar, Complex.real_smul]
  ring

end ArithCoh.Archimedean.WentworthCircle
end
