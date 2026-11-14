module

public import RequestProject.Jorgenson.ForwardOriginalEllipticResidualLambertCore
public import RequestProject.Jorgenson.ForwardOriginalEllipticComplexLambertEtaCore
public import RequestProject.Jorgenson.ForwardOriginalIntegerRowTanneryCore
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! Original two-sided spectral remainder at exponent one and its all-period eta limit.
Validation status is recorded in the separate source-bound verification receipt.
The exact outer factor two, continuum subtraction, and minus pi squared over three are retained.
No spectral finite-part, analytic continuation, or determinant conclusion is assumed or asserted. -/

@[expose] public noncomputable section

open Complex Filter
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker

/-- Summability of the actual original shifted m-row correction
is a consequence of the COMPLEX nome geometric majorant, not a
generalized square-lattice monotonicity assumption. -/
theorem originalEllipticRowResidual_summable
    (a b : ℝ) (hb : 0 < b) :
    Summable (originalEllipticRowResidual a b) := by
  let q := originalEllipticNome a b
  have hl : Summable (fun n : ℕ =>
      (q ^ (n + 1) / (1 - q ^ (n + 1))) /
        (((n + 1 : ℕ) : ℂ))) :=
    elliptic_lambert_summable q
      (originalEllipticNome_norm_lt_one a b hb)
  have hreal : Summable (fun n : ℕ =>
      ((q ^ (n + 1) / (1 - q ^ (n + 1))) /
        (((n + 1 : ℕ) : ℂ))).re) :=
    Complex.reCLM.summable hl
  have hscaled := hreal.mul_left (2 * Real.pi / b)
  convert hscaled using 1
  ext n
  exact originalEllipticRowResidual_eq_lambert a b hb n

/-- The actual ORIGINAL shifted Fourier row correction, summed
over both signs of the transverse frequency, has the exact eta
normalization including the otherwise easy-to-lose -pi^2/3. -/
theorem originalEllipticTwoSidedRowResidual_eq_eta
    (a b : ℝ) (hb : 0 < b) :
    2 * (∑' n : ℕ, originalEllipticRowResidual a b n) =
      -(4 * Real.pi / b) *
          Real.log ‖ModularForm.eta (originalEllipticTau a b)‖ -
        Real.pi ^ 2 / 3 := by
  have hrow :
      (∑' n : ℕ, originalEllipticRowResidual a b n) =
        (2 * Real.pi / b) *
          (∑' n : ℕ,
            ((originalEllipticNome a b ^ (n + 1) /
                (1 - originalEllipticNome a b ^ (n + 1))) /
              (((n + 1 : ℕ) : ℂ))).re) := by
    calc
      _ = ∑' n : ℕ, (2 * Real.pi / b) *
          ((originalEllipticNome a b ^ (n + 1) /
              (1 - originalEllipticNome a b ^ (n + 1))) /
            (((n + 1 : ℕ) : ℂ))).re := by
              apply tsum_congr
              intro n
              exact originalEllipticRowResidual_eq_lambert a b hb n
      _ = _ := tsum_mul_left
  rw [hrow,originalElliptic_lambert_real_eq_eta a b hb]
  have hb0 : b ≠ 0 := hb.ne'
  field_simp [hb0] <;> ring

/-- The original b>0 integer-indexed Fourier row remainder at one,
not a separately defined q-series, has the exact Dedekind eta value. -/
theorem originalIntegerSpectralRemainder_one_eq_eta
    (a b : ℝ) (hb : 0 < b) :
    originalIntegerSpectralRemainder a b 1 =
      -(4 * Real.pi / b) *
        Real.log ‖ModularForm.eta (originalEllipticTau a b)‖ -
        Real.pi ^ 2 / 3 := by
  calc
    originalIntegerSpectralRemainder a b 1 =
        2 * (∑' m : ℕ, originalEllipticRowResidual a b m) := by
          unfold originalIntegerSpectralRemainder
          congr 1
          apply tsum_congr
          intro m
          exact originalIntegerSpectralRowResidual_one_eq_ellipticRow
            a b hb m
    _ = _ := originalEllipticTwoSidedRowResidual_eq_eta a b hb

/-- MAIN all-period original row endpoint:
the full genuine Z×(positive-m) Fourier remainder converges
at s=1 to the exact eta constant, for ANY a and b>0.
Neither the exponent-1 row nor the limit is postulated. -/
theorem originalIntegerSpectralRemainder_tendsto_eta
    (a b : ℝ) (hb : 0 < b) :
    Tendsto (originalIntegerSpectralRemainder a b)
      (𝓝 (1 : ℝ))
      (𝓝 (-(4 * Real.pi / b) *
        Real.log ‖ModularForm.eta (originalEllipticTau a b)‖ -
        Real.pi ^ 2 / 3)) := by
  rw [← originalIntegerSpectralRemainder_one_eq_eta a b hb]
  exact originalIntegerSpectralRemainder_tendsto_one_all a b hb

end ArithCoh.Jorgenson.ForwardElliptic
