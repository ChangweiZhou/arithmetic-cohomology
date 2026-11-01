module

public import RequestProject.Jorgenson.Degeneration.ComplexDiskPrimitive
public import RequestProject.Jorgenson.Degeneration.FayCoefficientFunctions

/-! # Quantitative primitives of the sewn regular tails

Anchored primitives of the actual reconstructed holomorphic functions satisfy
uniform interior bounds and the same first-order sewing error as their tails.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Fay

open Plumbing

def coefficientPrimitive (a : CoeffSpace) (j : Fin 2) : ℂ → ℂ :=
  diskPrimitive (coefficientFunction a j) (coefficientFunction_holomorphic a j)

@[simp] theorem coefficientPrimitive_zero (a : CoeffSpace) (j : Fin 2) :
    coefficientPrimitive a j 0 = 0 := diskPrimitive_zero _ _

theorem coefficientPrimitive_norm (a : CoeffSpace) (j : Fin 2) {r : ℝ} (hr : r < 1)
    {z : ℂ} (hz : ‖z‖ ≤ r) : ‖coefficientPrimitive a j z‖ ≤ (‖a‖ / (1 - r)) * ‖z‖ := by
  apply diskPrimitive_norm _ _ hr _ hz
  intro w hw
  apply (coefficientFunction_norm a j (hw.trans_lt hr)).trans
  exact div_le_div_of_nonneg_left (norm_nonneg a) (by linarith) (by linarith)

theorem sewnPrimitive_error (K : KernelColumns) (a₀ : CoeffSpace) (τ : ℂ) (j : Fin 2)
    {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖coefficientPrimitive (K.solvedCoefficients a₀ τ) j z - coefficientPrimitive a₀ j z‖ ≤
      ((8 * K.C * ‖τ‖ * ‖a₀‖) / (1 - r)) * ‖z‖ := by
  apply diskPrimitive_difference_bound _ _ _ _ hr _ hz
  intro w hw
  exact sewnFunction_uniform_error K a₀ τ j hr hw

/-- The primitive at the moving small endpoint is first order in τ,
uniformly for all bounded coefficient solutions. -/
theorem coefficientPrimitive_small_endpoint (a : CoeffSpace) (j : Fin 2) (τ : ℂ)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hτ : ‖τ‖ ≤ r ^ 2) :
    ‖coefficientPrimitive a j (τ / (r : ℂ))‖ ≤ (‖a‖ / (1 - r)) * (‖τ‖ / r) := by
  have he : ‖τ / (r : ℂ)‖ = ‖τ‖ / r := by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hz : ‖τ / (r : ℂ)‖ ≤ r := by
    rw [he]
    apply (div_le_iff₀ hr).mpr
    simpa only [pow_two] using hτ
  simpa only [he] using coefficientPrimitive_norm a j hr1 hz

end ArithCoh.Jorgenson.Degeneration.Fay
