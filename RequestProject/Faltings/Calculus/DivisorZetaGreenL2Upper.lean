module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

/-!
# Faltings (1984), pp. 393 and 420–421: Green-product upper L² bound

The original Green function satisfies ∫ log G(P,Q) dμ(P) = 0.
For a nonzero holomorphic section f of an admissible line of fixed
degree d, the *geometric* divisor identity has the form, away from
its finitely many zeros Q_i,

  log ||f(P)|| = c(f) + Σ_i log G(P,Q_i).

A uniform upper bound log G(P,Q) ≤ B on the original compact curve
then implies ||f||²_(L²) ≤ exp(2c(f) + 2dB).

This is the crucial direction NOT furnished by Jensen: combining it
with c(f) = ∫ log||f|| dμ gives an upper bound on the L² norm in
terms of Faltings's logarithmic weight, which is what his p.421
Dirichlet-series majorization requires.

The two statements below prove the finite-zero sum inequality and its
probability-integral consequence. The original-divisor factorization
and uniform boundedness of the actual geometric Green kernel are
independent earlier-section obligations, visible as hypotheses; this
file constructs no fictional Green kernel or sheaf metric.

In particular, this is not an appeal to compactness of a varying
Picard family, nor to a spectral zeta function.
-/

set_option autoImplicit false
@[expose] public noncomputable section
open MeasureTheory
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

/-- Fixed-degree Green-factor estimate, allowing repeated zeros by
indexing them separately. Zero multiplicities are counted by
Fintype.card, as in the original effective divisor of f. -/
theorem greenLogZeroDivisor_upper
    {X Z : Type*} [Fintype Z]
    (logG : X → Z → ℝ) (c B : ℝ)
    (hUpper : ∀ x z, logG x z ≤ B) (x : X) :
    c + (∑ z : Z, logG x z) ≤
      c + (Fintype.card Z : ℝ) * B := by
  have hSum :
      (∑ z : Z, logG x z) ≤ ∑ _z : Z, B :=
    Finset.sum_le_sum (fun z _ => hUpper x z)
  calc
    c + (∑ z : Z, logG x z) ≤ c + ∑ _z : Z, B :=
      by simpa [add_comm] using add_le_add_left hSum c
    _ = c + (Fintype.card Z : ℝ) * B := by
      simp [nsmul_eq_mul]

/-- The original Green product factorization bounds the square-L² norm
from ABOVE by the logarithmic constant c(f). The hypothesis hFactor is
exactly the geometric section/divisor metric identity, required only
μ-a.e. (so section zeros themselves pose no logarithm problem).

This integral inequality is independent of Jensen and has the right
sign for controlling the Dirichlet series in §8. -/
theorem greenProduct_L2sq_le_logConstant
    {X Z : Type*} [MeasurableSpace X] [Fintype Z]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (logG : X → Z → ℝ) (c B : ℝ)
    (hUpper : ∀ x z, logG x z ≤ B)
    (normSq : X → ℝ)
    (hFactor : ∀ᵐ x ∂μ, normSq x =
      Real.exp (2 * (c + (∑ z : Z, logG x z))))
    (hIntegrable : Integrable normSq μ) :
    (∫ x, normSq x ∂μ) ≤
      Real.exp (2 * (c + (Fintype.card Z : ℝ) * B)) := by
  have hBound : ∀ᵐ x ∂μ, normSq x ≤
      Real.exp (2 * (c + (Fintype.card Z : ℝ) * B)) := by
    filter_upwards [hFactor] with x hx
    rw [hx]
    apply Real.exp_le_exp.mpr
    have h := greenLogZeroDivisor_upper logG c B hUpper x
    linarith
  have hConstInt : Integrable
      (fun _ : X => Real.exp (2 * (c + (Fintype.card Z : ℝ) * B))) μ :=
    integrable_const _
  calc
    (∫ x, normSq x ∂μ) ≤
        ∫ _x : X, Real.exp (2 * (c + (Fintype.card Z : ℝ) * B)) ∂μ :=
      integral_mono_ae hIntegrable hConstInt hBound
    _ = Real.exp (2 * (c + (Fintype.card Z : ℝ) * B)) := by
      simp

end ArithCoh.Faltings.Calculus
