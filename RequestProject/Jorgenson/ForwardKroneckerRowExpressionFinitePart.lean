module

public import RequestProject.Jorgenson.ForwardKroneckerZetaPoleGamma
public import RequestProject.Jorgenson.ForwardKroneckerActualRemainderEta
public import RequestProject.Jorgenson.ForwardKroneckerRowContinuity
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

/-!
# The full REAL Kronecker row expression has its actual finite part

Define the explicitly constructed analytic row expression:
  B(s) = 2*zeta_R(2s)
       + (2*sqrt(pi)*Gamma(s-1/2)/Gamma(s))*zeta_R(2s-1)
       + 2*sum_{m>=1} R_m(s).
Here R_m(s) is the *actual* sum-minus-continuum-integral residual,
not a free field of an interface or an asserted limit.

The two nontrivial limits are independently derived:
* the actual zeta/Gamma Laurent coefficient at s=1;
* the actual residual series, continuous through s=1 and evaluated
  from the genuine eta(i) q-product.

Thus the pole-subtracted B(s) has finite part
  2*pi*EulerGamma-2*pi*log 2-4*pi*log|eta(i)|.

IMPORTANT: The remaining mathematical producer is the identity
E_square(s)=B(s) on Re(s)>1 for the ORIGINAL square Epstein lattice
Dirichlet series. This file does NOT assert that identity by definition
or supply it as a structure field. It evaluates the constructed row
expression, not yet the original spectral determinant.

Uncompiled Lean source only. No Lean, Lake, or CI run.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardKronecker

/-- A genuine explicit analytic expression built from the original
real rows, actual Mathlib Riemann zeta and actual Gamma quotient. -/
def squareKroneckerRowExpression (s : ℝ) : ℂ :=
  2 * riemannZeta ((2 * s : ℝ) : ℂ) +
    originalKroneckerZetaPoleTerm s +
      (actualSquareKroneckerRemainder s : ℂ)

/-- At s=1 the UNPOLED outer term has its standard nonzero special
value, derived from the actual zeta function's analyticity at 2. -/
theorem square_zeta_two_argument_tendsto :
    Tendsto
      (fun s : ℝ => riemannZeta ((2 * s : ℝ) : ℂ))
      (𝓝[>] (1 : ℝ))
      (𝓝 ((Real.pi : ℂ) ^ 2 / 6)) := by
  have hc : Tendsto (fun s : ℝ => ((2 * s : ℝ) : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (2 : ℂ)) := by
    have h : ContinuousAt (fun s : ℝ => ((2 * s : ℝ) : ℂ)) 1 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hz := (differentiableAt_riemannZeta
    (by norm_num : (2 : ℂ) ≠ 1)).continuousAt.tendsto.comp hc
  simpa only [riemannZeta_two] using hz

/-- The square row expression's Laurent constant, evaluated from the
genuine Gamma, Riemann-zeta, infinite residual rows and Dedekind eta.
No assumed Kronecker constant or unconditional Epstein identification. -/
theorem squareKroneckerRowExpression_finitePart :
    Tendsto
      (fun s : ℝ => squareKroneckerRowExpression s -
        (Real.pi : ℂ) / ((s : ℂ) - 1))
      (𝓝[>] (1 : ℝ))
      (𝓝 (((2 * Real.pi * Real.eulerMascheroniConstant -
        2 * Real.pi * Real.log 2 -
        4 * Real.pi * Real.log ‖ModularForm.eta Complex.I‖ : ℝ) : ℂ))) := by
  have hζ := square_zeta_two_argument_tendsto
  have hP := originalKroneckerZetaPoleTerm_finitePart
  have hR : Tendsto (fun s : ℝ => (actualSquareKroneckerRemainder s : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (actualSquareKroneckerRemainder 1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
    (actualSquareKroneckerRemainder_tendsto_one.mono_left
      (nhdsWithin_mono _ (fun x (hx : (1 : ℝ) < x) =>
        (show (3 : ℝ) / 4 ≤ x by linarith))))
  have htotal := (((tendsto_const_nhds (x := (2 : ℂ))).mul hζ).add hP).add hR
  have heq (s : ℝ) :
      squareKroneckerRowExpression s -
        (Real.pi : ℂ) / ((s : ℂ) - 1) =
        2 * riemannZeta ((2 * s : ℝ) : ℂ) +
          (originalKroneckerZetaPoleTerm s -
            (Real.pi : ℂ) / ((s : ℂ) - 1)) +
            (actualSquareKroneckerRemainder s : ℂ) := by
    unfold squareKroneckerRowExpression
    ring
  simp_rw [heq]
  convert htotal using 2
  rw [actualSquareKroneckerRemainder_one_eq_eta]
  push_cast
  ring

end ArithCoh.Jorgenson.ForwardKronecker
