module

public import RequestProject.Jorgenson.ForwardSquareEpsteinSpectralDirichletBridge
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# The genuine square Epstein first Kronecker limit (real s↓1)

The starting E(s) is the independently constructed original ℤ²
quadratic-form series; it has been proved summable for s>1 and
identified with the original closed-torus positive spectral index
with the exact 4*pi² multiplier.

The source-level original lattice-to-row identity permits transferring
the finite part already derived from the actual real row,
Riemann-zeta pole, Gamma derivative and Dedekind eta(i) q-product.

No epsilon, eta constant or desired Laurent value is an assumption.
The result remains an UNCOMPILED proof candidate and is explicitly
not a claim of Lean kernel certification.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardSquareEpstein

open ArithCoh.Jorgenson.ForwardKronecker

/-- Actual Epstein zeta **first Kronecker limit** with the expected
paper-compatible square normalization. The proof's only input is
the already constructed original lattice and original row producers. -/
theorem originalSquareEpstein_firstKroneckerLimit :
    Tendsto
      (fun s : ℝ =>
        (originalSquareEpsteinSeries s : ℂ) -
          (Real.pi : ℂ) / ((s : ℂ) - 1))
      (𝓝[>] (1 : ℝ))
      (𝓝 (((2 * Real.pi * Real.eulerMascheroniConstant -
        2 * Real.pi * Real.log 2 -
        4 * Real.pi * Real.log ‖ModularForm.eta Complex.I‖ : ℝ) : ℂ))) := by
  have hb := squareKroneckerRowExpression_finitePart
  have heq :
      (fun s : ℝ =>
        (originalSquareEpsteinSeries s : ℂ) -
          (Real.pi : ℂ) / ((s : ℂ) - 1)) =ᶠ[𝓝[>] (1 : ℝ)]
      (fun s : ℝ => squareKroneckerRowExpression s -
        (Real.pi : ℂ) / ((s : ℂ) - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [originalSquareEpsteinSeries_eq_rowExpression s hs]
  exact hb.congr' heq.symm

end ArithCoh.Jorgenson.ForwardSquareEpstein
