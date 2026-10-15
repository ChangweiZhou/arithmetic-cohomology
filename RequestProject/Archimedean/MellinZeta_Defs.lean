module

public import RequestProject.Archimedean.HeatTraceExpansion
public import Mathlib.Analysis.MellinTransform

/-!
# Mellin/zeta — definitions

The spectral zeta series, the heat-trace-minus-kernel-dimension function,
and its Mellin transform (Mathlib's `mellin`). The zeta–Mellin identity,
the analytic continuation, and the actual Quillen metric are PROVED in
the companion files from the heat-expansion data.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace ArithCoh.Archimedean

section MellinDefs

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {emb : V →L[ℝ] L} {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- The spectral zeta Dirichlet series `ζ(s) = Σ_{n≥0} λ_{n+1}^{-s}`
(positive eigenvalues only; converges for `Re s > 1` by
`spectral_zeta_summable`). -/
def spectralZetaSeries (D : VariationalEigenData emb B) (s : ℂ) : ℂ :=
  ∑' n, ((D.eigval (n + 1) : ℂ) ^ (-s))

/-- `θ(t) − h`: heat trace minus kernel dimension, as a `ℂ`-valued
function of `t`. Equals `Σ_n e^{-tλ_n}` by `HeatTraceData.theta_eq_tsum`. -/
def thetaSubH {D : VariationalEigenData emb B} (H : HeatTraceData D) : ℝ → ℂ :=
  fun t => ((H.theta t - (H.kerDim : ℝ) : ℝ) : ℂ)

/-- The Mellin transform of `θ − h`. -/
def mellinThetaSubH {D : VariationalEigenData emb B} (H : HeatTraceData D) (s : ℂ) : ℂ :=
  mellin (thetaSubH H) s

/-- Packaging for the continuation: eigenvalue data, Weyl bound, heat
data, and the Minakshisundaram–Pleijel kernel data over `(α, μ)`. -/
structure MellinZetaData (D : VariationalEigenData emb B) (W : WeylLowerBound D)
    (H : HeatTraceData D) (α : Type*) [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (K : HeatKernelMPData D H α μ) where

end MellinDefs

end ArithCoh.Archimedean
