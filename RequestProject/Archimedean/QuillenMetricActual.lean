module

public import RequestProject.Archimedean.QuillenHeatZeta_Lemma6
public import RequestProject.Archimedean.MellinZeta_ContValue
public import RequestProject.Archimedean.WentworthConstants_Defs

/-!
# The actual Quillen metric (assembly)

Unifies the `QuillenHeatZeta*` interfaces:
- Fixes the `WentworthConstants` duplication (Lemma5 vs canonical `Wentworth.*`).
- Corrects the zeta-zero formula to `ζ(0) = a₁ − h` (was `a₂ − h` in Lemma4).
- Defines the ACTUAL Quillen metric with `logT` computed from the
  analytically continued spectral zeta (`zetaCont`), not a formal parameter.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace ArithCoh.Archimedean

section ActualQuillen

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {emb : V →L[ℝ] L} {B : V →L[ℝ] V →L[ℝ] ℝ}
  {D : VariationalEigenData emb B} {H : HeatTraceData D}
  {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- Interface fix: Lemma5's `wc_ag` equals the canonical `Wentworth.deligneAg`.
Both are `(1−g)·a₀` where `a₀` is Deligne's constant from `ζ'(−1)`. -/
theorem wentworth_agreement (C : QuillenHeatZeta_Lemma5.WentworthConstants) :
    C.wc_ag = Wentworth.deligneAg C.zetaPrimeNegOne C.g := by
  simp only [QuillenHeatZeta_Lemma5.WentworthConstants.wc_ag,
    QuillenHeatZeta_Lemma5.WentworthConstants.wc_a0,
    Wentworth.deligneAg, Wentworth.deligneA0]

/-- The analytic torsion from the ACTUAL zeta: `logT = −ζ'(0)/2`. -/
def analyticTorsionActual (K : HeatKernelMPData D H α μ) : ℝ :=
  -deriv (zetaCont K) 0 / 2

/-- The ACTUAL Quillen metric: L² metric twisted by the computed torsion. -/
def quillenMetricActual (K : HeatKernelMPData D H α μ)
    (l2 : QuillenHeatZeta_Lemma6.M5MetrizedLine) :
    QuillenHeatZeta_Lemma6.M5MetrizedLine :=
  QuillenHeatZeta_Lemma6.quillenMetrizedLine l2 (analyticTorsionActual K)

/-- Corrected zeta-zero: `ζ(0) = a₁ − h` (not `a₂ − h`). -/
theorem zeta_zero_corrected (K : HeatKernelMPData D H α μ) :
    zetaCont K 0 = K.mpCoeff 1 - (H.kerDim : ℝ) :=
  zetaCont_zero K

end ActualQuillen

end ArithCoh.Archimedean
