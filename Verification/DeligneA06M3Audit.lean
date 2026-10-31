import RequestProject.Deligne.SchemeP1Chart
import RequestProject.Deligne.ComplexFibreOmegaChart

/-! Axiom audit for A06 M3: `P1Cover` and chart sections from two affine charts of a scheme over
a field, and FRR's statement from a ring chart of `X_σ` plus the dualizing input. -/

open ArithCoh.Deligne.A06

#print axioms frameLin
#print axioms SchemeP1Chart.hloc0
#print axioms SchemeP1Chart.hloc1
#print axioms SchemeP1Chart.inj0
#print axioms SchemeP1Chart.inj1
#print axioms SchemeP1Chart.cover
#print axioms SchemeP1Chart.frameSections
#print axioms ComplexFibreOmegaChart.toChartModel
#print axioms arakelovAlgebraicSerreDualityRank_of_omegaChart
