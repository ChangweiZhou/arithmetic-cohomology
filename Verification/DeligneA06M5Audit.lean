import RequestProject.Deligne.ComplexFibreKaehlerTraceChart

/-! Axiom audit for A06 M5: FRR's statement from `omegaAdj ≅ Ω_{X_σ/ℂ}`, a ring chart of
`X_σ`, and the Kähler trace chart (pure algebra on the chart rings). -/

open ArithCoh.Deligne.A06

#print axioms isoRSec
#print axioms isoRSec_sres
#print axioms affineKaehlerRSec
#print axioms affineKaehlerRSec_sres
#print axioms kaehler_addHom_ext
#print axioms SchemeP1Chart.aff01
#print axioms KaehlerTraceChart.toTraceDualChart
#print axioms arakelovAlgebraicSerreDualityRank_of_kaehlerTraceChart
