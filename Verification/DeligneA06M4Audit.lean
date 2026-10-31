import RequestProject.Deligne.TraceDualHom
import RequestProject.Deligne.ComplexFibreDualChart
import RequestProject.Deligne.ComplexFibreTraceDualChart

/-! Axiom audit for A06 M4: FRR's statement from a ring chart of `X_σ` and
`π_* omegaAdj ≅ Hom(π_* 𝒪, ω_{ℙ¹})` (dual side of `sD`, or trace functionals), with no
triviality of `omegaAdj` on the charts. -/

open ArithCoh.Deligne.A06

#print axioms TDH.ev01
#print axioms TDH.res0
#print axioms TDH.res1
#print axioms TDH.ev01_res0
#print axioms TDH.ev01_res1
#print axioms TDH.res0_eq
#print axioms TDH.res1_eq
#print axioms SchemeP1Chart.unitSections
#print axioms SchemeP1Chart.hr1UnitEquiv
#print axioms ComplexFibreDualChart.toSerreModel
#print axioms arakelovAlgebraicSerreDualityRank_of_dualChart
#print axioms p1Cover_bm'_one
#print axioms ComplexFibreTraceDualChart.toDualChart
#print axioms arakelovAlgebraicSerreDualityRank_of_traceDualChart
