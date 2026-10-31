import RequestProject.Deligne.TwoChartHR
import RequestProject.Deligne.ComplexFibreChartModel

/-! Axiom audit for A06 M2: the `R`-linear two-chart comparison `HR = Čech`, local frames of `𝒪`
on `X_σ`, and FRR's `ArakelovAlgebraicSerreDualityRank` from a section-level chart model. -/

open ArithCoh.Deligne.A06

#print axioms twoChartHR1
#print axioms twoChartHR0
#print axioms ChartSections.cokerEquiv
#print axioms ChartSections.kerEquiv
#print axioms hr1Equiv
#print axioms hr0Equiv
#print axioms moduleTrivialOn_ofIso
#print axioms complexUnitFrame
#print axioms ComplexFibreChartModel.toP1CoverModel
#print axioms arakelovAlgebraicSerreDualityRank_of_chartModel
