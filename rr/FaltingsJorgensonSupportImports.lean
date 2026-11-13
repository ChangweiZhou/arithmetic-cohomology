import RequestProject.Theta.Support.ThetaModularMain
import RequestProject.Faltings.Support.RRGenusZero
import RequestProject.Faltings.Support.RRAllGenera
import RequestProject.Theta.Support.RiemannDegreeChart

/-!
# Jorgenson-session support deliveries (audit)

Imports the support modules delivered by the Jorgenson session (commits `fba130c5f`,
`d17834dad`, `ab8c72d9a` of `origin/jorgenson/branch`) and the all-genera analytic
Riemann–Roch, and prints the axioms of their main theorems.

Note: `RequestProject.Theta.Support.RiemannLift` (imported via `RiemannDegreeChart`) and our
`RequestProject.Theta.Surface.FaltingsDeltaQStep` both declare
`ArithCoh.Theta.NondegChainMarking.IsAJLiftChain.analyticAt_theta` (ours renamed to `_dq` to avoid the clash).
-/

-- theta norm: independence of the marking (fba130c5f)
#print axioms ArithCoh.Theta.NondegChainMarking.RiemannClassical.change_marking
#print axioms ArithCoh.Theta.NondegChainMarking.RiemannClassical.change_marking'
#print axioms ArithCoh.Theta.NondegChainMarking.thetaNormPic_change_marking
#print axioms ArithCoh.Theta.xSigmaThetaNormPic_change_marking
#print axioms ArithCoh.Theta.exists_eq_mul_thetaNorm
#print axioms ArithCoh.Theta.thetaNormLatticeIsometry

-- analytic Riemann–Roch at genus 0 (d17834dad) and for every genus
#print axioms ArithCoh.Archimedean.complexFibreAnalyticRiemannRoch_of_genus_zero
#print axioms ArithCoh.Archimedean.complexFibreAnalyticRiemannRoch_of_genus_pos
#print axioms ArithCoh.Archimedean.complexFibreAnalyticRiemannRoch_all
#print axioms ArithCoh.Archimedean.complexFibreAnalyticRRDescent_all

-- theta degree theorem: g zeros on the good set (ab8c72d9a)
#print axioms ArithCoh.Theta.NondegChainMarking.sum_thetaPullbackOrderChain_eq_genus
#print axioms ArithCoh.Theta.NondegChainMarking.zeroMultiset
#print axioms ArithCoh.Theta.NondegChainMarking.card_zeroMultiset
#print axioms ArithCoh.Theta.NondegChainMarking.zeroDivisor
#print axioms ArithCoh.Theta.NondegChainMarking.map_zeroDivisor
#print axioms ArithCoh.Theta.NondegChainMarking.card_zeroDivisor_eq
