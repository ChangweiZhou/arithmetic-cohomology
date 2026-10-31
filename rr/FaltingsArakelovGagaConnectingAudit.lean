import FaltingsArakelovGagaConnecting
import FaltingsArakelovDolbeaultMittagLeffler

/-! Axiom audit for GAGA in degree one: connecting maps and Dolbeault Mittag-Leffler. -/

open ArithCoh.Archimedean ArithCoh.Faltings.RiemannRochConstruction

-- GAGA in degree one: connecting maps (algebraic half of ArakelovGagaH1UnitSurjective)
#print axioms CategoryTheory.Abelian.Ext.mapExactFunctor_extClass
#print axioms ArithCoh.SheafCoh.continuousSheafCohomologyMap_connecting
#print axioms ArithCoh.Archimedean.ComplexFibreGagaConnectingData.map_δ
#print axioms ArithCoh.Archimedean.ComplexFibreGagaConnectingData.surjective_of_connecting
#print axioms ArithCoh.Archimedean.ComplexFibreGagaConnectingData.δ'_surjective
#print axioms ArithCoh.Archimedean.ComplexFibreGagaConnectingData.surjective_of_acyclic
#print axioms arakelovGagaH1UnitSurjective_of_connecting
#print axioms arakelovGagaH1UnitFinrank_of_serre_connecting
-- Dolbeault Mittag-Leffler (analytic half)
#print axioms arakelovML_simplePole_integral
#print axioms arakelovMLEval_span
#print axioms arakelovDolbeaultMittagLeffler_chartForms
#print axioms arakelovMLDecomposition_form
#print axioms arakelovDolbeaultMittagLeffler
#print axioms arakelovH1Unit_eq_connecting_simplePoles
