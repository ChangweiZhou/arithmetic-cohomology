import FaltingsIfaceMumford
import FaltingsIfaceDelta
import FaltingsNoetherTheorem6
import FaltingsIfaceModuli

/-! Axiom audit for milestone M16 (FRR_ROADMAP_NOETHER.md §4 d4, d5; row N03), paired with
rr/FaltingsIfaceMumford.lean, rr/FaltingsIfaceDelta.lean, rr/FaltingsNoetherTheorem6.lean. -/

-- d4: Mumford input
#print axioms ArithCoh.Faltings.Noether.FaltingsMumfordInput
#print axioms ArithCoh.Faltings.Noether.faltingsNoetherNodeCount
#print axioms ArithCoh.Faltings.Noether.faltingsNoether_log_absNorm_eq_finsum
#print axioms ArithCoh.Faltings.Noether.faltingsNoether_degree_eq_section
#print axioms ArithCoh.Faltings.Noether.faltingsMumfordLine_degree
#print axioms ArithCoh.Faltings.Noether.mumfordNormDefect
#print axioms ArithCoh.Faltings.Noether.mumfordNormDefect_eq_of_scalar
#print axioms ArithCoh.Faltings.Noether.FaltingsMumfordInput.infiniteDelta_sum_eq
#print axioms ArithCoh.Faltings.Noether.FaltingsMumfordInput.degree_eq_delta

-- d5: δ(X)
#print axioms ArithCoh.Faltings.Noether.faltingsDelta
#print axioms ArithCoh.Faltings.Noether.FaltingsDeltaSpec
#print axioms ArithCoh.Faltings.Noether.faltingsDeltaRatio_pos
#print axioms ArithCoh.Faltings.Noether.FaltingsDeltaSpec.delta_eq_at
#print axioms ArithCoh.Faltings.Noether.FaltingsDeltaSpec.unique
#print axioms ArithCoh.Faltings.Noether.FaltingsDeltaSpec.unique'
#print axioms ArithCoh.Faltings.Noether.faltingsDelta_formula

-- N03: Theorem 6 as printed, inputs as hypotheses
#print axioms ArithCoh.Faltings.Noether.faltingsNoether_theorem6

-- moduli interface: N05, N06, N07, N12, N13 shapes, d8, N12 ⇒ d8, N14
#print axioms ArithCoh.Faltings.Noether.FaltingsModuliKoecherBounded
#print axioms ArithCoh.Faltings.Noether.FaltingsModuliUnitConstant
#print axioms ArithCoh.Faltings.Noether.FaltingsModuliThetaCharacteristics
#print axioms ArithCoh.Faltings.Noether.FaltingsModuliSemistable
#print axioms ArithCoh.Faltings.Noether.FaltingsModuliNormalization
#print axioms ArithCoh.Faltings.Noether.FaltingsModuliInput
#print axioms ArithCoh.Faltings.Noether.FaltingsModuliBoundaryCoefficientsOne
#print axioms ArithCoh.Faltings.Noether.FaltingsModuliNodeGeometry
#print axioms ArithCoh.Faltings.Noether.faltingsModuliInput_of_boundaryCoefficientsOne
#print axioms ArithCoh.Faltings.Noether.faltingsNoether_delta
