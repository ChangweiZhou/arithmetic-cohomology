import FaltingsIfacePairing
import FaltingsIfaceOmegaMetric
import FaltingsIfaceLambdaMetric

/-! Axiom audit for the M0(c) interfaces d1–d3 (FRR_ROADMAP_NOETHER.md §(d), §(f).4):
the three instances, and the theorems showing that the fields determine the data. -/

-- d1: pairing
#print axioms ArithCoh.Faltings.RiemannRochConstruction.ArakelovPairingSpec.actual
#print axioms ArithCoh.Faltings.RiemannRochConstruction.ArakelovPairingSpec.pair_unique
#print axioms ArithCoh.Faltings.RiemannRochConstruction.ArakelovPairingSpec.pair_eq_actual

-- d2: ω metric
#print axioms ArithCoh.Faltings.RiemannRochConstruction.ArakelovOmegaMetric.residueMetric
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arakelovOmegaResidue_tendsto
#print axioms ArithCoh.Faltings.RiemannRochConstruction.ArakelovOmegaMetric.norm_unique
#print axioms ArithCoh.Faltings.RiemannRochConstruction.ArakelovOmegaMetric.norm_pos
#print axioms ArithCoh.Faltings.RiemannRochConstruction.ArakelovOmegaMetric.actualOriginalOmegaPointCore_eq

-- d3: λ metric
#print axioms ArithCoh.Faltings.RiemannRochConstruction.faltingsLambdaFoldMetric
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FaltingsLambdaMetric.unique
#print axioms ArithCoh.Faltings.RiemannRochConstruction.faltingsLambdaFoldMetric_haarChi
