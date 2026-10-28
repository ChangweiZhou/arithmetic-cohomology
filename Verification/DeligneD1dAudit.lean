import RequestProject.Deligne.UniversalModel

/-! Axiom audit for Deligne D1d: universal perfect models of flat two-term complexes
(Mumford's lemma, two-term case) and base change of `det` of such complexes. -/

open ArithCoh.Deligne ArithCoh.UniversalWeierstrass

#print axioms flat_prod
#print axioms flat_of_shortExact
#print axioms ShortExact.baseChange_of_flat
#print axioms IsQIso.baseChange_of_flat
#print axioms mum_isQIso
#print axioms mumP0_finite
#print axioms mumP0_projective
#print axioms mumP0_hasRank
#print axioms exists_universal_model
#print axioms modelIso_baseChange_flat
#print axioms weierstrass_cohModel_universal
