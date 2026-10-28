import RequestProject.Deligne.NormVirtual
import RequestProject.Deligne.ComplexSES
import RequestProject.Deligne.Reconcile

/-! Axiom audit for Deligne D4a (§7.1–7.2, algebraic core): transitivity of determinants,
(7.1.1), determinants of short exact sequences of two-term complexes, and (7.2.1) for `𝒪(D)` on
perfect complexes; plus the D3 reconciliation with `Infrastructure/NormResultant.lean`. -/

open ArithCoh.Deligne

#print axioms hasRank_of_basis
#print axioms homFrame_apply
#print axioms detEnd_restrictScalars
#print axioms normMap_comp_smul
#print axioms ner_apply
#print axioms ner_indep
#print axioms homTensorHomMap_surjective
#print axioms homTensorLine_tmul
#print axioms evalLine_tmul
#print axioms detSES_tmul
#print axioms detSES_baseChange
#print axioms detConc0
#print axioms detRestrict
#print axioms detDivisor
#print axioms nm_ofMonic_eq_algebraNorm
#print axioms nm_ofMonic_eq_resultant'
