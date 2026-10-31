import RequestProject.DRR.Divisor.DoubleQuotientFiltration

/-!
# DRR double-divisor quotient-filtration exchange: transitive axiom probes

The rows are the existing proven `SubmoduleFiltration.quotientRow` maps
for two actual inclusion flags. The exchange is built from original
integral row determinants, not from a specified comparison scalar.
Projectivity and supplied integral determinant data remain visible
obligations for the geometric Cartier support specialization.

THIS AUDIT HAS NOT BEEN RUN. No typecheck or axiom results are claimed.
-/

#print axioms ArithCoh.DRR.Divisor.commonQuotientRow
#print axioms ArithCoh.DRR.Divisor.commonQuotientDetMap
#print axioms ArithCoh.DRR.Divisor.commonQuotientExchange
#print axioms ArithCoh.DRR.Divisor.commonQuotientExchange_triangle
#print axioms ArithCoh.DRR.Divisor.commonQuotientExchange_inverse
#print axioms ArithCoh.DRR.Divisor.commonQuotientExchange_cocycle
