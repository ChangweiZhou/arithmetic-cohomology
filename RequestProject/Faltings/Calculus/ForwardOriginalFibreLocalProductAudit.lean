import RequestProject.Faltings.Calculus.ForwardOriginalFibreLocalProduct

/-!
Focused audit of the canonical finite Artinian local product and its
SOURCE-specific instantiation. SOURCE ONLY until pinned Lean and #print
axioms actually execute (no GitHub Actions triggered).

timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreLocalProduct.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreLocalProductAudit.lean
-/

#check ArithCoh.Faltings.Calculus.finiteArtinian_localProductEquiv
#check ArithCoh.Faltings.Calculus.finiteArtinian_card_eq_prod_local
#check ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensor_card_eq_prod_local
#check ArithCoh.Faltings.Calculus.originalHorizontal_actualFibre_globalCard_eq_prod_local
#check ArithCoh.Faltings.Calculus.originalHorizontal_fibre_finrank_pow_eq_prod_local

#print axioms ArithCoh.Faltings.Calculus.finiteArtinian_localProductEquiv
#print axioms ArithCoh.Faltings.Calculus.finiteArtinian_card_eq_prod_local
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensor_card_eq_prod_local
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_actualFibre_globalCard_eq_prod_local
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_fibre_finrank_pow_eq_prod_local
