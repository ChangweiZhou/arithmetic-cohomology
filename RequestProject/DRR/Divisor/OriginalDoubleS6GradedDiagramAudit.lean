import RequestProject.DRR.Divisor.OriginalDoubleSupportedS6ModelDeterminant
import RequestProject.DRR.Divisor.OriginalDoubleS6ImageQuotientComparison
import RequestProject.DRR.Divisor.OriginalSupportedKoszulRank

/-!
# DRR Round 23 — unrun audit of ACTUAL original graded S6 quotient diagram

This is NOT an executed audit; the user's no-compilation constraint is
retained. The complete source path now includes:
- E/F and F/E original geometric supported sheaf ShortExact;
- BOTH exact original supported S6 two-term sequences on the same Q_total;
- the ORIGINAL composite kernel -> N -> Q_total exact S6 sequence;
- original total supported S6 H1 vanishing by exact degree-one rows;
- original finite-projective S6 model of Q_total (not a line sheaf);
- normalized total S6 model determinant vs actual geometric H0, with
  model-change coherence and both integral H0 quotient filtrations;
- both original E/F & F/E image subcomplex flags in each S6 degree;
- ACTUAL 3x3 filtration squares from SubcomplexFiltration;
- actual quotient-of-image chain comparison to genuine S6 quotients,
  in BOTH degrees;
- original supported rank additivity and common degree-one
  compatible-model Koszul factor in either insertion order.

STILL OPEN: strict finite-projective compatible 3x3 filtered models,
identification of the generic signed filtration insertion with
BOTH original nonacyclic arithmeticTwoStageInsertion maps, remaining
support-factor graded permutation sign, canonical CUBE/VAR and
geometric base change. NO #print axioms executed, no Lean build.
-/

#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedAmbientShortExact
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedFirst_isQuasicoherent
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedFirst_H2_subsingleton
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedS6Exact
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedS6Exact_injection
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedS6Exact_projection
#print axioms ArithCoh.DRR.Divisor.originalDoubleOtherSupportedS6Exact
#print axioms ArithCoh.DRR.InsertionMaps.exactTwoTerm_middleH1_subsingleton
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedS6H1_subsingleton
#print axioms ArithCoh.DRR.Divisor.originalDoubleOtherSupportedS6H1_subsingleton
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedS6H0_torsionFree
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedS6H1_finite
#print axioms ArithCoh.DRR.Divisor.exists_originalDoubleSupportedS6FiniteModel
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedS6FiniteModel
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedS6ModelToH0
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedS6ModelToH0_modelChange
#print axioms ArithCoh.DRR.Divisor.originalSupportedS6QuotientExchange_triangle
#print axioms ArithCoh.DRR.InsertionMaps.twoTermImage_stable
#print axioms ArithCoh.DRR.InsertionMaps.twoTermImage0_le_factor
#print axioms ArithCoh.DRR.InsertionMaps.twoTermImage1_le_factor
#print axioms ArithCoh.DRR.Divisor.originalDoubleS6Image_stable
#print axioms ArithCoh.DRR.Divisor.originalDoubleS6Image0_le_F
#print axioms ArithCoh.DRR.Divisor.originalDoubleS6Image1_le_F
#print axioms ArithCoh.DRR.Divisor.originalDoubleS6Image_factor_through_E
#print axioms ArithCoh.DRR.Divisor.originalDoubleS6Image0_le_E
#print axioms ArithCoh.DRR.Divisor.originalDoubleS6Image1_le_E
#print axioms ArithCoh.DRR.Divisor.originalS6FlagF_square0
#print axioms ArithCoh.DRR.Divisor.originalS6FlagF_square1
#print axioms ArithCoh.DRR.Divisor.originalS6FlagE_square0
#print axioms ArithCoh.DRR.Divisor.originalS6FlagE_square1
#print axioms ArithCoh.DRR.Divisor.originalSupportedH0RankEF
#print axioms ArithCoh.DRR.Divisor.originalSupportedH0RankFE
#print axioms ArithCoh.DRR.Divisor.originalSupportedKoszulEF
#print axioms ArithCoh.DRR.Divisor.originalSupportedKoszulFE
#print axioms ArithCoh.DRR.Divisor.originalSupportedKoszulOrderAgreement
#print axioms ArithCoh.DRR.Divisor.originalDoubleKernelTotalShortExact
#print axioms ArithCoh.DRR.Divisor.originalDoubleKernelTotalAmbientShortExact
#print axioms ArithCoh.DRR.Divisor.originalDoubleKernelTotalFirst_H2_subsingleton
#print axioms ArithCoh.DRR.Divisor.originalDoubleKernelTotalS6Exact
#print axioms ArithCoh.DRR.Divisor.originalDoubleKernelTotalS6Exact_injection
#print axioms ArithCoh.DRR.Divisor.originalDoubleKernelTotalS6Exact_projection
#print axioms ArithCoh.DRR.InsertionMaps.ExactRow.imageQuotientEquiv
#print axioms ArithCoh.DRR.InsertionMaps.ExactRow.imageQuotientEquiv_mk
#print axioms ArithCoh.DRR.InsertionMaps.ExactTwoTerm.imageQuotientDifferential
#print axioms ArithCoh.DRR.InsertionMaps.ExactTwoTerm.imageQuotientChainMap
#print axioms ArithCoh.DRR.InsertionMaps.ExactTwoTerm.imageQuotientChainMap_isQuasiIso
#print axioms ArithCoh.DRR.Divisor.originalDoubleS6ImageQuotientMap_isQuasiIso
