import RequestProject.DRR.Divisor.OriginalDoubleKernelExchange
import RequestProject.DRR.Divisor.NestedTensorLocalSections
import RequestProject.DRR.Divisor.SheafTensorSectionRestriction

/-!
# DRR Round 19 — original triple-tensor associator and double-Cartier S6 exchange

The source chain is:
  original chart triple associativity and both nested chart maps;
  arbitrary original frame-built associator pure-section normalization;
  original nested associator–braiding–associator pure swap;
  actual double Cartier ideal action commutativity on pure sections;
  locally representable nested tensor sheaf sections and restriction maps;
  local-to-global Hom extensionality by the sheaf axiom;
  global original nested ideal action exchange;
  original double-kernel sheaf injection exchange;
  unchanged ORIGINAL S6 two-stage Čech chain map exchange.

The original supported quotient determinants and graded Koszul signs
are NOT included in this proof chain. No Lean compilation or axiom
audit has been executed. Every probe below is UNRUN.
-/

#print axioms ArithCoh.DRR.Divisor.originalChartTripleLeftIso
#print axioms ArithCoh.DRR.Divisor.originalChartTripleRightIso
#print axioms ArithCoh.DRR.Divisor.originalChartTripleLeftIso_section
#print axioms ArithCoh.DRR.Divisor.originalChartTripleRightIso_section
#print axioms ArithCoh.DRR.Divisor.originalChartTripleAssociatorIso_section
#print axioms ArithCoh.DRR.Divisor.originalFramedTripleAssociatorIso_section
#print axioms ArithCoh.DRR.Divisor.tensorAssocLineIso_section
#print axioms ArithCoh.DRR.Divisor.originalNestedTensorSwap_section
#print axioms ArithCoh.DRR.Divisor.originalNestedIdealAction_exchange_pure
#print axioms ArithCoh.DRR.Divisor.sheafTensorSection_locally_representable
#print axioms ArithCoh.DRR.Divisor.sheafTensorSection_restrict
#print axioms ArithCoh.DRR.Divisor.originalModuleHom_restrict
#print axioms ArithCoh.DRR.Divisor.nestedSheafTensorHom_ext_of_pure
#print axioms ArithCoh.DRR.Divisor.originalNestedIdealAction_exchange
#print axioms ArithCoh.DRR.Divisor.originalDoubleKernelTensorIso_inclusion
#print axioms ArithCoh.DRR.Divisor.originalDoubleTwistNormalizedSwap_tensorPresentations
#print axioms ArithCoh.DRR.Divisor.originalDoubleKernelSheafInsertion_exchange
#print axioms ArithCoh.DRR.Divisor.originalDoubleKernelS6Cech_exchange
