import RequestProject.Faltings.Calculus.Section1SupportDescentReverse

/-!
# Faltings 1984 reverse §1: focused source / kernel audit

Intentionally imports only the §1 geometry and support-descent modules,
not the 8k-job Faltings umbrella or the WIP divisor-zeta chain.
The module typechecks cleanly with the repository-pinned Lean toolchain;
all `#check` names resolve and every `#print axioms` below reports only
the standard axioms [propext, Classical.choice, Quot.sound] — no sorryAx —
so the audited declarations are kernel-verified. The statements have
explicit geometric inputs rather than assuming Noether, RR, or global
Arakelov intersection as hypotheses.

One-file invocation with the repository-pinned Lean toolchain:
  timeout 280s lake env lean RequestProject/Faltings/Calculus/Section1ReverseAudit.lean
-/

#check ArithCoh.Faltings.Calculus.section1ProperFlatCurve
#check ArithCoh.Faltings.Calculus.section1_isSeparated
#check ArithCoh.Faltings.Calculus.section1_affineSections_torsionFree
#check ArithCoh.Faltings.Calculus.section1HeightOnePoint
#check ArithCoh.Faltings.Calculus.section1ArakelovDivisor
#check ArithCoh.Faltings.Calculus.section1FinitePrimeSupport
#check ArithCoh.Faltings.Calculus.finiteKernelPair_congr_on_support
#check ArithCoh.Faltings.Calculus.finiteGenericDegree_congr_on_support
#check ArithCoh.Faltings.Calculus.arakelovPairingReverse_congr_on_support
#check ArithCoh.Faltings.Calculus.section1_arithmeticPairing_chart_independent
#check ArithCoh.Faltings.Calculus.finiteGenericDegree_mapDomain
#check ArithCoh.Faltings.Calculus.finiteKernelPair_mapDomain
#check ArithCoh.Faltings.Calculus.arakelovPairingReverse_mapDomain
#check ArithCoh.Faltings.Calculus.arakelovPairingReverse_chart_refinement
#check ArithCoh.Faltings.Calculus.section1_arithmeticPairing_of_geometric_chart

#print axioms ArithCoh.Faltings.Calculus.section1_isSeparated
#print axioms ArithCoh.Faltings.Calculus.section1_affineSections_torsionFree
#print axioms ArithCoh.Faltings.Calculus.finiteKernelPair_congr_on_support
#print axioms ArithCoh.Faltings.Calculus.arakelovPairingReverse_congr_on_support
#print axioms ArithCoh.Faltings.Calculus.finiteGenericDegree_mapDomain
#print axioms ArithCoh.Faltings.Calculus.finiteKernelPair_mapDomain
#print axioms ArithCoh.Faltings.Calculus.arakelovPairingReverse_mapDomain
#print axioms ArithCoh.Faltings.Calculus.section1_arithmeticPairing_of_geometric_chart
