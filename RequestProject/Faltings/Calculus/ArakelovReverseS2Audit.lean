import RequestProject.Faltings.Calculus.ArakelovLocalKernelReverse
import RequestProject.Faltings.Calculus.ArakelovSectionGaugeReverse
import RequestProject.Faltings.Calculus.ArakelovPrincipalPresentationReverse

/-!
# Focused, isolated §2 reverse audit

This checks ONLY the source-conditional Arakelov pairing / local Cartier
kernel / base-principal-gauge module closure, not the 8k-job Faltings
umbrella build. The previous §3 and §4 reverse modules remain separate.
Run under pinned Lean/Mathlib BEFORE describing these as formal proofs.
-/


#check ArithCoh.Faltings.Calculus.finiteKernelPair_add_left
#check ArithCoh.Faltings.Calculus.finiteKernelPair_symm
#check ArithCoh.Faltings.Calculus.arakelovPairingReverse_symm
#check ArithCoh.Faltings.Calculus.arakelovPairingReverse_add_left
#check ArithCoh.Faltings.Calculus.arakelovPairingReverse_add_right
#check ArithCoh.Faltings.Calculus.arakelovPairingReverse_infinite_infinite
#check ArithCoh.Faltings.Calculus.arakelovPairingReverse_base_principal_zero
#check ArithCoh.Faltings.Calculus.localCartierMultiplicity_symmetric
#check ArithCoh.Faltings.Calculus.arakelovPairingReverse_symm_of_Cartier_Green
#check ArithCoh.Faltings.Calculus.sectionPullback_principal_transport_invariant
#check ArithCoh.Faltings.Calculus.arakelovPairingReverse_section_principal_invariant
#check ArithCoh.Faltings.Calculus.arakelovPairingReverse_base_principal_presentation

#print axioms ArithCoh.Faltings.Calculus.arakelovPairingReverse_symm
#print axioms ArithCoh.Faltings.Calculus.arakelovPairingReverse_add_left
#print axioms ArithCoh.Faltings.Calculus.arakelovPairingReverse_base_principal_zero
#print axioms ArithCoh.Faltings.Calculus.arakelovPairingReverse_symm_of_Cartier_Green
#print axioms ArithCoh.Faltings.Calculus.sectionPullback_principal_transport_invariant
#print axioms ArithCoh.Faltings.Calculus.arakelovPairingReverse_base_principal_presentation
