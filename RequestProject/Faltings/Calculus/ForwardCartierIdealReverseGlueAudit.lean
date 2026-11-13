import RequestProject.Faltings.Calculus.ForwardCartierIdealReverseGlue

/-!
# Original arithmetic-surface Cartier-ideal/reverse Weil chart audit
The original Cartier ideal-stalks are principal only as a geometric
input. The equations, intersection quotient lengths, support chart
pairing equality and symmetry are then DERIVED. This is a pending
focused typecheck, not a claim of formal Lean verification.
-/

#check ArithCoh.Faltings.Calculus.schemeCartierIdealResidueFiniteKernel
#check ArithCoh.Faltings.Calculus.schemeCartierIdealResidueTotalKernel
#check ArithCoh.Faltings.Calculus.schemeCartierIdealResidueKernel_eq_selected
#check ArithCoh.Faltings.Calculus.schemeCartierIdealResidueTotalKernel_eq_selected
#check ArithCoh.Faltings.Calculus.originalSurface_forward_reverse_glue_from_Cartier_ideals

#print axioms ArithCoh.Faltings.Calculus.schemeCartierIdealResidueKernel_eq_selected
#print axioms ArithCoh.Faltings.Calculus.originalSurface_forward_reverse_glue_from_Cartier_ideals
