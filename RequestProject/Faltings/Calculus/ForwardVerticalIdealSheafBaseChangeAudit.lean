import RequestProject.Faltings.Calculus.ForwardVerticalIdealSheafBaseChange

/-!
# Focused Faltings forward H×V stalk / Cartier base-change audit

Run with the PINNED Lean toolchain, per-file, before reporting any
of these as compiler/kernel verified. This file is a CHECK DRIVER,
not a successful verification receipt. No full Faltings umbrella
or already-imported main analytic theory is rebuilt here.
-/

#check ArithCoh.Faltings.Calculus.originalHorizontalVertical_fibreBaseChangeIso
#check ArithCoh.Faltings.Calculus.originalHorizontalVertical_fibreBaseChangeIso_ι
#check ArithCoh.Faltings.Calculus.originalHorizontalVertical_fibreIdealSheaf_baseChange
#check ArithCoh.Faltings.Calculus.originalHorizontalVertical_fibreIdealSheaf_support
#check ArithCoh.Faltings.Calculus.originalHorizontalVertical_fibreIdealSheaf_support_finite

#print axioms ArithCoh.Faltings.Calculus.originalHorizontalVertical_fibreBaseChangeIso_ι
#print axioms ArithCoh.Faltings.Calculus.originalHorizontalVertical_fibreIdealSheaf_baseChange
#print axioms ArithCoh.Faltings.Calculus.originalHorizontalVertical_fibreIdealSheaf_support
#print axioms ArithCoh.Faltings.Calculus.originalHorizontalVertical_fibreIdealSheaf_support_finite
