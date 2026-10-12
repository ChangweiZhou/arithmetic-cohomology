import RequestProject.Faltings.Calculus.ForwardCartierIsolatedIntersection
import RequestProject.Faltings.Calculus.ForwardProjectiveNoetherianStalk
import RequestProject.Faltings.Calculus.ForwardResidueIsolatedIntersection

/-!
# Focused Lean audit: Faltings 1984 §2 highest-leverage finite-length gap

This imports only the exact module chain required to check the
Noetherian/zero-dimensional -> Artinian -> finite Cartier length
producer and its consumption by the CORRECT surface-residue-weighted
finite Cartier intersection and §1 support-descent pairing.

This audit file is a TEST TARGET, not a declaration that a test
was run or passed. Compile under repo-pinned Lean 4.28 and Mathlib.
Expected axioms: propext, Classical.choice, Quot.sound only.
-/

#print axioms ArithCoh.Faltings.Calculus.finiteCartierIntersectionLength_ne_top_of_zeroDim
#print axioms ArithCoh.Faltings.Calculus.finiteCartierIntersectionAt_ne_top_of_zeroDim
#print axioms ArithCoh.Faltings.Calculus.schemeCartierMultiplicity_length_of_zeroDim
#print axioms ArithCoh.Faltings.Calculus.projectiveCurveArakelovPairing_symm_of_zeroDim
#print axioms ArithCoh.Faltings.Calculus.schemeFiniteResidueIntersection_mul_left_of_zeroDim
#print axioms ArithCoh.Faltings.Calculus.originalSurface_residue_forward_reverse_glue_of_zeroDim

#print axioms ArithCoh.Faltings.Calculus.projectiveCurve_stalk_noetherian
#print axioms ArithCoh.Faltings.Calculus.projectiveCurve_cartier_length_ne_top_of_zeroDim
