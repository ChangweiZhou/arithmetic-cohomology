import FaltingsHodgeIndex
import FaltingsTheorem5
import FaltingsHodgeIndexSignature

/-! # Audit: Faltings 1984, Theorem 4(c,d) and Theorem 5 (pp. 408–410)

Axiom check of the main declarations of `FaltingsHodgeIndex`, `FaltingsHodgeIndexSignature(Core)`
and `FaltingsTheorem5`.
Expected: `[propext, Classical.choice, Quot.sound]` only (no `sorryAx`, no new axiom).
The named inputs are the Props of `FaltingsHodgeIndexInput` (see its module docstring).
-/

open ArithCoh.Faltings.HodgeIndex

-- Theorem 4(c) (H08) and its consequences
#print axioms faltingsHodge_riemannRoch
#print axioms faltingsHodge_theta_along
#print axioms faltingsHodge_theorem4c
#print axioms faltingsHodge_perp_nonpos
#print axioms faltingsHodge_perp_square_zero_iff
-- last assertion of Theorem 4 (H10)
#print axioms faltingsHodge_index_nonpos
-- H11 (+ H12)
#print axioms faltingsHodge_numTrivial_perp
#print axioms faltingsHodge_numTrivial_torsion
#print axioms faltingsHodge_numTrivial_finite
-- Theorem 4(d), plus sign (H09)
#print axioms faltingsHodge_theorem4d_one_plus
-- Theorem 5
#print axioms faltingsTheorem5_section_adjunction
#print axioms faltingsTheorem5_C03
#print axioms faltingsTheorem5_C04
#print axioms faltingsTheorem5_C05_vertical
#print axioms faltingsTheorem5_C05_horizontal
#print axioms faltingsTheorem5b
#print axioms faltingsTheorem5a
-- Theorem 4(d), minus signs (H09)
#print axioms faltingsHodge_no_negDef_of_numSpan
#print axioms faltingsHodge_negDef_extend
#print axioms faltingsHodge_fibre_negDef
#print axioms faltingsHodge_comp_negDef
#print axioms faltingsHodge_exists_jacobian_family
#print axioms faltingsHodge_jacobian_negDef
#print axioms faltingsHodge_theorem4d_minus_lower
#print axioms faltingsHodge_theorem4d_minus_upper
#print axioms faltingsHodge_theorem4d
