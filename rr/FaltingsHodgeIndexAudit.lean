import FaltingsHodgeIndex
import FaltingsTheorem5
import FaltingsHodgeIndexSignature
import FaltingsHodgeFibreDegreeHorizontal
import FaltingsHodgeVerticalSplit
import FaltingsHodgeAlmostAllIrreducible

/-! # Audit: Faltings 1984, Theorem 4(c,d) and Theorem 5 (pp. 408–410)

Axiom check of the top-level declarations of `FaltingsHodgeIndex`, `FaltingsHodgeIndexSignature(Core)`
and `FaltingsTheorem5`.
Expected: `[propext, Classical.choice, Quot.sound]` only (no `sorryAx`, no new axiom).
The named inputs are the Props of `FaltingsHodgeIndexInput` (see its module docstring).
-/

open ArithCoh.Faltings.HodgeIndex

-- The top-level results (each closes over every lemma it uses; `#print axioms` on the
-- intermediate lemmas was checked separately: same three axioms).
#print axioms faltingsHodge_theorem4c
#print axioms faltingsHodge_index_nonpos
#print axioms faltingsHodge_numTrivial_finite
#print axioms faltingsHodge_theorem4d
-- the fibre degree for the actual fibres (conservation of number), and the §5 input adapters
#print axioms faltingsHodgeFibreDegreeActual_holds
#print axioms faltingsHodgeActualFibre_pair_horizontal
#print axioms faltingsHodgeFibreDegree_iff_horizontal
#print axioms faltingsHodgeFibreDegree_not_double
#print axioms faltingsHodgeVerticalSplit_of_fibreDegree
#print axioms faltingsHodgeVerticalSplit_actual
#print axioms faltingsHodgeAlmostAllIrreducible_of_singular_finite
#print axioms ArithCoh.Faltings.RR.arakelovPrimeRestriction_const
#print axioms ArithCoh.Deligne.FRR.frrHVS_solve
#print axioms ArithCoh.Deligne.FRR.frrHVS_solve_real
#print axioms ArithCoh.Deligne.FRR.frrHFD_of_primes
#print axioms faltingsTheorem5_C04
#print axioms faltingsTheorem5b
#print axioms faltingsTheorem5a
-- generic linear algebra (no geometry)
#print axioms faltingsHodge_no_negDef_of_numSpan
#print axioms faltingsHodge_negDef_extend
