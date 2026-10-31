import FaltingsHodgeIndex
import FaltingsTheorem5
import FaltingsHodgeIndexSignature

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
#print axioms faltingsTheorem5_C04
#print axioms faltingsTheorem5b
#print axioms faltingsTheorem5a
-- generic linear algebra (no geometry)
#print axioms faltingsHodge_no_negDef_of_numSpan
#print axioms faltingsHodge_negDef_extend
