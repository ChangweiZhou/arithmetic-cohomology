import SourcePolymorphisms

/-! Axiom audit of every theorem in `SourcePolymorphisms.lean`. -/

open Iut.SourceFaithful.SourcePolymorphisms

#print axioms mem_comp
#print axioms mem_singleton
#print axioms mem_identity
#print axioms comp_assoc
#print axioms singleton_comp_singleton
#print axioms identity_comp
#print axioms comp_identity
#print axioms comp_mono
#print axioms mem_fullPolyIso_iff
#print axioms isPolyIso_iff_subset_full
#print axioms fullPolyIso_isPolyIso
#print axioms isPolyIso_comp
#print axioms fullPolyIso_comp_fullPolyIso
#print axioms fullPolyIso_comp_fullPolyIso_of_nonempty
#print axioms inverse_fullPolyIso
#print axioms fullPolyIso_comp_inverse
#print axioms inverse_comp_fullPolyIso
#print axioms automorphism_mem_full_loop
#print axioms full_loop_eq_identity_iff
#print axioms full_loop_ne_identity_of_nonidentity
