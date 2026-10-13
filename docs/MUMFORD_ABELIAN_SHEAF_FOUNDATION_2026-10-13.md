# Abelian-sheaf cohomology foundation, 2026-10-13

The small-Ext and enough-injectives foundations are now checked for the category of abelian sheaves on every topological space. The original Grothendieck-abelian instance for abelian groups is preserved unchanged. No small-Ext or injective-presentation hypothesis is supplied to the two conclusions.

The new producer and its ordinary three-endpoint axiom audit passed local Lean 4.28 checks. The reports contain only propext, Classical.choice and Quot.sound. Detailed verification records remain local.

The P1SheafCohomology compatibility facade retains its original imports and remaining declarations and re-exports the moved instance. That broad facade was not compiled in this bounded check.

This removes the ambient categorical premises needed by the original supported-quotient H1 applications. The native cohomology action, original H0/section comparison and curve-specific H4 transport attachment are separate pending checks. The global Mumford isomorphism and end-to-end DRR remain open.
