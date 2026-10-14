# Original supported abelian sequence checked (2026-10-14)

The original C/E/F/N Cartier-supported short exact sequence now remains short exact under the original module-sheaf-to-abelian-sheaf exact functor. Its first and last arrows commute with the same canonical arithmetic base-ring actions. The actual cohomology maps on every open are base-linear; no substitute sheaf or cohomology model is introduced.

The exact original KernelSequences prerequisite was restored, then ModuleSheafBaseMapCore and OriginalSupportedAbelianSequenceCore passed focused Lean 4.28 checks. Ordinary OriginalSupportedAbelianSequenceAudit produced six reports with only propext, Classical.choice and Quot.sound. The sole source normalization supplies explicit RH.{u,u} universes, matching the existing HR definition; original map bodies and hypotheses remain unchanged.

The two existing broad facades preserve all original imports and unmoved declarations and re-export the narrow cores atomically. Those broad facades were not compiled in this focused scope.

Next: the existing actual Ext/LES maps and finite-flat supported-end H1 vanishing must provide the original H0 exact row; geometric H0 finite projectivity, original S6 identification, and the full two-order/Koszul determinant comparison remain separate. No H0 exactness or determinant equality is assumed here.
