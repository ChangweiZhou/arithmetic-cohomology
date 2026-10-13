# Checked original-generator coordinates and sheaf-map detection

The existing `GeneratingSectionLineCoordinates` and `GeneratingSectionMapDetection` sources are checked through a twelve-project-source closure using retained section-frame and chart cores.

- `generatingSectionTrivialOn` derives restriction-compatible scalar coordinates from an actual generating section and its genuine `IsFrameOn` proof.
- `generatingSectionTrivialOn_symm_one` identifies inverse coordinate1 with that same restricted section on every subopen.
- `generatingSectionTransition_mul_generator` gives the literal transition equation between two original generators.
- `sheafHom_eq_of_cover_generators` proves equality of actual module-sheaf morphisms from agreement on those generators over an open cover. It uses frame surjectivity, actual linearity/naturality and sheaf separatedness.

The original statements are unchanged. Integration narrowed imports, opened the existing coordinate namespace, made linear-equivalence cancellation and scalar restriction explicit, corrected abelian-section extensionality, and typed the four pointwise naturality equations. No new geometric or map-identity assumption was added.

Both producers and the ordinary four-declaration axiom audit passed on 2026-10-13. Reports contain only `propext`, `Classical.choice`, and `Quot.sound`; the 180-second / 6500-MiB limits were unchanged. The accepted coordinate producer was reused during the final detector check. Inherited candidate-status comments record earlier source provenance; this note records current narrow validation. The actual universal double-ideal generator equations and their specialization still require separate integration. Detailed receipts remain local.
