# Consolidated Faltings RR closure (unbuilt)

Source-only consolidation, 2026-10-26. **Not compiled yet**: no build or axiom audit has run on this layout.

- `rr/` holds one copy per bare module name in the import closure of the accepted owners
  (Middle pasting, hn naturality, NumericalInfinity, Intersection, TerminalFold,
  CanonicalPresentationGlobal), chosen by `full.py` (copies listed in packet JSON first, then latest snapshot).
- RequestProject modules that existed only in snapshots were copied to their library paths.
- `lakefile.toml` gains a `FaltingsRR` lean_lib (srcDir `rr`).
- Not found anywhere in the repo or its history: `FaltingsRRActualSignedFibreTensorMaps`,
  `FaltingsRRActualHorizontalChartAvailability`, `FaltingsRRFullCechCohomologyCompatibility`,
  `FaltingsOrderedCohomologicalDeterminantFibre`; also the final-assembly chain
  (`FaltingsRRActualFinalAssembly03` and the horizontal/vertical head modules).
