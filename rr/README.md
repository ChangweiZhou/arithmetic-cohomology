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

## Status 2026-10-26 (consolidated build)

- `lake build FaltingsRRActualIntersection` succeeds in this single library (9112 jobs,
  Lean 4.28.0, Mathlib v4.28.0 built from source). `#print axioms
  ArithCoh.Faltings.RiemannRochConstruction.actualRRIntersection` reports only
  `propext`, `Classical.choice`, `Quot.sound`. This is the first joint (non-isolated)
  build of an accepted RR owner.
- Repairs needed to get there (see git log): duplicate-declaration resolution by real
  co-import (`collide.py`), module-format conversion of snapshot sources (`modconv.py`),
  heartbeat options of the historical receipts, restored imports dropped by import
  narrowing, and proof repairs in skip-ci `RequestProject/Faltings/Calculus`
  vertical-component sources that did not typecheck against the checked
  `PositiveTwist` (added `..._cancelNative`).
- The rest of the `FaltingsRR` closure is being built; hp, the horizontal and vertical
  RR heads, I04 and the final assembly remain open.

## Status 2026-10-26, later: whole consolidated library builds

- `lake build FaltingsRR` succeeds (9600 jobs) in one library: every accepted RR owner and
  its full dependency closure, jointly, with ordinary Lake export (no retained-writer
  workaround). The hn naturality module needs its receipt's instance budget
  (`synthInstance.maxHeartbeats 20000`) and its namespace excluded from Lean's
  library-suggestion symbol-frequency export.
- `rr/FaltingsRRConsolidatedAxiomAudit.lean`: actualRRGreenLambdaNorm,
  actualRRGreenHaarChi, actualRRGreenHaarChi_infinite_increment,
  actualRRPrimeIntersectionKernel, actualRRIntersection, actualRRFiniteSignedNorm,
  actualRRFixedWordChi, actualRRGreenHaarChi_quadratic_defect_infinite,
  actualRRGreenHaarChi_infinite_quadratic_increment, actualRRCanonicalDivisorPresentation,
  originalCompatiblePointInsertion_naturality_direct (hn), originalMiddlePointPasting:
  each depends only on propext, Classical.choice, Quot.sound.
- Not proved: hp, horizontal and vertical quadratic heads, I04 readback, final
  `actualFaltingsRiemannRoch`. Faltings RR itself is NOT formalized yet.
