# Checked local adjunction geometry and API compatibility

This publication covers the checked local original adjunction-to-Kähler comparison, its actual analytic nonvanishing frame coefficient kappa, and the local smooth-section coefficient product identity. A common refinement is constructed around the original point/frame; the coefficient is the actual evaluated adjunction frame coefficient. Agreement with algebraic sections is proved through the original adjunction map. The cover result does not duplicate that equality: it follows by substitution into the included PrincipalAdjunctionKappa theorem.

## Verification and limits

The complete checked closure has 309 project sources on Lean 4.28.0 / Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365. Independent review checked source/artifact/receipt provenance, all 36 standard-only axiom reports, complete endpoint types and exact old API statements. The isolated compatibility run freshly checked 24 modules, including 19 affected descendants. This is focused local verification, not a full-branch build or GitHub CI pass.

Default invocation limits are 200000 heartbeats, 20000 synthesis heartbeats, 180 seconds, one thread and 6500 MiB. Existing published local caps are retained. One new generic carrier-composition definition, doubleExtendAdjunctionAsModules in ComplexFibreNormalizedNestedAdjunction, uses an explicitly recorded local 800000-heartbeat override; earlier 200000-limit failures are not represented as successful checks. Pretty-printer options expose complete types without increasing proof limits.

CHECKED_SOURCES.json is a derived path-free evidence summary with all source hashes/imports and recorded receipt/artifact hashes; it binds the full original manifest hash. The four axiom files are extracted reports, not full logs. Full-log hashes/sizes and lack of type elision are recorded. Large complete type/definition logs and compiled artifacts are not published.

## Existing-source compatibility

The exact existing projectiveCanonicalSheafIso_coordinate_generator statement is restored alongside the newer normalization lemmas, with no new premise. The three old transitive APIs remain exported and were audited. Other bounded changes are six module/public/expose headers, two narrowed import lists, three canonical-owner re-export facades and two AffineDenominators local caps reduced from 800000 to 200000. Source bytes are exactly those independently accepted in the 309-source closure. No claim is made that every unrelated branch consumer was built.

## Scope still open

Receiver-change compatibility and global/refinement-independent gluing remain open, as do canonical Arakelov area, theta descent and full arithmetic Riemann-Roch. This geometry closure has no imports of the separately blocked ExteriorFiltration/two-point insertion package; that package is not included or republished. No failed candidate or unfinished global-gluing source is included.
