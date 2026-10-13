# Checked actual Cartier transition and cancellation

The existing `GeneratingCartierTransition` source is now checked through seventeen project sources, with sixteen retained predecessors.

- `regularEquationGeneratingTrivialOn` uses the actual regular Cartier equation as the ideal sheaf's coordinate generator.
- `regularEquationGeneratingTransition_mul` proves the literal transition coefficient times the restricted first equation equals the restricted second equation on every common open, including nonaffine opens.
- `regularEquation_cancel_on_open` proves cancellation of the restricted regular equation using the genuine ideal-module frame and its monic inclusion. It does not assume arbitrary open-section restriction is flat.

The original hypotheses, statements, maps and imports are unchanged. The integration only opens the existing coordinate namespace and beta-normalizes the already-derived ring equality before the original inclusion rewrites. The same three historical ideal-module source/artifact families were reused unchanged; no new checks or transfers of them were performed.

The producer and ordinary three-declaration audit passed on 2026-10-13, with only `propext`, `Classical.choice`, and `Quot.sound` in the reports. Limits remained 180 seconds and 6500 MiB per source. The original source's candidate-status prose records its earlier provenance. This checked result supplies the nonaffine overlap equation and cancellation used by the existing universal double-ideal cocycle proof; that actual universal-atlas specialization remains a separate validation step. Detailed receipts stay local.
