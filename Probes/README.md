# Compile probes for the Dedekind-lattice determinant route

Standalone Lean files (not part of the `RequestProject` library; they are not built by `lake build`).
They test the questions listed in `docs/DRR_DETERMINANT_API_AUDIT.md`, section 5.

**Status: written, NOT yet compiled.** The Mathlib import closure they need was still building when
this was committed. Contain `sorry` on purpose (a probe asks whether a statement elaborates and what
it costs to prove). Results will replace this note.

Run one probe with `lake env lean Probes/P1.lean` from the repository root.
