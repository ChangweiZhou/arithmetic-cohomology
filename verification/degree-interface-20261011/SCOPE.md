# Scoped degree interface verification

The original universal bridge is Lean-checked uninhabited: equal unit-norm lines
and scalar 2 force log 2 = 0. The corrected bridge supplies two degree values
and one relation for the specified DRR input. Its checked numerical witness has
nonzero defect, so the correction does not assume isometry.

The original contradiction, repaired Lemma5, repaired witness, and focused
consumer harness passed locally. Reported logical axioms are only propext,
Classical.choice and Quot.sound. VERIFICATION.json records exact source,
receipt and log hashes, timings, and the pinned runtime.

The harness copies the actual normalization audit's Noether #check and
#print axioms commands and applies the updated theorem with its scoped bridge.
The full assembly and full normalization audit were not rebuilt. Assembly
changes are limited to documentation and two ledger strings; imports and
theorem declarations are unchanged. Accepted dependencies were reused.

This proves conditional numerical algebra, not an arithmetic realization.
Integral lattices, finite-place data and the displayed degree-sign convention
remain obligations. With degree = finite part - log(norm), the identity map
gives target degree minus source degree equal to the defect; the preserved
Noether sign therefore requires explicit geometric reconciliation.

The historical original interface and regression are stored as .lean.txt.
They refer to commit 110a8eed3221882f1fcea4696c9ccfd6d5fc1ef6 and must not
be compiled as active modules importing the repaired interface. The unchanged
M5DeltaDefect source is identified by its original Git blob in VERIFICATION.json.
