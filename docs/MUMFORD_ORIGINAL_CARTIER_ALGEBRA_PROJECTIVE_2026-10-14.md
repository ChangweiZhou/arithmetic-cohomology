# Checked actual Cartier algebra projectivity

For the original C and finite-flat Cartier divisor E, `originalCartierAlgebra_flat` now proves flatness of the literal algebra B = Γ(E.D, ⊤) with its existing `baseHom (E.ι ≫ C.f)` action. The proof uses the actual structural morphism's affine section map and the actual ΓSpecIso map.

`originalCartierAlgebra_projective` reuses the checked B-finiteness result and Mathlib's finite-presentation/flat projectivity theorem. It proves projectivity of that same B without a finite-module, cohomology-finiteness or global-basis premise. The original theorem name and statement are preserved; the previous source-only route through ambient unit-H0 finiteness is no longer needed for this result.

The producer and ordinary two-declaration audit passed Lean 4.28 on 2026-10-14. Both reports use only `propext`, `Classical.choice` and `Quot.sound`. Fifteen accepted predecessor families were reused. The sole initial failure was an appLE-at-top rewrite mismatch; expanding the actual appLE definition fixed it without changing any statement or hypothesis.

The accompanying `OriginalS6DivisorFiniteProjectiveNormModules` facade re-exports the checked theorem. Its prior imports and all unmoved bodies are preserved. The broad facade remains UNCOMPILED, and its remaining P/T claims are not established by this narrow check.

This is the actual B input to `originalBAtPrime_projective`, `originalBAtPrime_free` and the original local basis used by the multiplication norm. Their receiving attachment remains separate, as do P/T invertibility and projectivity, the original omega/H0 chart identification, the literal Q2/Q1/B determinant ideals, global norm/Deligne independence, canonical Mumford section/orders and metric comparison.
