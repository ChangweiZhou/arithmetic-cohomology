# Checked actual Cartier algebra finiteness

`OriginalS6CartierAlgebraCore.originalCartierAlgebra_finite` now proves that the actual original algebra B = Γ(E.D, ⊤) is finite over O_K. Its algebra action is exactly the original `baseHom (E.ι ≫ C.f)`. The proof uses the actual finite structural morphism through `finite_app`, composed with the actual ΓSpecIso map. No finite-module, H0-finiteness, basis or cohomology-vanishing premise is added.

The original definition, theorem name and statement are preserved. This smaller proof replaces the source-only facade's route through ambient curve H0 finiteness. The producer and ordinary two-declaration audit passed Lean 4.28 on 2026-10-14; both reports use only `propext`, `Classical.choice` and `Quot.sound`. Thirteen already checked curve, Cartier and base-action families were reused.

The accompanying `OriginalS6DivisorFiniteProjectiveNormModules` facade re-exports these declarations and reactivates the same local algebra instance. Its old imports and all unmoved declaration bodies are preserved. The broad facade remains UNCOMPILED; this check does not establish its complete import compatibility or its other finite-projective claims.

This discharges the original B-finiteness input to `originalBAtPrime_finite` and the localized finite-algebra multiplication norm. Actual P/T invertibility and finite-projectivity, the same original omega/H0 chart identification, literal Q2/Q1/B determinant ideals, global norm/Deligne presentation independence, the canonical Mumford section and orders, and the metric comparison remain separate geometric joins.
