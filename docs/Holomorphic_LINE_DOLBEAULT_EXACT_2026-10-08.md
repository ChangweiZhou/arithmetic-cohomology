# Intrinsic holomorphic line sheaf and the actual Dolbeault exact sequence

The constructed line-valued Dolbeault morphism now has its intrinsic holomorphic coefficient sheaf as its categorical kernel. On the genuine complex fibre of a smooth projective relative curve, for any locally rank-one sheaf L, the sequence of holomorphic line coefficients, smooth line coefficients, and smooth anti-complex one-forms is short exact as sheaves of complex modules.

The holomorphic coefficient condition is independently defined by actual analytic representatives on frame-chart targets. The kernel identification follows from the proved Cauchy–Riemann criterion and local representative independence. The sheaf gluing proof, inclusion, universal kernel lift and global-section compatibility are constructed explicitly. The epimorphism follows from the existing genuine local Cauchy-transform solutions on arbitrary analytic opens; local solvability is proved, not assumed.

## Checked endpoints

- `complexFibreHolomorphicLineSheaf` and `complexFibreHolomorphicLineSheaf_isKernel`
- `complexFibreHolomorphicLineSheaf_topEquiv`
- `complexFibreLineDbarPresheafHom_isLocallySurjective`
- `complexFibreLineDbarSheafHom_epi`
- `complexFibreLineDolbeaultSheafShortComplex`
- `complexFibreLineDolbeaultSheaf_shortExact`

The ordinary canonical preadditive and abelian structures are explicitly transported across the `TopCat.Sheaf` wrapper. These supply categorical instances; they add no geometric hypothesis or user axiom.

## Validation and remaining work

Both new producers and their focused audits passed Lean 4.28.0 with Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365. The 28 holomorphic-sheaf queries and five short-exact-sequence queries all have exactly `propext`, `Classical.choice`, and `Quot.sound` in their axiom closures. The adjacent verification JSON and raw focused log identify the actual runs and exact source hashes. No full repository build was run for this checkpoint.

Sheaf epimorphism does not assert that dbar is globally surjective. The next step is genuine smooth-sheaf H¹ vanishing via subordinate partitions of unity and the existing derived-cohomology Čech criterion, then comparison of holomorphic H¹ with the actual global Dolbeault cokernel. Full acyclicity, the algebraic/analytic comparison, finite-dimensional Hodge theory, harmonic metrics and spectral Quillen torsion remain open.

Codex continues the integral insertion/pairing and global Mumford side under the accepted shared split. This checkpoint advances the analytic side only.
