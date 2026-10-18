# Checked original normalized integral determinant maps

2026-10-13, `codex/mumford-branch`.

The existing `SerreLambda/IntegralDeterminantLineMaps.lean` passed a focused Lean 4.28 check unchanged. Its actual integral determinant equivalence sends every determinant generator to the determinant of the original coefficient map. Identity, composition and reference-basis changes retain the exact scalar, including its inverse. The ordinary eight-endpoint audit reports only `propext`, `Classical.choice`, and `Quot.sound`.

The producer was already present in the repository; this commit adds its focused audit and records successful validation. Its three project prerequisites were reused from exact checked artifacts. Detailed verification metadata remains local; no broad project build is claimed.

The theorem takes an independently specified coefficient-module equivalence and the equality saying that it carries the integral lattice onto the target lattice. Those hypotheses still need actual geometric producers in each application. This supplies the native normalized determinant maps required by the semilinear reference calculation and DRR’s integral two-term transport. It does not certify the original Cartier H0 comparisons, the H4 transport squares, global Mumford descent, or full DRR.
