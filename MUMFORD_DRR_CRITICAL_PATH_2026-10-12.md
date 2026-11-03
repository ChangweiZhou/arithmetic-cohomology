# Mumford → DRR critical path (2026-10-12)

Target branch: `codex/mumford-branch`. This audit deliberately performs **no Lean compilation** and does not assert that any new Lean declaration has been checked.

## Existing native producers (reuse; do not duplicate)

- `RequestProject/Mumford/CriticalPathUnitSerre.lean`: `unitSerreLambdaEquiv` is an integral equivalence of the original structure and dualizing determinant lines.
- `RequestProject/Mumford/CriticalPathExtSerreLambda.lean`: `originalTopExtUnitSerreLambdaEquiv` attaches original Yoneda top-Ext adjunction to the same Hodge determinant.
- `RequestProject/DRR/MumfordS4Comparison.lean`: S4 finite-projective model comparison and quasi-isomorphism produce determinant *class* invariance. Do not confuse this with an original-family Mumford line isomorphism.
- `RequestProject/Mumford/CriticalPathLocalGlobal.lean`: `correctedMumfordLine_eq_span_of_orders` and `correctedMumfordTrivialization` yield an actual integral line isomorphism once the original generic comparison section and orders are supplied.
- `RequestProject/Mumford/CriticalPathScalarRigidity.lean`: `prescribed_orders_rescale_iff_unit_ideal` shows finite orders fix the scalar only modulo global base units, not the canonical metric normalization.
- `RequestProject/DRR/Noether/MumfordSectionBridge.lean`: `mumford_lattice_of_section_orders`, `noether_degree_of_mumford_section_orders`, and `noether_degree_of_mumford_section_isometry` establish the lattice/degree consequences under explicit original-section orders and metric hypotheses.

## Mathematically necessary remaining producers, in dependency order

### M1. Original geometric source and target

For the original projective flat lci arithmetic curve `C`, identify the exact integral line representing the Mumford difference, conventionally

`M(C) = λ(ω_C)^⊗12 ⊗ <ω_C,ω_C>^∨ ⊗ O(-Δ_C)`

(up to the repository's documented direction of the comparison and discriminant signs). Source/target must be constructed on `arithmeticLambdaLine C ...`, not merely on a fractional-line surrogate or a Picard class. Identify the determinant-of-cohomology conventions, Knudsen–Mumford sign choices, and Deligne-pairing order before writing the final transport map.

### M2. Canonical generic section

Produce a *geometrically defined* nonzero generic section of M(C)_K via the canonical determinant/Deligne pairing construction (e.g. determinant of cohomology plus Deligne–Riemann–Roch comparison proved from permitted geometric inputs). Prove naturality under isomorphisms/base change and remove any freely chosen K× scalar. Do **not** declare the Mumford isomorphism, its trivializing section, or a generic comparison under another name as a premise.

### M3. Original local divisor computation

For each height-one v, identify the actual local presentation of the family and calculate `sectionOrd K v (lineSpan J μ) μ = δ v`, matching the same μ from M2. Start with smooth and standard nodal charts; track branches, local adjunction, determinant sequences, and residue signs. Handle remaining permitted lci singularities or narrow the theorem's stated hypotheses to the genuinely proved semistable case. A numerical node regression is not a general geometric proof.

### M4. Global integral isomorphism

Instantiate the existing `correctedMumfordTrivialization` with the *original* constructed M1–M3 data. Prove its source/target are the original determinant/Deligne/discriminant lines. The final map must be an integral linear equivalence, independent of presentation and choice of charts. Reuse `originalTopExtUnitSerreLambdaEquiv` for Hodge-versus-dualizing transport.

### M5. DRR canonical metric and degree endpoint

Compare the specific original Quillen determinant metric and Deligne-pairing/discriminant metrics under the *same* canonical isomorphism, including constant and archimedean normalization. Only after these identities may one apply `noether_degree_of_mumford_section_isometry`. The defect-bearing `noether_degree_of_mumford_section_orders` is the valid intermediate statement until the metric defect is shown zero.

## Avoid circular closure

The finite-cover route documented in earlier commits reduces to a degree-two GRR identity equivalent to the requested Mumford theorem on the benchmark. It must not be used as an independent proof of the same theorem. A powered Mumford isomorphism alone also does not select the canonical root or remove unit ambiguity. In particular, numerical degree equality, Picard equality, and an integral line isomorphism are distinct endpoints.

## Explicit completion criterion

Declare the *Mumford input to DRR* finished only when the native original-family `M(C)` has its geometrically constructed canonical section, proven finite orders, and a chart-independent integral comparison. Declare *full DRR metric closure* only after the original Quillen/Deligne norm comparison and arithmetic-degree result are proved. No such closure is claimed by this audit.
