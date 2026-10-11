# Actual Green reciprocity: Theorem 1 critical-path step

Source: Gerd Faltings, [*Calculus on arithmetic surfaces*](https://doi.org/10.2307/2007043), Annals 119 (1984), pp.387–424. Green symmetry is stated on p.394 and used explicitly in the proof of Theorem 1, p.396, to make point-insertion order irrelevant. The original RR-first major-theorem roadmap remains in `FALTINGS_1984_RR_FIRST_CRITICAL_PATH_2026-10-11.md`.

## Proved endpoints

`complexFibreNormalizedLogPotential_reciprocity` proves U(p,q)=U(q,p) for distinct original `ComplexRationalPoint` points. Here U is the independently constructed normalized fixed-pole potential from the published normalized-Green checkpoint, not a newly symmetrized kernel.

`complexFibreMultiplicativeGreen_reciprocity` proves G(p,q)=G(q,p) for every pair, including the prescribed zero diagonal. G is the actual exponential of −U off the diagonal. Its earlier checked positive logarithmic regular factor and off-pole original-manifold smoothness are included as the exact prerequisites used by this proof.

Hypotheses remain explicit: an arithmetic `ProjectiveFlatRelativeCurve` over a number field, a smooth complex generic fibre, the original finite unit-line frame partition, an arbitrary strictly positive smooth area density, and preconnectedness of the original complex point space. No canonical-area identification, kernel symmetry, joint kernel regularity, or extra PDE conclusion is assumed.

## Concrete proof

1. Compute the classical Hessian trace of the actual translated cutoff logarithm; this supplies its literal smooth residual away from the pole.
2. Combine that computation with the constructed correction equation to prove that every original smooth non-pole germ of U has Faltings action −1/V. The normalization is Δ_F=−Δ_E/(2πρ); V is the actual total area.
3. Construct real original smooth cutoffs with disjoint closed supports near the two poles. The literal remainders b_p=(1−χ_p)U_p and b_q=(1−χ_q)U_q are globally smooth.
4. Apply the actual weak equation and zero mean, obtaining b_q(p)=∫b_p Δ_F b_q+(∫b_p+∫b_q)/V. The symmetric formula agrees by the already proved global Green identity. Every product-integrability claim used here is proved.

This avoids using a logarithmic kernel against unrestricted L¹ inputs, an unproved delta-approximation, or an assumed two-variable kernel property.

## Verification and preserved scope

The companion verification receipt records exact source hashes, accepted local compiler results, recursive axiom reports, and the complete source closure. Checks use Lean 4.28.0 / Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, one compiler process, 6500 MB, 180 seconds per source, and default proof limits. Previously accepted prerequisites were reused byte-exactly rather than rebuilt. The strict gate rejects proof-hole diagnostics and nonstandard axioms.

The six unverified Section 2 files staged at `e51ff059` are preserved in the branch but are outside this accepted closure. No status is changed for those drafts.

## Next indispensable Theorem 1 gate

Reciprocity closes the symmetry premise for the point-order argument; it does not construct the determinant metric. The next geometric producer is the Green-derived norm on the actual divisor point fibre O(D)|P, including the diagonal/tangent regularization, followed by transport through the actual point exact-sequence determinant map. A supplied metric field or a finite symmetric-kernel product is not that producer.

The original arithmetic insertion map already exists, but its comparison with the actual analytic determinant still requires the original base-change/GAGA interfaces. The 33-module generic exterior comparison is a separate algebraic prerequisite and does not itself supply a point-fibre norm or insertion isometry. The large 456-module restoration is paused while the narrower geometric metric attachment is isolated.

Theorem 1's determinant/theta descent, Theorem 3 arithmetic Riemann–Roch, Noether's Theorem 6, and the arithmetic divisor-series zeta Theorems 8–9 remain open. The latter zeta functions are distinct from spectral zeta functions.
