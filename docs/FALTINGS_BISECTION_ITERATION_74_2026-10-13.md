# Faltings iteration 74 — genuine invariant-ring prime-fibre orbit theorem

**2026-10-13.** Existing branch `codex/faltings-branch`, continuing reverse dependency bisection from the *nonaffine* categorical symmetric quotient.

## Backward bisection and mathematical amendment

The iteration-73 global original q is finite and surjective at source, so its
underlying map is a topological quotient. But a τ-invariant open is not
automatically q-saturated merely from the relation q∘τ=q: one must rule out
additional scheme points over the same quotient point.

The new original algebra module
`ComplexFibreOriginalSymmetricPrimeFibreOrbit.lean` proves the exact
incomparability mechanism for **all prime ideals**, not merely closed points.
For `S=A^τ`, primes P,Q of A with the *same S-contraction* satisfy

```text
P = Q  OR  P = τ^{-1}(Q).
```

Proof: for `x∈P`, the fixed norm `x τ(x)` lies in `S∩P=S∩Q`,
so is in Q. Primality gives `x∈Q` or `τ(x)∈Q`; hence
`P⊆Q∪τ^{-1}Q`. The **actual** `Ideal.subset_union` yields
`P⊆Q` or `P⊆τ^{-1}Q`. Because the earlier genuine quadratic
norm/trace polynomial proves A integral over S, the
`Ideal.comap_lt_comap_of_integral_mem_sdiff` incomparability lemma rules
out either inclusion being strict. The same statement is also formulated
for `PrimeSpectrum A` and for the **real original** affine product
coordinate ring of the Faltings complex curve.

This does *not* manufacture a quotient or identify original cohomology.
It does not use a genus-zero polynomial coordinate ring, does not assume
P or Q is a closed complex point, and does not need `2` invertible.

## Remaining gaps after iteration 74

| ID | Remaining precise source/math gate | Status |
| --- | --- | --- |
| G0 | Static 9–74 source imports, Lean elaboration/kernel/axiom acceptance | **U, not run** |
| S2c-top | Actual finite-surjective q gives quotient topology, saturated opens descend | **U-73** |
| S2c-orbit affine | True prime spectra of involution fixed ring have one swap orbit per fibre; actual original U×U algebra specialization | **U-74** |
| **S2c-orbit global** | **Transport P/Q orbit through actual B_U≅Spec Γ(B_U) and q_U; then through the actual global cartesian quotient chart squares to all B-points.** | **M, next** |
| S2c-nonaffine | Use orbit saturation to descend preimages of arbitrary affine opens in a nonaffine target, obtain actual fixed-invariant structure-sheaf maps and glue | **M** |
| S2c-target | Check proper/separated quotient target independently | **M** |
| S3/S4 | Descend genuine original universal effective Cartier double, twisted quotients and finite-flat rank-two structure from ordered B to Q | **M** |
| I1–I4 | Original collision/jet to H¹/Čech/S6 determinant insertion, true metric, adjacent swap and theta | **M** |
| M1–M4 | One global smooth Green O(p) metric and canonical normalized Bergman measure | **M** |
| R1–R4 | Original horizontal/vertical/infinite RR and principal/integral divisor generation | **M** |
| V/H | Original Haar volume, height, component matrix, effectivity | **M** |
| N1/N2 | Global Mumford same-section, Noether, Quillen/eta/delta normalization | **M** |
| Z1–Z4 | Original effective divisor / H⁰-unit classification, exact positive pole, covers | **M** |
| D1–D3 | 2021 real semistable moving Green, period, δ degeneration | **M** |

**Acceptance boundary:** This is nontrivial mathematically explicit Lean source,
but still **U**. No Lean/Lake/CI/kernel/axiom run and no claim that
Faltings's final paper theorems have been formally closed. The code invokes
actual prior source-level invariant-ring and chart producers; it has not
been substituted for the required global scheme-map/sheaf quotient.
No unrelated project or Parshin work was changed.
