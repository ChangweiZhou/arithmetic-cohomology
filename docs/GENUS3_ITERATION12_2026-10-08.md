# Genus-three iteration XII: verified algebra and explicit geometric gaps

The supplied moving-quartic bundle has been independently translated into six Lean proof modules. This is the fixed `HodgeUniform`/`MovingQuartic` pencil, not the cyclic-four family in iteration XI. The result is a verified algebraic checkpoint and a conditional arithmetic consumer, not a constructed stable family or an unconditional arithmetic inequality.

## Kernel-checked results

- `IterationTwelve.Polynomial`: the degree-fifteen `P` has exactly the existing primitive coefficient list, `P.comp (X^2) = primitivePolynomial`, and `candidateBoundary k = 100 * P.eval (k^2)`. Integer and real evaluations agree. The old specialization at 9 is checked. The leading-term estimate holds for **every real** `k >= 400`, using an exact rational remainder certificate; it implies the logarithmic degree-thirty lower bound.
- `IterationTwelve.Local`: actual univariate slices certify the affine equation and its first/second partial derivatives. An exact bivariate Taylor identity works over every commutative ring. At 5, the value is 25 modulo 125 throughout `(17+25u,20+25v)` for every integer `m,u,v` and parameter `(5m)^2`; its valuation is exactly 2. At 2, the value is -4 modulo 8 throughout `(-1+4u,4v)` for every integer `s,u,v`; its valuation is exactly 2. Both initial Hessians are units at their respective primes.
- `IterationTwelve.CriticalLocus`: the mixed derivative is an actual polynomial derivative. The two elimination polynomials are exact combinations of the equation and partials. In every characteristic-zero field, a critical point cannot have `y = 0`; the displayed rational formula for the parameter follows from the x partial.
- `IterationTwelve.Projective`: the homogeneous equation, its actual x/z partials and their affine-chart identification are checked. No nonzero homogeneous point at infinity can annihilate the equation and these two partials over any characteristic-zero field. No algebraic-closure assumption is needed.
- `IterationTwelve.Progression`: for **every prime**, the degree-thirty polynomial has a nonroot. The large-prime proof uses the polynomial root bound; the small-prime witnesses are kernel-checked. CRT produces an unbounded positive progression avoiding **any given finite set of primes**. When that set contains 2 and 5, the progression also satisfies `k = 1 mod 2` and `k = 0 mod 5`. The returned integer congruences retain the prescribed residues.
- `IterationTwelve.Budget`: the certified polynomial lower bound supplies the boundary-growth estimate. From the explicit Gram lower bound, Hodge height comparison, stable-boundary comparison, arithmetic Noether identity and Wilms delta bound, Lean derives `W - 3D < -72 log k + savingBudget`. Elementary logarithmic inequalities prove this bound negative for every `k >= 400`.

Exact theorem namespace: `ArithCoh.Parshin.IterationTwelve`. Import the package through `RequestProject.Parshin.IterationTwelve`.

## A correction to the supplied constant

The handoff uses `243 / 160000000000` as its Hodge Gram constant. The currently certified theorem `HodgeUniform.uniform_integralGram_k` uses `243 / 960000000000`, from a **single ordered product patch**. The sixfold improvement needs a proof using the six disjoint permuted patches and product-measure invariance. It is not silently imported here.

`Budget.savingBudget` uses the existing weaker constant, and strict negativity at 400 is still proved. No floating-point evaluation or quoted decimal budget enters the proof.

## What this checkpoint does not prove

1. `P` is not named or defined to be a geometric discriminant. Its equality with the old candidate polynomial does not prove the universal ternary resultant identification `Delta_plane = 100 P`. The full subresultant chain, its gcd/irreducibility certificates and the Macaulay normalization remain supplied CAS evidence.
2. A valuation of the affine critical value on a congruence class is not yet a constructed Hensel critical point or the thickness of a completed nodal stable model. The affine Jacobian ideals in characteristics 2 and 5, the relevant formal nodal chart and their geometric interpretation are still missing.
3. CRT quantifies over a supplied finite prime set. It does not manufacture the exceptional set by spreading out, construct the nodal curve over its complement, or prove stable reduction along the progression.
4. Relative adjunction, the actual integral coordinate Hodge frame, identification with the stable Hodge lattice and the compact Hodge pairing are not constructed here. The abstract real-valued Hodge/stable comparisons in the consumer remain visible assumptions.
5. Arithmetic Noether and the Wilms inequality are explicit consumer inputs; this package does not claim to have proved them from geometry or analysis. No statement for all genus-three curves, and no distant arithmetic goal, follows from this checkpoint.

## Verification

The focused build of `RequestProject.Parshin.IterationTwelve.Audit` passed **3,399 Lake jobs**. Its exhaustive audit checks every public, private and generated declaration in the six proof modules: **129 declarations**, all present in `env.checked`, recursively using only `propext`, `Classical.choice`, `Quot.sound`.

The 44-file local import closure passed the source guard. Source, Lake configuration and compiler-chain hashes were unchanged during the gate. The raw focused log and machine-readable receipt accompany this file. This was a focused build, not a full-project build; the unchanged shared two-slot compiler wrapper was used.

Original bundle contents are preserved byte-for-byte under `docs/Parshin/sources/iteration-twelve`, with SHA-256 provenance. The supplied SymPy verifier and receipt were **not rerun** in this environment. They are research material, separate from the Lean verification receipt.

## Next concrete bridge

Before claiming `D_stable = log |100 P(k^2)|`, construct the actual relative plane curve, prove nodality/spreading out, produce the Hensel critical points and identify their critical-value orders with the stable boundary divisor. The current certificates provide inputs to that construction; they do not replace it.
