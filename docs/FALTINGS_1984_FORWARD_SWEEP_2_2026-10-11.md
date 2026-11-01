# Faltings 1984 — Forward sweep II: isolated Cartier geometry and residue extensions

Date: 2026-10-11. Branch: `codex/faltings-branch` (same branch,
no merge to main). Target: Faltings 1984 §1 -> §2, then connect
genuine source geometry to the conditional reverse §2 results.

**Verification gate:** NEW SOURCES ARE UNVERIFIED Lean DRAFTS.
No local `lean`/`lake` executable or pinned project cache is available
in this runtime. No GitHub Actions jobs were started because the user's
Actions-minute limit had been reached. The new modules were inspected
statically for proof escapes, but no typecheck/kernel-axiom receipt
exists for them. All commits use `[skip ci]`; none of these drafts
is imported into the accepted `RequestProject/Faltings.lean` root.

## Initial rescan and duplicate avoidance

The shared Faltings branch had received parallel progress since the
previous forward round:

- `ForwardProjectiveNoetherianStalk.lean`: produces Noetherianity
  of every ACTUAL original projective-flat arithmetic curve stalk
  from properness / local finite type over `Spec O_K`.
- `FiniteCartierIntersectionArtinian.lean`: produces finite
  `Module.length A (A/(f,g))` from Noetherianity and
  `Ring.KrullDimLE 0 (A/(f,g))`.
- `ForwardResidueIsolatedIntersection.lean`: already connects those
  length results to the CORRECT residue-cardinality-weighted
  forward/reverse Arakelov pairing.

These are reused rather than reproduced. In particular the next
work should NOT add more arbitrary `hFinite` or `hNoetherian`
theorem parameters when the geometry already derives them.

## New substantive forward proofs

### 1. Reduced transverse intersections

`ForwardTransverseCartierIntersection.lean` proves from the ACTUAL
local Cartier quotient that:

```
(f,g) = A       => length_A(A/(f,g)) = 0,
(f,g) = m_A     => length_A(A/(f,g)) = 1.
```

The second implication uses the pinned `Module.length_eq_one_iff`
and `isSimpleModule_iff_isCoatom` with the original maximal ideal.
Neither length one nor local intersection symmetry is a hypothesis.
It is specialized to the true surface stalk `X.presheaf.stalk x`
and to the `schemeCartierMultiplicity` natural-number producer.

The theorem
`schemeResidueFinitePrimeKernel_eq_disjoint_transverse_sum`
then computes the entire OFF-DIAGONAL finite arithmetic coefficient
as the sum of precisely `log #κ(x)` for transverse points and zero
for disjoint stalks. No wrong `log #κ(v)` substitution is made.

`ForwardTransverseResidueGlue.lean` uses this dichotomy to discharge
the length premise of the source-correct forward/reverse pairing
theorem. It preserves the finite height-one support index, correct
real/complex infinite-place factors, Green symmetry and geometric
diagonal self-intersection as explicit independent inputs.

### 2. Higher multiplicities: isolated, not necessarily transverse

`ForwardIsolatedRadicalCartier.lean` handles the more general
condition for the two Cartier equations in a Noetherian local ring:

```
radical((f,g)) = maximalIdeal(A).
```

It **does not** assume `length_A(A/(f,g)) < infinity`.
The proof shows the maximal ideal is a minimal prime over `(f,g)`,
uses Mathlib's Noetherian-local `quotient_artinian_of_mem_minimalPrimes`
producer, and then derives finite A-module length. This permits
tangencies / nonreduced intersections with multiplicity GREATER THAN
ONE; their actual numeric multiplicities still come from quotient
lengths and are not freely specified.

On the original projective-flat curve the needed Noetherian-stalk
instance is now PRODUCED by the concurrent `projectiveCurve_stalk_noetherian`.
Theorems
`projectiveCurve_finiteResidueIntersection_mul_left_of_radical`
and `originalSurface_residue_forward_reverse_glue_of_radical`
feed this into the corrected arithmetic pairing.

For a finite atlas, the local alternatives are EITHER
`(f,g)=A` (not in the actual intersection support) OR
`radical((f,g))=m_A` (an isolated possibly nonreduced meeting).
This avoids imposing an impossible isolated-intersection condition
at every OTHER point of a global finite chart.

This leaves the **geometric producer** of such local Cartier equations
and the radical/isolation property from the original REGULAR surface
as the next hard §1/§2 obligation.

### 3. Source-normalized finite residue degrees

The previous correct §2 formula needed an explicit cardinality
condition
`#κ(x) = #κ(v) ^ f_x`.
`ForwardResidueFieldDegree.lean` removes that NUMERIC hypothesis:

- `originalSurfaceResidueFinrank` is built from the actual quotient
  `(O_K/P_v)` and the actual residue quotient
  `O_{X,x}/maximalIdeal(O_{X,x})`;
- under an explicitly supplied algebra structure induced by the
  geometric residue map and `Module.Finite`, the pinned
  `Module.natCard_eq_pow_finrank` gives
  ```
  #κ(x) = (#κ(v)) ^ finrank_{κ(v)} κ(x).
  ```
- `originalSurfaceResidueIntersection_eq_base_finrank`
  consequently derives the source's finite-place intersection
  normalization with residue degree, without an assumed cardinality
  equality.

The still-open GEOMETRIC inputs are constructing the canonical
residue-field algebra map from the ORIGINAL surface morphism and
establishing finite dimensionality of the closed-point residue
extension. These are not consequences of an arbitrary typeclass
`Algebra` alone, and are not claimed closed here.

## Forward / reverse state after this iteration

Forward source:
`ProjectiveFlatRelativeCurve` -> actual Noetherian stalk ->
actual quotient A/(f,g) -> finite length from isolation ->
residue-field-weighted Cartier kernel -> finite Weil support
chart -> symmetric Arakelov numerical pairing.

Reverse conditional chain:
§2 formal divisor/pairing and principal gauge -> §3 determinant
insertion metric -> §4 arithmetic RR -> §5 Hodge -> §6 Noether,
with parallel §7 elliptic and §8 divisor-zeta threads.

The new forward material narrows §2's inputs but does NOT construct
the global original arithmetic intersection. There is no proven
new unconditional Theorem 1, Theorem 3, or Theorem 6 in this round.

## Focused verification queue (each job <=280 seconds)

```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardTransverseCartierIntersection.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardTransverseResidueGlue.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardTransverseCartierAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardIsolatedRadicalCartier.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardIsolatedRadicalAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardResidueFieldDegree.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardResidueFieldDegreeAudit.lean
```

Run the small audit files' `#print axioms` and the repository's
source gate after focused typechecking. Do NOT start a full
multi-thousand-module Lake build just for this local checkpoint.

## Next highest leverage original-geometry targets

1. On the actual regular surface, construct local Cartier generators
   for height-one Weil primes, with compatible units on chart overlaps.
2. Prove a PROPER pair of these divisors has local support isolated
   at each closed intersection point, yielding the maximal-radical
   hypothesis above; prove FINITE global support of those points.
3. Construct the actual residue-field map `κ(v) → κ(x)` and its
   module finiteness from the closed-point finite-type geometry;
   instantiate the new field-cardinality producer.
4. Produce diagonal self-adjunction and the normalized Green residue
   term; then attach the resulting global section-pullback
   pairing to Faltings's Theorem 1(iii) geometric determinant
   insertion isometry.

Keep all arguments tied to the ORIGINAL curve and source sign /
residue conventions; do not replace these missing geometric
producers with structures whose fields already assert the final
arithmetic RR, Noether, or intersection formula.
