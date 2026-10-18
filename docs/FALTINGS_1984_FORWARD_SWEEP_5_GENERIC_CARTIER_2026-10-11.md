# Faltings 1984 — forward sweep V: finite original Cartier intersections from generic disjointness

Date: 2026-10-11. Working branch: `codex/faltings-branch`.

**Scope**: original source §1 → §2 geometry, using the existing DRR
`RelEffCartierDivisor`, Mathlib Dedekind factorization, Zariski
basic opens, scheme-theoretic fibre products, and original
stalk-map kernels. No new abstract divisor category, invented
intersection points or free local ideal tables.

**Status**: WIP Lean proof SOURCES committed. They contain no
statically detected `sorry`, `admit` or user-declared `axiom`
but have NOT passed `lake env lean` or kernel axiom audits in
this runtime. No GitHub Actions jobs, root imports or merges were
triggered. Do not count these sources as formally accepted theorems.

## Main-branch reuse and avoided duplicates

The previous forward sweep identified 30 main-only commits in
analytic determinant/Kähler/conormal geometry. Another same-branch
agent imported the 187 relevant existing main file blobs while
preserving divergent original Green code. The downstream Faltings
Theorem1(iii)/H1-GAGA work is therefore proceeding from the
ACTUAL main infrastructure. See
`docs/FALTINGS_1984_2026-10-11_DETERMINANT_GAGA_LEVERAGE.md`.
This sweep does NOT reproduce those analytic/metric results.

The existing `ForwardGeometricCartierMeeting` derived finite
intersection point support CONDITIONAL on global
`topologicalKrullDim W ≤ 0`. For horizontal Cartier components
we can prove a MORE GEOMETRIC sufficient condition instead,
using the original generic fibre.

## 1. Theorem: original finite-flat Cartier meeting is finite over O_K

Let `C : ProjectiveFlatRelativeCurve K` and
`E,F : DRR.Divisor.RelEffCartierDivisor C.f`.

The actual closed scheme intersection is
`W := E.D ×_{C.X} F.D`. Its map to the number-field base is

```
g : W → Spec(O_K)
g := (pullback.fst E.ι F.ι) ≫ E.ι ≫ C.f.
```

`ForwardFiniteCartierBadPrimes.lean` derives `IsFinite g`
from the EXISTING `E.isFinite` and the fact that the pullback
of the closed immersion `F.ι` is finite. This is not a supplied
geometric morphism property.

For a nonzero `a : O_K`, the set

```
{ v ∈ Spec(O_K) : a ∈ v.asIdeal }
```

is finite. Its proof reuses `Ideal.finite_factors` for the
nonzero principal ideal `span {a}` and embeds that set of
base primes in the existing `HeightOneSpectrum`. No duplicate
Dedekind factorization proof is undertaken.

The actual finite morphism `g` has finite fibres by the pinned
`Scheme.Hom.finite_preimage` theorem. Therefore if
`a ∈ (g z).asIdeal` for all `z∈W`, then `Finite W`,
and `Set.range (W→X)` is finite, with an exact Finset.

## 2. Remove the bad scalar: generic-fibre disjointness implies finite support

`ForwardGenericDisjointCartierSupport.lean` defines the
GEOMETRIC hypothesis

```
(0) ∉ range(g)
```

and proves, via Mathlib `Scheme.isEmpty_pullback_iff`,
that it is equivalent to emptiness of the ACTUAL
scheme-theoretic fibre `g.fiber(0)`.

Since `g` is finite, its image is closed in `Spec(O_K)`.
The complement is an open neighborhood of the generic point.
The existing Zariski principal-open basis selects
`D(a)` around the generic point, disjoint from the image.
The source derives `a≠0` and that `a∈(g z).asIdeal`
for every `z∈W`.

Composition with the previous Dedekind/fibre theorem proves

```
originalCartierMeetingGenericDisjoint C E F
  → Finite (E.D ×_{C.X} F.D)
```

**without** assuming any of the following:
- a chosen finite index Z of intersection points;
- `topologicalKrullDim W ≤0`;
- a freely supplied nonzero annihilating scalar;
- artificial finite fibre multiplicities or an intersection
  pairing value.

This is the legitimate generic-disjointness case, NOT a proof
that different divisor names have no common generic component.

## 3. Actual Cartier ideal stalks, not a free equation/ideal table

`ForwardActualCartierStalkPair.lean` uses each real
meeting point `z∈W`, with its projections `e_z∈E.D` and
`f_z∈F.D` and common image `x_z∈C.X`.

The two original Cartier local ideals are built as

```
I_E(z) := ker((E.ι.stalkMap e_z).hom) in O_{X,x_z},
I_F(z) := ker((F.ι.stalkMap f_z).hom) in O_{X,x_z}.
```

The target identification on the F side is derived from
the true `pullback.condition`, not assumed.

Using only these two kernels and the geometrically derived
finite point type W, the source defines the original
two-component off-diagonal arithmetic kernel

```
Σ_{z∈W} length_{O_{X,x_z}}
           (O_{X,x_z}/(I_E(z)+I_F(z))) · log #κ(x_z)
  + Green contribution.
```

The diagonal finite self-number remains separately supplied,
since `length A/(f,f)` is generally invalid; it must come
from geometric adjunction plus Green diagonal regularization.

Symmetry of the complete two-prime kernel follows from the
actual ideal sum `I_E+I_F=I_F+I_E` and symmetric Green data,
NOT from an assumed global intersection symmetry.
`originalCartierMeeting_actualTwoPrimePairing_symm` derives
symmetry for integral Weil coefficients and real infinite fibres.

## 4. Attach the actual geometry to the reverse height-one Weil interface

`ForwardGenericDisjointWeilBridge.lean` proves the original
forward/reverse pair equality using the existing reverse
`section1_arithmeticPairing_of_geometric_chart`.
Its geometric mapping `Fin 2 ↪ section1HeightOnePoint C.X`
remains explicit: an arbitrary finite-flat effective divisor
may be reducible, so it cannot silently be identified with a
single height-one Weil PRIME.

The bridge's remaining comparisons of local kernel and
generic-degree values are restricted to the actual divisor
supports. It does not assume the final full pairing equality.

## 5. Original global scheme support agrees with the local meeting

`ForwardCartierMeetingGlobalSupport.lean` reuses Mathlib's
`Scheme.Pullback.range_fst_comp`, `Scheme.Hom.support_ker`,
and `IdealSheafData.support_sup` to prove the two ORIGINAL
geometric descriptions agree:

```
range(W→X)
    = range(E.ι) ∩ range(F.ι)
    = support( E.ι.ker ⊔ F.ι.ker ).
```

By the newly derived `Finite W` this true global ideal-sheaf
support is finite when generic fibre is disjoint. This
eliminates a former independent support-identification premise.

## 6. Precise remaining forward gates

**F1**: Extend from existing finite-flat EFFECTIVE relative Cartier
divisors to the original arbitrary height-one Weil primes on the
REGULAR arithmetic surface. Construct coherent intrinsic sheaf
stalks, locally principal regular generators, and prove the
Cartier/Weil equivalence.

**F2**: Prove finite residue fields and finite actual local module
lengths at the resulting crossings, including higher tangency
and vertical components. Generic-disjointness gives finite W
but the source-normalized self-adjunction, local regularity
and fibre multiplicities remain distinct obligations.

**F3**: Establish diagonal self-intersection from adjunction and
source-normalized Green/residue regular parts; establish principal
invariance for all rational functions on X, not just base scalars.

**F4**: At the §2→§3 meeting, REUSE the already imported main
Kähler/conormal/analytic determinant modules and existing
`DRR.Divisor.arithmeticInsertion`. Do not fabricate a second
metric or rebuild the wheel. The geometric determinant-norm
insertion isometry remains unproved.

No unconditional §3 determinant theorem, §4 Faltings RR,
§5 Hodge, or §6 Noether is claimed.

## Verification queue, no broad build

```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardFiniteCartierBadPrimes.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardGenericDisjointCartierSupport.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardActualCartierStalkPair.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardGenericDisjointWeilBridge.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardCartierMeetingGlobalSupport.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardFiniteCartierBadPrimesAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardGenericDisjointCartierSupportAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardActualCartierStalkPairAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardGenericDisjointWeilBridgeAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardCartierMeetingGlobalSupportAudit.lean
```

No imported theorem should be called Lean-verified until a
successful pinned compiler receipt and an axiom check actually exist.
