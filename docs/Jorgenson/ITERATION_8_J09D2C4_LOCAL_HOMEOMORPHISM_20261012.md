# Jorgenson — Iteration 8: actual associated-line local homeomorphisms, bundle charts and flat dbar gluing

**Date:** 2026-10-12 (America/New_York).  
**Repository:** `ChangweiZhou/arithmetic-cohomology`.  
**Only existing branch:** `jorgenson/branch`.  
**Starting branch head:** `d25c2865341098eb8093a9de915954ff9ed3a442`.  
**Source HEAD immediately before this report:** `b0c4e719defac50885e411cec2800a1fbefbce1c`.  
**User constraint:** NO Lean/Lake compilation, tests, CI/GitHub Actions, and NO new branch.

All newly authored Lean declarations are **UNCOMPILED SOURCE CANDIDATES**. The audit checks text and the pinned Mathlib import paths only, not theorem elaboration, tactics, or Lean kernel acceptance. A proof stated at source level is not described below as Lean-certified.

## Reverse bisection of the remaining original J09d2c4 frontier

```
Jorgenson actual elliptic a(1)=0 Quillen/Serre normalization    [J09e/J10 OPEN]
   <- TRUE closed spin Dolbeault/Dirac + adjoint on original line  [J09d3 OPEN]
      <- genuine analytic C1/C2 smooth/holomorphic sections
         and global complex line bundle over ORIGINAL base        [J09d2c5 OPEN]
         <- original Mathlib Trivialization ℂ π source            [ITERATION 8 SOURCE]
         <- local frame HOMEOMORPHISMS U×ℂ ≃ E_sign|U            [ITERATION 8 SOURCE]
            <- open embedding of physical FIRST covering sheet   [ITERATION 8 SOURCE]
            <- original associated sign class map is OPEN        [ITERATION 8 SOURCE]
               <- original sign/deck FLIP homeomorphism
               <- class^-1(class(S))=S ∪ flip^-1(S)
               <- old actual quotient topology
            <- old fibrewise uniqueness and explicit Bool charts [ITERATION 7 SOURCE]
         <- local flat ±1 Cech cocycle and fibre norm             [ITERATION 7 SOURCE]
      <- original local Wirtinger/dbar FIRST-ORDER gluing         [ITERATION 8 SOURCE]
         <- locally constant actual physical sign transitions
         <- independently original dbar first-order symbol       [ITERATION 6 SOURCE]
      <- original physical-cover deck-odd CLOSED scalar operator  [ITERATION 5 SOURCE]
```

Previously J09d2c4 was mathematically open: a continuous, fibrewise bijective
map `F_y : U_y×ℂ → E_sign` is not automatically a homeomorphism.
This iteration adds a real inverse-continuity argument using the openness
of the source sign quotient and of the original physical first-cover sheet.

## A. Sign-associated quotient is an OPEN quotient of the actual original cover product

`ForwardSpinAssociatedOpenQuotient.lean` constructs an honest
homeomorphism of the original physical x/y/diagonal covering product:

```
flip : X_cover×ℂ ≃ₜ X_cover×ℂ,
flip(x,v)=(x+delta,-v), flip²=id.
```

The actual sign-associated setoid already proved
`q ~ p iff q=p or q=flip(p)`. The new source proves for EVERY subset
`S ⊆ X_cover×ℂ` the exact equality

```
class^-1(class '' S) = S ∪ flip^-1(S).
```

Both parts on the right are open whenever S is open, because flip is
a real geometric homeomorphism. The previously independently proved
quotient-map topology then shows `class(S)` is open. The result is
a genuine `Topology.IsOpenQuotientMap`, not a free open-map premise
or a Fourier coefficient redefinition.

## B. The physical first sheet is OPEN in the actual covering quotient

`ForwardSpinAssociatedFirstSheetOpen.lean` starts from the
actual original physical `Bool` covering trivialization `t_y` of
iteration 7 on the original base open set `U_y`. Its first-sheet
region is

```
S_y = t_y.source ∩ t_y^-1 (U_y × {false}).
```

`{false}` is open because Bool is discrete, and the existing
Mathlib OpenPartialHomeomorph has an open preimage theorem. Thus
`S_y` is an ACTUAL open subset of the physical cover.

The old first-sheet lift `sheet_false : U_y → X_cover`
is identified with a genuine homeomorphism `U_y ≃ₜ S_y`;
its inverse is the ORIGINAL cover-to-base map, and the two
composite identities follow from the true covering chart.
Consequently `sheet_false` is an OPEN embedding into
`X_cover`, and `sheet_false×id_ℂ` is open into
`X_cover×ℂ`. Composing with the newly proved open
sign quotient yields an OPEN original local frame

```
F_y(z,v) = [sheet_false(z),v] : U_y×ℂ → E_sign.
```

Its continuity and fibrewise bijectivity came from the old
actual associated sign geometry, not target line-bundle axioms.

## C. Actual local homeomorphism U×ℂ ≃ E_sign|U

`ForwardSpinAssociatedLocalHomeomorph.lean` defines the ACTUAL
associated total-space restriction

```
E_sign|U_y := {t : E_sign // projection(t)∈U_y}.
```

The original local frame `F_y`, codomain-restricted to
`E_sign|U_y`, is continuous and open by independently constructed
geometric maps. It is INJECTIVE: equality of classes first forces
equality of their ORIGINAL geometric base point, then equality
of the complex coordinate in the SAME actual physical-cover sheet.
It is SURJECTIVE: for each associated total-space element over
`z∈U_y`, the previously proved one-dimensional-fibre theorem
produces its unique complex coordinate at `sheet_false(z)`.

Combining bijectivity, continuity and openness produces a
`Homeomorph` whose pointwise map is the original geometric
`(z,v) ↦ [sheet_false(z),v]`. This is a new unconditional
**SOURCE-LEVEL producer** of the precise inverse-continuity step
J09d2c4. The actual Hermitian fibre norm is `|v|` in each
local homeomorphism. No Lean kernel acceptance is implied.

## D. Mathlib Bundle.Trivialization ℂ π and exact coordinate changes

`ForwardSpinAssociatedBundleTrivialization.lean` constructs
`OpenPartialHomeomorph E_sign (B×ℂ)` by composing:

```
E_sign  --inverse of open subtype inclusion--> E_sign|U_y
         --inverse of the proved local frame homeomorphism--> U_y×ℂ
         --open subtype inclusion--> B×ℂ.
```

The source is exactly `projection^-1(U_y)`, the target is exactly
`U_y×ℂ`, and the first coordinate of the partial map is the
ORIGINAL base projection. These supply all corresponding data
for a genuine `Bundle.Trivialization ℂ projection` candidate,
rather than an uninterpreted generic bundle record.

`ForwardSpinAssociatedBundleCoordChange.lean` then connects the
actual Mathlib `Trivialization.coordChange` operations to the
independently constructed physical-deck transition functions:

```
  T_i.coordChange T_j z v = g_ij(z)*v,
  g_ij(z)∈{+1,-1}, |g_ij(z)|=1,
  g_ij*g_jk=g_ik.
```

The last cocycle and local constancy were proved from the genuine
physical covering sheet comparisons in iteration 7. This identifies
the local charts as complex-linear, unitary and flat, instead of
merely arbitrary product-space homeomorphisms.

This does not yet package Mathlib's **global dependent**
`FiberBundle`/`VectorBundle` instances over the actual fibres,
and those source interfaces remain distinct.

## E. True complex line fibres over original base

`ForwardSpinAssociatedFiberModule.lean` defines for every
`y∈B=C/(Z+tau Z)` the literal associated fibre

```
E_y = { t : E_sign // projection(t)=y }.
```

At ANY actual physical cover lift `x` of `y`, the original
class map `v↦[x,v]` is an equivalence `ℂ ≃ E_y`
by the independently proved unique complex fibre-coordinate
theorem. The new source derives the true lift-change identity
`[x,v]=[x+delta,-v]`. It transports the complex additive
group and scalar-multiplication structure to the actual
associated fibre, rather than defining the fibre as a
determinant/Fourier coefficient space.

The remaining global work is to transport these genuine fibres
into Mathlib's dependent `Bundle.TotalSpace` construction,
show compatibility with its topology and all local
fibrewise-linear trivializations, and instantiate
`FiberBundle` and `VectorBundle`.

## F. Original metric dbar glues across the actual flat spin signs

`ForwardSpinAssociatedDolbeaultGluing.lean` proves that locally
constant old original signs have zero REAL directional derivatives
along any continuous real-coordinate curve on their actual
geometric chart overlaps. Thus if `f` is genuinely differentiable
in the two original real period directions and
`g=g_ij` is the old actual physical-deck transition, then

```
∂_x(g f) = g ∂_x f,
∂_y(g f) = g ∂_y f.
```

Using the ORIGINAL previously differentiated Wirtinger operator
`dbar_{a,b} = (1/2)*[(1-i*a/b)*∂_x+(i/b)*∂_y]`,
the source derives the complete local descent compatibility

```
        dbar_{a,b}(g_ij f) = g_ij*dbar_{a,b}(f).
```

This is genuine local first-order geometric operator glue, not
a claim that the resulting global spin dbar is closed. A full
C¹/C²/holomorphic section structure, unbounded-domain closure,
Hilbert adjoint, physical deck-odd scalar operator comparison,
and Quillen determinant-line normalization remain mathematically
OPEN.

## Source-only audit

Seven new original-object Lean files, **43 source declarations**:
1. `ForwardSpinAssociatedOpenQuotient.lean`
2. `ForwardSpinAssociatedFirstSheetOpen.lean`
3. `ForwardSpinAssociatedLocalHomeomorph.lean`
4. `ForwardSpinAssociatedBundleTrivialization.lean`
5. `ForwardSpinAssociatedDolbeaultGluing.lean`
6. `ForwardSpinAssociatedFiberModule.lean`
7. `ForwardSpinAssociatedBundleCoordChange.lean`

A read-only static scan found no new `sorry`, `admit`, or
`axiom` declarations, no duplicate names among the seven
modules, no unbalanced comments/strings/brackets. The original
equivalence-relation saturation proof had one orientation
clarification repaired by static source edit. All 14 distinct
Mathlib imports used in these sources were checked to EXIST at
the pinned Mathlib `v4.28.0` tree; these are file-existence
checks, not compilation. No Lean/Lake/CI/Actions/tests ran.

## Exact remaining mathematical gaps after iteration 8

| ID | Original-object mathematical producer | Current status |
| --- | --- | --- |
| J09d2c4 | Genuine physical first-sheet open embedding; sign-associated open quotient; FULL local inverse-continuous `U×ℂ ≃ₜ E_sign|U`; local Mathlib `Bundle.Trivialization ℂ π` | **SOURCE CANDIDATES CONSTRUCTED IN ITERATION 8, UNCOMPILED** |
| J09d2c4b | Connect old actual `g_ij=±1` with Mathlib bundle coordinate changes, Hermitian isometry; real one-dimensional fibres with complex-linear structure | **SOURCE CANDIDATES CONSTRUCTED IN ITERATION 8, UNCOMPILED** |
| **J09d2c5** | Complete dependent `Bundle.TotalSpace` model, `FiberBundle`/`VectorBundle` instances with fibrewise linear local trivializations and compatible **holomorphic** base/fibre charts, genuine C¹/C²/holomorphic spin-associated section spaces | **OPEN — NEXT ORIGINAL GEOMETRIC CUT** |
| J09d3a | Prove original Wirtinger first-order `dbar` transforms as `dbar(g_ij f)=g_ij dbar f` on geometric chart overlap | **SOURCE CANDIDATE NEW IN ITERATION 8** |
| **J09d3b** | Construct genuine unbounded CLOSED spin `dbar` and Hilbert adjoint on associated sections, metric norm and domain/core; prove its Laplacian graph is unitarily identical to independently physical covering deck-odd closed scalar Laplacian with actual factor FOUR | **OPEN — NEXT ANALYTIC CUT** |
| J09e/J10 | Original spin determinant cohomology, Serre duality, Quillen norm/frame constants and true genus-one `a(1)=0` | **OPEN** |
| J11–J14 | Actual proper compact genus-two degeneration, period/characteristic transport, matched heat/zeta plumbing asymptotics | **OPEN** |
| J15–J17 | Original global Quillen/Faltings/curvature comparison, genus-zero determinant, one-node recurrence and final bosonization/DRR identification | **OPEN** |

### Next iteration protocol

1. Start from current existing `jorgenson/branch` and live log; preserve old history.
2. **First J09d2c5:** construct an explicit homeomorphism
   `Bundle.TotalSpace ℂ (OriginalSpinAssociatedFiber c a b hb) ≃ₜ E_sign`
   with induced topology, transport the independently obtained local
   `Bundle.Trivialization ℂ π` to the bundle projection,
   instantiate `FiberBundle` and verify complex fibrewise-linear
   `VectorBundle` compatibility with `g_ij=±1`.
3. Build genuinely smooth/holomorphic spin local coefficient sections,
   using the locally constant, unitary original physical transition
   functions. Then **J09d3b**: actual first-order closed dbar/adjoint
   and physical covering deck-odd Hilbert graph comparison with
   normalization factor FOUR. Do not repeat scalar eta calculation.
4. Keep canonical Quillen/Serre J09e/J10 and compact plumbing
   J11–J17 as separate still-open producers.
5. Append ledger on EVERY iteration; NO Lean/Lake/CI/Actions/new branch,
   and never treat source candidates as Lean-kernel-certified.
