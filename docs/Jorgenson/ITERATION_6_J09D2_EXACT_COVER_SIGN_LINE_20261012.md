# Jorgenson — Iteration 6: exact physical two-sheet cover, associated spin sign line, and Dolbeault normalization

**Date:** 2026-10-12  
**Repository:** `ChangweiZhou/arithmetic-cohomology`  
**Existing branch only:** `jorgenson/branch`  
**Starting head:** `3f35937e44525ca91da321fb4f74c90e338f14c8`  
**Source-edit head before this report:** `d24a97d7bd02896a9243c5b36fb99cd11a89283c`  
**Constraint:** No Lean compilation, Lake build, tests, CI, GitHub Actions, or new branch.

Every new Lean declaration described below is an **UNCOMPILED SOURCE-LEVEL PROOF CANDIDATE**. The status claims are about explicit committed proof sources and mathematical dependency coverage, NOT Lean kernel certification. A static audit does not establish their elaboration correctness.

## Reverse bisection and first remaining mathematical dependency

```
Genuine elliptic Quillen / genus-one a(1)=0 [J09e/J10 OPEN]
 <- TRUE closed spin Dolbeault/Dirac and adjoint on associated line [J09d3 OPEN]
    <- local smooth/Holomorphic spin-associated line, section graph / L² [J09d2t OPEN]
       <- original physical x/y/diagonal 2-sheet covering exact fibres [SOURCE]
       <- associated sign quotient and fibre uniqueness [SOURCE]
       <- sections ↔ physical deck-odd functions (set level) [SOURCE]
       <- actual cover->base normalized-area transfer [SOURCE]
       <- pointwise associated Hermitian fibre norm / L² scaling [SOURCE]
       <- physical closed deck-odd SCALAR Laplacian [iteration 5 SOURCE]
    <- first-order Wirtinger symbol with correct factor FOUR [SOURCE]
       <- original scalar/spin heat Dirichlet and Z_spin(0)=0 [prior SOURCE]
       <- independent first-order symbol Dirichlet and zeta-scale cancellation [SOURCE]
```

This bisection removes the mathematical ambiguity of the physical cover degree and its actual associated sign representation. The next missing object is a **continuous/smooth bundle atlas and L² spin-section space**, not another Fourier parity identity or eta evaluation.

## A. Exact ORIGINAL index-two physical cover

`ForwardSpinCoverExactDeckKernel.lean` uses the Mathlib **actual** finite torsion theorem `AddCircle.nsmul_eq_zero_iff` for `n=2`, rather than inferring cover degree from determinant alone. For the original primitive-cover coordinate maps

```
x:         (u,v) -> (2u,v)
y:         (u,v) -> (u,2v)
diagonal:  (u,v) -> (2u+v,v)
```

the kernel on the real two-torus is EXACTLY `{0,delta_c}`, `delta_c` is nonzero, and the map is onto by explicit real-circle halving. The diagonal x-coordinate equation `2u+v=X` is treated with the original shear.

`ForwardSpinCoverPhysicalExactTwoSheets.lean` transports this result through BOTH independently constructed period-coordinate quotients to obtain the true original complex quotient map

```
P_c : C/Lambda_cover,c -> C/Lambda_base,
P_c([z]_(cover)) = [z]_(base).
```

It proves surjectivity and exact physical fibres

```
P_c(x)=P_c(y) iff x=y OR x=y+delta_c,
delta_c != 0, 2*delta_c=0.
```

The physical deck shift is the original spatial period `1` for x/diagonal and `tau` for y. It constructs an explicit mathematical `exists x` with two distinct points over each original base quotient point. **A topological evenly-covered-neighborhood proof is still separate**; exact set-theoretic degree alone is not an atlas.

## B. GENUINE associated sign line over original base

`ForwardSpinAssociatedSignLine.lean` constructs the involution on the **actual physical covering product** with a complex one-dimensional fibre,

```
(x,v) ↦ (x+delta_c,-v).
```

It proves that the involution squares to identity, establishes its equivalence relation, and constructs the associated total space

```
E_c := (X_cover,c × C) / ((x,v) ~ (x+delta_c,-v)).
```

The projection `E_c -> C/Lambda_base` is descended from the previously constructed genuine covering map and proved well-defined. In each fibre over `P_c(x)`, the representative `[x,v]` has a **unique** complex coordinate `v` once the original cover lift `x` is fixed. The nontrivial deck shift prevents accidental identification of two different `v` coordinates at the same cover lift.

This is a genuine **set-level associated line total space with original base**, not yet a verified continuous/topological complex vector bundle. It is not a Fourier sequence masquerading as a bundle.

## C. Associated sections and actual deck-odd functions

`ForwardSpinAssociatedSections.lean` builds the complex module of functions on the original physical quotient satisfying

```
f(x+delta_c) = -f(x).
```

It constructs genuine set-theoretic sections `s : X_base -> E_c` with projection `pi(s(y))=y`, and proves the two-direction inverse construction

```
associated sign-line sections <-> physical cover deck-odd functions.
```

The proof establishes that `s_f(P_c(x))=[x,f(x)]` is independent of which of the **two proven physical sheets** is chosen, and that the converse evaluation at any physical covering point is unique.

This is a source-level descent equivalence of honest geometric sets. Continuity, differentiability and measurability of the section space remain explicit follow-on tasks.

## D. Original Euclidean cover/base measure and factor TWO

`ForwardSpinCoverPhysicalAreaPushforward.lean` proves the original primitive integer torus map is a continuous surjective group homomorphism, then uses Mathlib's Haar probability uniqueness/pushforward theorem to obtain

```
(P_c)_* mu_cover,normalized = mu_base,normalized.
```

Its independent normalized Euclidean period-cell models were already constructed on the physical cover and on the original base. Their actual physical areas are `2*b` and `b`; hence with the **unnormalized geometric areas**,

```
(P_c)_* dA_cover = 2*dA_base.
```

No target spectral/Quillen norm is assumed.

`ForwardSpinAssociatedSectionL2Norm.lean` descends the actual complex absolute-value norm through the deck sign action:

```
norm([x,v]) = |v|,
norm(s_f(P_c(x)))² = |f(x)|².
```

It proves the normalized section/cover `L²` norm-square change-of-variables equality, and the factor-two identity in genuine unnormalized Euclidean area. The measure-theoretic identity is stated for sections whose BASE squared-norm function is **AEMeasurable**. That is an explicit regularity premise, not an imported desired norm value. Eliminating this premise for actual continuous/smooth sections requires the missing topological associated-bundle atlas.

The norm reconciliation is therefore mathematically sharper than the previous generic Fourier `ell²` identity.

## E. ORIGINAL first-order Dolbeault differential and metric factor FOUR

`ForwardSpinFlatDolbeaultOriginalSymbol.lean` differentiates the actual original plane waves for `tau=a+i*b`, `b>0`, using the Wirtinger operator

```
dbar = 1/2 * [(1-i*a/b)*d/dx + (i/b)*d/dy].
```

Its true half-spin/Floquet Fourier symbol is

```
sigma_dbar(u,v) = (pi/b)*[(a*u-v)+i*b*u],
u=m+epsilon/2, v=n+delta/2.
```

The original scalar eigenvalue satisfies the actual normalization

```
lambda_scalar(u,v) = 4*|sigma_dbar(u,v)|².
```

This rules out incorrectly identifying the scalar Laplacian with the bare `dbar^*dbar` without normalization.

`ForwardSpinDolbeaultSymbolZetaScaling.lean` constructs a separate original Dirichlet series from `|sigma_dbar|²`, proves its positive-frequency comparison with the independently heat-defined original twisted scalar spin zeta on `Re(s)>1`, and derives

```
Z_dbarSymbol(s) = 4^s * Z_spin(s),
Z_spin(0) = 0
=> Z_dbarSymbol'(0) = Z_spin'(0).
```

Thus the factor FOUR does **not change** the determinant for the THREE nontrivial zero-mode-free spin sectors at the **spectral** level. This does not by itself construct the closed geometric `dbar`, its adjoint or a canonical Quillen determinant-line frame.

## Eight newly committed source modules

- `ForwardSpinCoverExactDeckKernel.lean`
- `ForwardSpinCoverPhysicalExactTwoSheets.lean`
- `ForwardSpinAssociatedSignLine.lean`
- `ForwardSpinAssociatedSections.lean`
- `ForwardSpinCoverPhysicalAreaPushforward.lean`
- `ForwardSpinAssociatedSectionL2Norm.lean`
- `ForwardSpinFlatDolbeaultOriginalSymbol.lean`
- `ForwardSpinDolbeaultSymbolZetaScaling.lean`

**Static source-only audit:** eight new files containing 84 declared Lean theorem/definition/structure candidates. No `sorry`, `admit`, `axiom` declarations, declaration name collisions within the set, unbalanced parentheses/brackets or unterminated comments were found. One quotient fibre class rewrite was corrected by static inspection on the same branch. None was compiled or kernel certified.

## Updated remaining gaps for next iteration

| ID | Actual ORIGINAL producer | Status |
| --- | --- | --- |
| J09d2a | Exact original physical two-sheet complex quotient map, nonzero deck, associated sign quotient, unique fibres and section↔odd-function descent | **Source candidate constructed in iteration 6** |
| J09d2b | Normalized covering Haar/Euclidean measure pushforward, physical area factor 2, intrinsic associated line fibre norm and measurable section L² change of variables | **Source candidate constructed**, with explicit regularity premise on base squared-norm |
| **J09d2c** | Original actual topological two-fold covering local trivializations, quotient topology/complex line bundle atlas, continuous/smooth/holomorphic associated sections and automatic measurability | **OPEN — first remaining geometric cut** |
| **J09d3** | Genuine CLOSED original sign-associated spin line `dbar`, its Hilbert adjoint and graph equivalence to the previously constructed physical deck-odd closed Laplacian | **OPEN**, although first-order symbol and spectral factor-four cancellation now have source candidates |
| J09e/J10 | Canonical Quillen/Serre spin determinant line, scalar zero-mode/constant frame normalization and `a(1)=0` | **OPEN** |
| J11–J17 | Proper compact hyperelliptic degeneration, integral homology A/B marking, Fay coordinate, theta characteristic, matched plumbing spectral asymptotics, global Quillen–Faltings, genus-zero and recurrence | **OPEN** |

**Next iteration:** focus on J09d2c — explicit local sections of the true x/y/diagonal quotient map, the associated sign line's *topological* local trivializations and smooth/equivariant section regularity. Then use those sections, the new physical (L²) measure theorem, and the actual first-order symbol to prove the closed `dbar` graph and its adjoint. Do not duplicate eta/Lambert calculations.
