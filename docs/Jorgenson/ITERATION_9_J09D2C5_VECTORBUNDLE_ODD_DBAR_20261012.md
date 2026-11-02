# Jorgenson — Iteration 9: original dependent complex sign bundle and closed odd first-order Fourier operator

**Date:** 2026-10-12 (America/New_York).  
**Repository:** `ChangweiZhou/arithmetic-cohomology`.  
**Original branch only:** `jorgenson/branch`.  
**Starting head:** `cf9c500feae01e14bce6f22a8d7b3ab753bfb4b0`.  
**Source-edit head before this report:** `c7e25f066179925f17232187ba017b5e418dc6f5`.  
**Constraint:** NO Lean/Lake compilation, tests, CI, GitHub Actions or new branch.

This is a SOURCE-ONLY mathematical and file audit. All newly added Lean theorems and instances are **UNCOMPILED PROOF CANDIDATES**, not accepted Lean kernel results. No successful Lean elaboration is claimed. In particular, a declared `FiberBundle` or `VectorBundle` source instance is not a certified class instance unless Lean eventually accepts it.

## Reverse bisection

```
Canonical Jorgenson/Quillen genus-one normalization a(1)=0            [J09e/J10 OPEN]
  <- actual geometric closed spin dbar & Hilbert adjoint                [J09d3c OPEN]
      <- compare true smooth sign-line C¹/Sobolev differential graph
         to physical-cover deck-odd first-order spectral closed graph   [J09d3b OPEN]
         <- closed first-order Fourier graph on ACTUAL physical odd L²  [IT9 SOURCE]
            <- original physical cover Fourier basis                   [IT5 SOURCE]
            <- true dbar physical primitive metric symbol              [IT9 SOURCE]
            <- old diagonalGraph closed/finitary core                   [existing SOURCE]
         <- genuine smooth/holomorphic ORIGINAL spin-line sections     [J09d2c6 OPEN]
            <- full complex holomorphic atlas for ORIGINAL torus B     [OPEN]
            <- locally constant ±1 transitions are holomorphic         [IT9 SOURCE]
            <- topological dependent complex VectorBundle              [IT9 SOURCE]
               <- dependent total E→Σ(y,E_y) HOMEOMORPHISM              [IT9 SOURCE]
               <- transport original geometric local trivializations  [IT9 SOURCE]
               <- intrinsic linearity of fibres at ANY physical lift   [IT9 SOURCE]
               <- operator-valued continuous ±1 coord changes         [IT9 SOURCE]
               <- actual continuous dependent sections and L² norms   [IT9 SOURCE]
```

The bisection moves the first missing original producer from `J09d2c5` (dependent topological bundle packaging) to **J09d2c6** (genuine holomorphic base-and-line charts and C¹/C²/Sobolev sections), and from a merely algebraic first-order Fourier symbol to the **closed physical-cover deck-odd first-order spectral operator**. It does NOT yet identify the latter with the actual geometric spin Dolbeault closure or its adjoint.

## A. Genuine dependent total: the same original associated quotient, not a substitute

`ForwardSpinAssociatedDependentTotal.lean` defines the literal dependent total

```
D_c := Bundle.TotalSpace ℂ (fun y : B => E_c,y),
B = ℂ/(ℤ+τℤ),
E_c,y = {t : E_c // π(t)=y},
E_c = (X_cover,c × ℂ)/((x,v)~(x+deck,-v)).
```

It constructs an explicit equivalence between `D_c` and the independently built physical sign-quotient `E_c`:

```
⟨y, ⟨t, π(t)=y⟩⟩ ↦ t,
t ↦ ⟨π(t), ⟨t,refl⟩⟩.
```

The topology on `D_c` is INDUCED from the independently existing original geometric quotient topology, so this equivalence is a genuine `Homeomorph` candidate. The old base projection is unchanged and every original associated complex fibre inclusion is `IsInducing`. The actual underlying line is not replaced by a Fourier multiplier or an eta-valued definition.

## B. Original Mathlib global FiberBundle and complex VectorBundle source

`ForwardSpinAssociatedDependentFiberBundle.lean` transports the already constructed original local sign homeomorphisms and `Bundle.Trivialization ℂ π` through that dependent-total homeomorphism. It gives source proofs that each transported chart has source the actual base preimage of `U_y`, target `U_y×ℂ`, and first coordinate the actual elliptic base projection. The proven family covers the whole original base. Together with the new fibre `IsInducing` theorem it constructs an honest Mathlib `FiberBundle ℂ E_c` **source instance**.

The old fibre vector-space model relied on a pointwise chosen covering lift, so complex linearity under a DIFFERENT local covering sheet was a real additional dependency. `ForwardSpinAssociatedFiberLinearity.lean` proves that every actual lift is the chosen one or its unique deck translate, and the two resulting complex fibre coordinates differ by `v↦-v`. It derives original-class map addition/scalar compatibility and builds a `LinearEquiv ℂ` for ANY original physical lift. No freely supplied frame transformation or desired norm constant occurs.

`ForwardSpinAssociatedDependentChartLinearity.lean` identifies the actual dependent Mathlib chart coordinate on each fibre with the inverse of the original physical first-sheet `LinearEquiv`, then produces the fibrewise `Trivialization.IsLinear ℂ` **source instance**. `ForwardSpinAssociatedDependentVectorBundle.lean` identifies the genuine dependent `Trivialization.coordChangeL` with multiplication by the already independently constructed original physical-deck sign `g_ij(z)=±1`, proves operator-valued continuity on the true overlap, and assembles a Mathlib `VectorBundle ℂ ℂ E_c` **source instance**. No `VectorBundle` kernel certification exists because compilation is forbidden.

## C. True dependent continuous sections and Hermitian area norm

`ForwardSpinAssociatedDependentSections.lean` constructs continuous geometric sections `s : B→D_c` satisfying `proj(s(y))=y`, and proves a source-level equivalence with the previous original sign-associated continuous quotient sections. The equivalence transports the actual total-space homeomorphism, so it does not make a discontinuous global choice of a physical covering lift.

The intrinsic fibre norm remains the original physical sign quotient `|[x,v]|=|v|`. The new dependent squared fibre norm is continuous, allowing the original normalized and physical Euclidean L² change-of-variables formulas to be applied to genuine continuous dependent sections without adding a fresh measurability premise. The OLD physical unnormalized area factor of TWO is retained; it is not normalized away in the Quillen calculation.

## D. Actual local sign transitions preserve holomorphic coefficients

`ForwardSpinAssociatedHolomorphicTransitions.lean` takes any continuous local complex parameter map `φ:ℂ→U_i∩U_j`. From the independently constructed clopen covering-sheet partition, the true physical sign `g_ij∘φ` is locally constant, hence holomorphic with complex derivative zero. Its square is exactly one, and the source proves

```
Differentiable ℂ (g_ij∘φ * f) ↔ Differentiable ℂ f.
```

This supplies a genuine analytic flat spin-line transition law, not a new unproved theta/Quillen identity. **It is NOT a globally constructed holomorphic `ℂ/(ℤ+τℤ)` manifold atlas**: the latter and the associated-line `HolomorphicSection`/`ContMDiff` interface remain separate original geometric source producers.

## E. Original-cover closed first-order Dolbeault SPECTRAL graph and odd restriction

`ForwardSpinCoverPhysicalDolbeaultFourier.lean` defines the first-order original physical-cover Fourier symbol from the actual previously differentiated Wirtinger symbol and true primitive length `L_c=2,1,2`:

```
sigma_phys,c(k) := sigma_dbar(tau_reduced,c;k) / L_c.
```

It derives the exact physical cover normalization

```
4 * |sigma_phys,c(k)|² =
  spinDoubleCoverIndexEigenvalue(c,a,b,k).
```

The source uses the independently constructed physical Euclidean quotient Hilbert basis and existing closed diagonal-graph theorem to construct a DENSELY DEFINED CLOSED first-order Fourier spectral partial operator `Dbar_phys,Fourier` on ACTUAL `L²(X_cover,c)`, whose graph equals the finite original Fourier eigenpair span closure.

`ForwardSpinCoverPhysicalOddDolbeaultFourier.lean` proves that this graph commutes with the ACTUAL geometric deck translation, using the existing original physical Fourier mode eigencharacter. It restricts the graph to the independently constructed closed geometric odd Hilbert subspace

```
L²_odd(X_cover,c) = {f : L²(X_cover,c) | deck(f)=-f}
```

and constructs a genuine closed first-order FOURIER operator there. Its graph is defined as the true restricted physical-cover graph and its closedness derives from the full spectral graph; no spin determinant formula enters that definition.

**This is still NOT the genuine geometric `C¹` spin-associated line `dbar` closure.** The map between smooth/weakly differentiable associated sections and the physical deck-odd Hilbert subspace must be constructed, and the first-order differential graph must be proved equal to its Fourier closure. Its Hilbert adjoint, `dbar* dbar` comparison, compact Quillen metric, and Serre frame remain open.

## Nine new source modules

1. `ForwardSpinAssociatedDependentTotal.lean`
2. `ForwardSpinAssociatedDependentFiberBundle.lean`
3. `ForwardSpinAssociatedFiberLinearity.lean`
4. `ForwardSpinAssociatedDependentChartLinearity.lean`
5. `ForwardSpinAssociatedDependentVectorBundle.lean`
6. `ForwardSpinAssociatedDependentSections.lean`
7. `ForwardSpinAssociatedHolomorphicTransitions.lean`
8. `ForwardSpinCoverPhysicalDolbeaultFourier.lean`
9. `ForwardSpinCoverPhysicalOddDolbeaultFourier.lean`

**Static source-only audit:** 59 new declarations, with no explicit `sorry`, `admit`, `axiom`, internally duplicated declaration names, unbalanced brackets, or unterminated comments. Pinned-Mathlib import existence check found one nonexistent `Mathlib.LinearAlgebra.Basic` import, which was REMOVED from `ForwardSpinAssociatedFiberLinearity.lean` in the same original branch. All 18 remaining distinct Mathlib import paths exist at `v4.28.0`. None of these static checks establishes source elaboration or theorem certification. No Lean/Lake/CI/Actions was run.

## Exact remaining mathematical gaps after iteration 9

| ID | Original mathematical producer | Status |
| --- | --- | --- |
| J09d2c5a | Actual sign-associated quotient ↔ dependent `Bundle.TotalSpace` homeomorphism, genuine original geometric fibre inclusion, global Mathlib `FiberBundle` | **UNCOMPILED SOURCE CANDIDATES constructed** |
| J09d2c5b | Arbitrary physical lift complex linearity; genuine dependent `Trivialization.IsLinear`, operator-valued ±1 coord-change continuity and global Mathlib `VectorBundle` | **UNCOMPILED SOURCE CANDIDATES constructed** |
| J09d2c5c | True original dependent continuous sections, intrinsic Hermitian norm, local analytic ±1 transition holomorphicity | **UNCOMPILED SOURCE CANDIDATES constructed** |
| **J09d2c6** | True ORIGINAL elliptic complex manifold charted/holomorphic quotient atlas; holomorphic flat line-bundle/section sheaf, Sobolev C¹/C² and smooth section domain, including actual local Wirtinger operator attachment | **OPEN — first remaining GEOMETRIC cut** |
| J09d3a | Actual physical covering first-order spectral Fourier symbol with 4*normSq=scalar, closed densely-defined full spectral graph and closed deck-odd restriction | **UNCOMPILED SOURCE CANDIDATES constructed** |
| **J09d3b** | Prove original smooth/spin-line C¹/W¹,² differential graph equals actual closed deck-odd Fourier `dbar` graph by a geometric L² unitary, with physical/base area normalization; construct its Hilbert adjoint and prove `4*dbar^*dbar` equals original scalar deck-odd Laplacian | **OPEN — first remaining ANALYTIC cut** |
| J09e/J10 | Canonical spin cohomology, Serre frame, Quillen norm with zero-mode and universal constants, true genus-one `a(1)=0` | **OPEN** |
| J11–J14 | Proper compact genus-two geometry, integral marking, periods/theta characteristics, matched plumbing scalar/spin heat/zeta degeneration | **OPEN** |
| J15–J17 | Global Quillen/Faltings curvature/metric, genus-zero determinant and genuine one-node recurrence/bosonization-DRR comparison | **OPEN** |

### Next iteration bisection protocol

1. Read original current branch and live ledger. Stay on `jorgenson/branch`; no compilation or CI.
2. Work on **J09d2c6**: construct the original complex-plane quotient map `ℂ→ℂ/(ℤ+τℤ)` as a complex manifold local charted covering, and prove that associated sign-line local frames are holomorphic in the genuine complex coordinate. Do not infer holomorphic bundle structure from continuity alone; use the new actual locally constant transition cocycle.
3. In parallel cut **J09d3b**: attach first-order differentiable `dbar` to genuine associated smooth sections; use the actual original Euclidean section L² map to the physical deck-odd L², prove C¹ graph diagonalization and finite Fourier core density, and identify its closure with the new closed Fourier odd graph. Then construct the genuine adjoint and `4*dbar^*dbar` scalar comparison.
4. After actual operator comparisons, pursue original Quillen/Serre frame normalization **J09e/J10**, then compact plumbing J11–J17.
5. Append all source changes and the actual remaining gap list every iteration. Continue to distinguish mathematical source candidates from Lean kernel-checked proofs.

