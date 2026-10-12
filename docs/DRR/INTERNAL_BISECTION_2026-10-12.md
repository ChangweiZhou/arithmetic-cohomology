# DRR-internal reverse-bisection log — 2026-10-12

**Repository:** `ChangweiZhou/arithmetic-cohomology`  
**Existing branch:** `codex/drr-branch` (no new branch)  
**Scope:** Algebraic/analytic DRR *internal* gaps after treating Mumford,
Faltings, Wentworth, Jorgenson and other separate workstreams as completed
external interfaces. Their proofs are **not** silently imported or claimed in
this source-only audit. **Lean/lake has not been run during these rounds.**

## Frozen endpoint and method

For every original invertible sheaf L on the projective flat lci arithmetic
curve, the target remains a *canonical integral, metrized* line isomorphism

```
lambda(L)^12 = O(Delta) tensor <omega,omega>
                 tensor <L,L tensor omega^-1>^6
```

with exact base-change and Koszul coherence. No Picard-class equality, freely
rescaled norm, scalar model, or conditional `MetrizedDRRInput` is this endpoint.

Reverse-bisect along these edges:

```
canonical metrized DRR
  = canonical integral algebraic DRR + GAGA + Quillen/BC metric + constants
canonical integral algebraic DRR
  = external canonical Mumford(O) + DRR-native arbitrary-L variation
DRR-native arbitrary-L class variation
  <= the two original determinant CUBE instances (Serre, inverse)
DRR-native arbitrary-L line variation
  = actual determinant pairing maps + signs + base-change compatibility
arithmetic Noether degree
  = fixed original generic scalar + finite lattice defect + infinite norm defect
```

CUBE notation: b(L,M) = lambda(L tensor M) lambda(O) /
(lambda(L) lambda(M)) in Pic(O_K). The isolated conditions are

```
b(L, omega tensor L^-1) = b(L,omega) * b(L,L^-1)
b(L, L tensor L^-1)     = b(L,L)     * b(L,L^-1).
```

These are **not** the DRR conclusion itself; they remain actual cubicity
identities to be constructed for general, especially vertical, L.

## Round 1: finite and infinite arithmetic-degree defects

Commits `29a2617`, `39b669c`.

- Added `RequestProject/DRR/Noether/NodeArithmeticDegree.lean` and an unrun
  transitive-axiom audit.
- Specializes `Noether.Comparison` to the already built
  `Noether.Boundary.boundaryCorrection` and its actual thickness/residue-degree
  formula. Retains a **fixed** comparison scalar and both defects.
- Separately derives the formulas after integral lattice identification and
  after actual isometry.
- Existing `Noether/NodeDiscriminantLine.lean` already supplied a finite node
  product and a conditional Mumford-section numerical formula. This new file
  fills the intermediate finite-vs-infinite-defect bookkeeping; it does NOT
  replace the scheme-global cotangent gluing or produce a canonical section.

**Gap list at Round 1 end:**
D1 arbitrary-L CUBE; D2 canonical integral line isomorphism and coherence;
D3 actual S4/S6-to-analytic GAGA and lattice; D4 true Quillen/Bott–Chern;
D5 normalization and original-map orientation; D6 impossible old degree bridge;
D7 kernel/CI certification.

## Round 2: relative variation bisected at two CUBE identities

Commits `82d858c`, `8505d5d`, `1cc0922`.

- `HorizontalCube/RelativeRR.lean` now has
  `relativeRR_of_two_cube_instances` and
  `relativeRR_tensor_of_two_cube_instances`. No presentation or final
  RR equality is a hypothesis.
- Both proven horizontal cases factor through these two precise missing
  cubicity statements. The background tensor factor is arbitrary.
- `HorizontalCube/TwoCubeReductionAudit.lean` contains unrun axiom checks.

**Gap list at Round 2 end:**
D1 the same two CUBE identities for non-horizontal L; D2 canonical lift/coherence;
D3 GAGA; D4 Quillen/BC; D5 constants; D6 retire inconsistent degree bridge;
D7 certification.

## Round 3: absolute Picard-class consequence after external Mumford

Commits `3986508`, `8bd4c4b`, `54ec1f4`.

- `absoluteRR_of_two_cube_instances_of_mumford` takes the *independent*
  structure-sheaf Pic normalization from Mumford and only the two CUBE
  identities on the DRR side. The conclusion is the full class-level twelfth
  power formula with exponent +6.
- Existing horizontal absolute and background-tensor theorems now consume
  the common two-CUBE reductions instead of duplicate algebra.
- Audit source expanded. No geometric Mumford producer, class-to-line
  upgrade or metric theorem is asserted.

**Gap list at Round 3 end:**
D1 prove two CUBE identities for every L; D2 class-to-canonical-line and
base change; D3 actual analytic GAGA; D4 Quillen/BC; D5 norm constants;
D6 impossible legacy degree bridge; D7 typecheck and transitive audit.

## Round 4: remove a vacuous success indicator and close presentation tensor

Commits `125ff3d`, `ae24262`.

- The existing `IsometryDegreeBridge` asks one fixed degree to equal
  arbitrary nonzero generator-scaled defects, which is impossible even for
  identical metrized lines and scalar 2; see the pre-existing theorem
  `Isometry.no_universal_isometryDegreeBridge`.
- Corrected the **dependency ledger**, so the theorem conditional on this
  impossible structure is no longer counted as a proved Noether endpoint.
  Existing `Noether.Comparison` supplies the legitimate fixed-map degree
  method; the new node-weighted assembly is still unverified source.
- `horizontalPresentationTransport` and `horizontalPresentationTensor`
  explicitly prove the horizontal-presentation class is stable under actual
  sheaf isomorphism and tensor: concatenated signed words and original
  sheaf-tensor isomorphism, no presentation-existence axiom.

**Gap list at Round 4 end:**
D1 two general-line CUBE instances outside the horizontally presented tensor
class; D2 original canonical integral determinant/Deligne maps, functorial
base change and Koszul signs; D3 genuine H0/H1 algebraic/analytic comparison
and S4/S6 lattice; D4 geometric Quillen/Bott–Chern; D5 constants and metric
orientation on the same geometric map; D6 **legacy indicator repaired**, but
all genuine original-line numerical Noether identifications still depend
on D2/D3/D4; D7 unrun typechecking, CI and transitive axiom audits.

## Current remaining-gap register (post Round 4)

| ID | Severity | Mathematical producer still required | Boundary / re-use |
|---|---|---|---|
| D1 | P0 | Prove b(L,omega tensor L^-1)=b(L,omega)b(L,L^-1) and b(L,L tensor L^-1)=b(L,L)b(L,L^-1) on actual arbitrary locally rank-one sheaf | horizontal words, sign and tensor cases covered |
| D2 | P0 | Construct canonical integral variation isomorphisms and coherence; class equalities are insufficient | S4/S6 module determinants, insertion, PairingMaps |
| D3 | P1 | Identify original determinant with holomorphic/Dolbeault H0/H1 and integral lattice, preserving trace and metric | conditional GAGA/Serre transpose and existing analytic cohomology |
| D4 | P1 | Define true cohomological Quillen norms, compare Bott–Chern anomaly on actual surface | heat/zeta spectral determinant constructed, but its attachment open |
| D5 | P1 | Prove Faltings/Deligne/Wentworth constant and 2pi conventions for same actual isomorphism | external calculations assumed complete; DRR transport not completed |
| D6 | P1 | Retire all consumers of impossible scalar-universal degree map, route genuine Noether through a fixed original map | bool ledger corrected; existing Noether.Comparison |
| D7 | P2 | Typecheck all changed source and audit transitive axioms, coherences, whole-branch imports | No compilation or CI performed |

**Next earliest mathematical producer:** CUBE at one new non-horizontal
generator (e.g. vertical divisor), followed by a moving/presentation theorem
sufficient to cover the entire original Picard group. A moving theorem must be
proved for this arithmetic curve, not added as an unrestricted assumption.
In parallel, begin the original canonical determinant-line and Deligne pairing
maps with rigorous signs; class identities are not interchangeable with these.
