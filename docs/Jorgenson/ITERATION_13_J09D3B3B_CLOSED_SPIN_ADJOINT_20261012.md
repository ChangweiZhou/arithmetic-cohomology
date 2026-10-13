# Jorgenson — Iteration 13: geometric C² spin-section Hilbert graph and genuine unbounded adjoint

**Date:** 2026-10-12, America/New_York  
**Repository:** `ChangweiZhou/arithmetic-cohomology`  
**Existing original branch only:** `jorgenson/branch`  
**Starting branch head:** `e7e73695cb05b48be0c25ca52fa4ae72cd935db5`
**Audited final Lean source-edit head:** `b849b03ea9840b2fdefe7500de13b6cbdb1ce68f`  
**Execution constraints:** NO Lean/Lake compilation, tests, GitHub Actions/CI or new branches.

**Important certification distinction:** Each added Lean declaration is an **UNCOMPILED SOURCE-LEVEL CANDIDATE**. A static lexical audit and pinned Mathlib import checks do not establish elaboration, tactic termination, types or Lean kernel correctness. Do NOT describe the theorems below as certified without later user-authorized compilation.

## Critical-path bisection

```
True elliptic Quillen/Serre constant a(1)=0                        [J09e/J10 OPEN]
  <- actual spin Dolbeault complex with canonical norm/frames      [OPEN]
    <- independent OLD scalar physical-cover graph comparison
       4*dbar†dbar = closed original deck-odd scalar Laplacian     [J09d3b3b2b OPEN]
       <- genuine associated-sign HILBERT adjoint D†              [ITER 13 SOURCE]
          <- dense domain of associated first-order D            [ITER 13 SOURCE]
             <- dense FULL physical Fourier domain                [PRIOR SOURCE]
             <- continuous, surjective odd deck projection       [ITER 13 SOURCE]
             <- ORIGINAL geometric Borel section unitary         [ITER 12 SOURCE]
          <- adjoint action D† mode = conj(sigma)*mode             [ITER 13 SOURCE]
             <- true independent full-graph Fourier coefficient   [PRIOR SOURCE]
       <- actual closed associated-sign HILBERT dbar graph D      [ITER 13 SOURCE]
          <- closure of RAW geometric physical-cover odd C² graph[ITER 11 SOURCE]
          <- original physical odd <-> associated sign L² unitary [ITER 12 SOURCE]
          <- actual pairwise graph homeomorphism U×U               [ITER 13 SOURCE]
       <- intrinsic elliptic-local C¹/C²/Sobolev spin dbar
          identification with the transported D                   [J09d3b3b1c OPEN]
          <- genuine holomorphic quotient/line atlas              [J09d2c6b OPEN]
          <- continuous local covering coefficients and
             exactly +/-1 flat frame transitions                   [ITER 13 SOURCE]
    <- proper compact marked genus-two plumbing/metrics           [J11-J17 OPEN]
```

This bisection deliberately keeps **three different levels distinct**: a C² geometric first-order differential on the ACTUAL physical complex cover, its closure as a geometric *measured* associated-sign-section Hilbert operator, and a globally chartwise-holomorphic spin-line Dolbeault operator on smooth/Sobolev sections. This iteration supplies source candidates for the SECOND, and for the genuine Hilbert adjoint of that closed operator. It does **not** prove the THIRD.

## A. Pairwise Hilbert graph transport from physical C² differentiation

`ForwardSpinAssociatedGeometricC2GraphTransport.lean` starts from two independently constructed objects, without circularly defining either by the other:

1. The old actual raw C² graph of physical-cover differentiable functions and their literal Wirtinger derivatives, which Iteration 11 gives closure equal to the independently built closed physical odd Fourier first-order graph.
2. The old REAL original-cover Borel measured unitary from Iteration 12,
```
  U_c : L²_odd(X_cover,c) ≃ₗᵢ[ℂ] L²(B,E_sign,c).
```

It constructs an explicit product HOMEOMORPHISM `U_c×U_c`, and maps BOTH entries of every genuinely differentiated physical-cover C² graph pair into the original elliptic associated-sign Hilbert section space. The new RAW associated-sign C² graph is the **image of the previously differentiated C² graph**, not a name for the desired spectral graph. The separately transported CLOSED graph is defined independently as the image of the old physical closed operator graph.

The source proves the independent inclusion of the C² graph in the closed graph, closedness under `U_c×U_c`, and the exact closure source theorem

```
  closure( U_c×U_c(Graph(dbar_original_physical,C²_odd)) )
     = U_c×U_c(Graph(physical_odd_closed_first_order_dbar)).
```

This is **Hilbert graph transport**, NOT YET a proof that an independently constructed chartwise original spin-section C¹ differential has precisely that closure.

## B. A single-valued CLOSED original associated-section Hilbert operator

`ForwardSpinAssociatedClosedDolbeaultFromC2.lean` constructs a COMPLEX SUBMODULE of `L²(B,E_sign)×L²(B,E_sign)` as the inverse image under `U_c.symm×U_c.symm` of the OLD independently closed physical odd first-order graph. The source proves the real complex-linearity, graph closedness, and single-valuedness by transporting the independently constructed original physical operator's known graph uniqueness.

The resulting actual **partial linear map** `originalSpinAssociatedClosedDolbeaultOperator` on the measurable original associated line has closed graph, and the transported RAW original geometric C² graph is a core:

```
  closure(associated_section_C²_geometric_graph)
    = graph(originalSpinAssociatedClosedDolbeaultOperator).
```

The operator is tied to ordinary derivatives through the independent old C² core. The missing mathematical comparison remains **J09d3b3b1c**, constructing the intrinsic local holomorphic/Sobolev spin-section differential without just defining it by unitary transport.

## C. DENSITY of the actual original physical odd operator domain

`ForwardSpinCoverPhysicalOddDolbeaultDense.lean` handles a subtle analytical requirement: a densely-defined first-order operator on full physical covering L² need not be densely defined after arbitrary restriction to a closed subspace. Here there is a genuine commuting deck involution.

For EVERY graph pair `(f,g)` in the OLD full physical first-order Fourier graph, the true deck-odd Hilbert projection

```
  P_-(f) = (f-Deck(f))/2
```

is complex-linear, continuous, and sends that pair to a graph pair `(P_-f,P_-g)` in the actual closed odd first-order graph. It therefore maps the already independently proved **dense full operator domain** into the odd operator domain. Its map into the odd Hilbert space is surjective because `P_-(f)=f` for odd f. By continuity, the image of a dense set is dense under this surjective projection.

Thus the source proves **the independently constructed physical odd closed operator is DENSELY DEFINED**, not from closedness alone.

## D. Dense genuine associated-section operator and STANDARD Hilbert adjoint

`ForwardSpinAssociatedClosedDolbeaultAdjoint.lean` transfers that independent physical odd density across the original measured sign-section unitary `U_c`, proving the associated-section closed operator has dense domain.

Before calling Mathlib's **existing** `LinearPMap.adjoint`, it also supplies an explicit `CompleteSpace` instance for the ORIGINAL associated-sign section L² submodule, derived from its previously proved closedness inside the complete measured `Lp` space. Only after the density and completeness prerequisites does it construct the genuine maximal unbounded Hilbert adjoint. The adjoint domain is characterized by boundedness/continuity of the functional

```
  x ↦ inner_ℂ(y, D x)
```

on the true dense operator domain. Source theorems include the proper domain criterion, the **full Green identity** on the two legitimate unbounded domains,

```
  inner_ℂ(D x,y) = inner_ℂ(x,D† y),
```

and closedness of `D†`, via pinned Mathlib's `LinearPMap.adjoint_isFormalAdjoint` and `adjoint_isClosed` theorems. This is **not** an independent arbitrary prescribed adjoint Fourier multiplier.

## E. True Hilbert adjoint action on the ACTUAL original spin-odd modes

`ForwardSpinAssociatedDolbeaultAdjointModes.lean` forms true section Hilbert vectors `v_p = U_c e_p` from the independently geometric/deck-odd ORIGINAL physical-cover Fourier basis and the previously constructed measurable sign-line unitary.

Each `v_p` belongs to the closed original sign-section first-order graph with actual independently differentiated physical Wirtinger symbol `σ_p`. Because the source graph was independently transported from the REAL physical Fourier Hilbert graph, EVERY closed pair `(f,g)` satisfies

```
  inner_ℂ(v_p,g) = σ_p * inner_ℂ(v_p,f).
```

This is the complete adjoint-domain pairing equation, not an assertion only on finitely many test modes. It proves the domain of the genuine maximal Hilbert adjoint contains `v_p`, and Mathlib's uniqueness theorem for the DENSELY DEFINED operator gives the independent source endpoint

```
  D† v_p = conj(σ_p) * v_p .
```

The independently differentiated metric identity `4|σ_p|²=λ_scalar,p` remains available from the prior physical-cover modules. **This is a modewise adjoint result, NOT yet an equality of maximal operator-composition domains or graphs** `4D†D` and the original closed odd scalar Laplacian.

## F. Real geometric local-frame coefficient comparison

`ForwardSpinAssociatedLocalCoefficientSections.lean` constructs, for every ORIGINAL continuous physical-cover deck-odd function f and every ACTUAL local physical covering chart `U_i`, its real continuous local spin-line coefficient

```
  f_i(y) = f(sheet_i(y)).
```

It proves the real associated geometric section reconstructs **pointwise** from the physical first-sheet frame and this coefficient, and over original chart overlaps

```
  f_i(y)=g_ij(y)*f_j(y),  g_ij(y)∈{+1,-1},
  |f_i(y)|=|f_j(y)|.
```

These are constructed from the true original covering sheets, previously proved deck-odd condition and independent locally constant unitary sign transition. They do **not** install missing smooth/holomorphic atlases or C¹/Sobolev section differentiation. They isolate exactly the local coefficients and transition compatibility those further constructions must differentiate.

## Six new committed Lean modules

1. `ForwardSpinAssociatedGeometricC2GraphTransport.lean`
2. `ForwardSpinAssociatedClosedDolbeaultFromC2.lean`
3. `ForwardSpinCoverPhysicalOddDolbeaultDense.lean`
4. `ForwardSpinAssociatedClosedDolbeaultAdjoint.lean`
5. `ForwardSpinAssociatedDolbeaultAdjointModes.lean`
6. `ForwardSpinAssociatedLocalCoefficientSections.lean`

**Static source-only audit:** 37 declaration candidates, no `sorry`, `admit`, new `axiom`, duplicate names inside the six files, unbalanced brackets/strings or unterminated comments. All seven distinct Mathlib imports exist at pinned `v4.28.0`. Minor text-source corrections replaced an unnecessarily named adjoint-domain theorem application by definitional equality, and replaced fragile inner-product rewriting with explicit genuine-unitary calc chains. NO Lean/Lake compilation, no proof elaboration, no CI/Actions/tests.

## Exact remaining gaps after Iteration 13

| Gap | True ORIGINAL mathematical producer | Status |
| --- | --- | --- |
| J09d3b3b1a | Genuine original physical C² first-order graph transported in BOTH entries through independently measured original associated sign-section Hilbert unitary; RAW geometric graph closure equals independently transported physical closed graph | **NEW UNCOMPILED SOURCE CANDIDATES** |
| J09d3b3b1b | Single-valued closed first-order partial linear map on actual original sign-associated Hilbert L² with transported C² geometric core | **NEW UNCOMPILED SOURCE CANDIDATES** |
| J09d3b3b2a | Prove physical odd operator dense by physical deck projection of full dense domain; transport density to measured sign-section L²; construct Mathlib genuine maximal Hilbert adjoint, domain criterion, Green pairing and closedness | **NEW UNCOMPILED SOURCE CANDIDATES** |
| J09d3b3b2a′ | Genuine adjoint on original spin odd geometric Hilbert Fourier modes: `D† v_p=conj(σ_p)v_p` | **NEW UNCOMPILED SOURCE CANDIDATES** |
| J09d3b3b1c | Independently construct and prove equality with the transported closed operator of the ACTUAL base-sign-line local holomorphic/C¹/C²/W¹,² Dolbeault differential using genuine original complex charts and line frames. Continuous frame coefficient and ±1 overlap laws alone do not establish first-order derivative/domain compatibility. | **OPEN — FIRST GEOMETRIC/ANALYTIC GAP** |
| **J09d3b3b2b** | Prove equality of the FULL maximal unbounded composite operator graph `4 D†D` with the independently constructed old physical scalar closed odd Laplacian (via the true section Hilbert unitary), including matching domains, factor-four metric and zero-mode normalization. Modewise eigenvalue equality alone does not suffice. | **OPEN — NEXT CRITICAL OPERATOR CUT** |
| J09d2c6b | Globally install original complex quotient disk charts as genuine Mathlib complex `ChartedSpace`/`IsManifold`, construct holomorphic associated sign-line vector bundle and actual smooth and W¹,² section carriers. | **OPEN** |
| J09e/J10 | Genuine spin cohomology, canonical Serre/Quillen determinant line and normalization, zero-mode frame and elliptic `a(1)=0`. | **OPEN** |
| J11–J14 | Proper compact marked genus-two degeneration, true period/characteristic transport and matched scalar/spin spectral plumbing. | **OPEN** |
| J15–J17 | Original global Faltings/Quillen metric and curvature, genus-zero spectral determinant, one-node recurrence/final isometry. | **OPEN** |

### Next iteration critical path

1. Prioritize **J09d3b3b2b**: prove the FULL composition graph of the newly constructed genuine Hilbert adjoint `D†` and closed associated sign-section `D` equals `(1/4)` times the independently existing old physical CLOSED odd scalar graph. This requires a domain theorem, not just the source modewise eigenvalues. Work from the genuine original odd Fourier basis, graph closure and dense finite-core, retaining factor four and metric conventions.
2. In parallel **J09d3b3b1c / J09d2c6b**: build actual original elliptic complex manifold atlas from the proved quotient disk charts, differentiable local original associated-line sections, then construct their intrinsic Dolbeault operator and prove its graph closure equals the transported C²-core operator. Continuous frame coefficients and locally constant signs have source coverage; differentiability across genuine charts is OPEN.
3. Only after the entire geometric operator/adjoint/scalar and canonical metric comparison, pursue J09e/J10 Quillen/Serre and elliptic `a(1)=0`. Keep J11–J17 compact/globally marked degeneration and spectral/Faltings recurrence distinct.
4. Append next source and remaining-gap entries to the cumulative ledger EVERY iteration. No Lean/Lake/tests/CI/Actions or new branches. UNCOMPILED sources are NOT Lean-kernel certification.
