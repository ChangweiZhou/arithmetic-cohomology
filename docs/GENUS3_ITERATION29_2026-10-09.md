# Iteration XXIX: concrete singular-fibre census for the moduli-degree proposal

## Scope and selection

The user's proposal interprets 3,26,10 and -68 as geometric intersection degrees for `t²(XZ-Y²)²-(X⁴+Y⁴+Z⁴)`. The established code already proves the weighted octic branch test, scalar residue derivative comparison, free-frame determinant transition and Petri determinant. Repeating `12*3-26=10` would not prove the geometric interpretation. This checkpoint instead fills a concrete missing producer: complete singular-point equations and exact point counts on the projective coordinate charts, with actual Hessians and transverse parameter directions.

The conversational proposal is recorded as an explicitly labelled excerpt in `docs/Parshin/sources/iteration-twenty-nine/proposal.md`; it is not presented as an unchanged copy of the full message.

## New Lean results

`ChartClassification` constructs the actual multivariate quartic polynomial and computes its three partial derivatives on `Z=1`. Euler's identity proves that vanishing of these partials implies the curve equation. The complete equivalence is

```
x^4=1 and either
  y=0, n*x^2=2,
or
  y≠0, y^2=-2*x^3, n*(x^2+2)=2.
```

This gives the finite-chart singular values `n=2,-2,2/3`. Independently, the actual partials at `Z=0,Y=1` force `X=0,n=1`. The smoothing derivative in the parameter t is proved nonzero when `n=t²` at every finite-chart singular point, and at the infinity point when `t²=1`.

`NodeCensus` builds actual root finsets from `X²-c`, proves their two-element cardinality using separability and algebraic closure, and constructs finite packets of pairs. The six-point packet is the disjoint union of two axis points and four paired points. These are proved equal to the sets satisfying the singular equations, rather than assigned cardinalities. The resulting finite-chart set cardinalities are six for n=2, two for n=-2, and four for 3n=2. There is no finite-chart point for n=1; its infinity-chart singular set has cardinality one. All statements hold over any algebraically closed field of characteristic zero.

`NodeHessian` computes the Hessian determinant from actual second polynomial partials. On axis points it is `64x`; on paired points with `x²=1` it is `-(128/3)x`; on paired points with `x²=-1` it is `128x`. Each is proved nonzero at every finite-chart singular point. The actual X,Z Hessian at `[0:1:0]` is -4. These are the concrete nondegenerate quadratic tests underlying the node claim; a completed local-ring ordinary-node isomorphism is not constructed here.

`ParameterDivisor` constructs the rational polynomial

```
(t²-2)^6 (t²-1) (3t²-2)^4 (t²+2)^2
```

and proves degree 26. The four parameter root sets each have two distinct roots, and root sets with different squares are disjoint. Their factor derivatives are nonzero at the roots. The exponents come from the verified point packets; identification of this polynomial's Cartier pair with the stable-boundary pullback still requires the global family and the local node-to-boundary theorem.

## Classical relations and the remaining realization gap

[Esteves, The stable hyperelliptic locus in genus 3](https://arxiv.org/pdf/1310.5561), Theorem 1, gives `[H₃]=9λ−δ₀−3δ₁`; Section 4 recalls `κ₁=12λ−δ₀−δ₁`. These are standard geometric relations. This reference audit does not instantiate their moduli-stack Picard groups or pullbacks in Lean.

The numbers 3,26,10 and -68 follow on paper once the same actual stable family supplies the Hodge degree, stable boundary and hyperelliptic intersection. The current repository has not constructed that complete producer. In particular:

- The weighted-Proj family and chart gluing, properness, flatness and stability over P¹_Q still need realization for this symmetric quartic.
- The free residue frames must be identified with the actual relative dualizing direct image, including global section generation and cohomology/base change. Existing residue scaling does not itself prove an isomorphism to O(1)^3.
- Nonseparating nodes require the component/dual-graph analysis. A finite singular-point census alone does not prove `δ₁=0`.
- The weighted Petri determinant gives a transverse presented-module zero at s=0; identifying its global divisor with the hyperelliptic pullback requires the geometric multiplication map and canonical lattices.
- An algebraic degree identity does not imply `W(C_N)-3D(C_N)=-68 log N+O(1)`. The finite and infinite metric/model comparisons remain independent obligations.

Thus no theorem of actual Hodge degree 3, moduli self-intersection 10, or arithmetic asymptotic is claimed by this gate. No new structure is used to assume those desired conclusions. The earlier p-adic presented Petri index checkpoint does not change a rational geometric intersection degree: identifying integral lattice corrections remains separate.

## Verification

The reproducible gate is `python3 scripts/check_genus3_iteration29.py`. It freezes the local Lean import closure, archive, configuration and compiler wrappers; scans for forbidden proof shortcuts; builds an exhaustive public/private/generated declaration audit; and allows only `propext`, `Classical.choice`, `Quot.sound`. The focused build log and machine-readable receipt accompany this report. No full-repository build is claimed.

Final gate: **passed**, 3,112 focused Lake jobs; **75 declarations** across four producer modules (23 + 30 + 12 + 10), including generated/private declarations. Recursive audit found only `propext`, `Classical.choice`, `Quot.sound`. All eight local Lean files in the frozen import closure stayed unchanged; no forbidden proof-shortcut tokens were found.
