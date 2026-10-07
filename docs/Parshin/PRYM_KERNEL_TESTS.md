# Kernel determinant bridge and boundary tests

This iteration addresses the proposed convergence strategy: construct a genuine determinant comparison where possible, and test the combined kernel budget in separating, banana and K4 degenerations. It proves new algebraic objects and metric calculations. It does not compute the global arithmetic degree of an actual Prym kernel and does not prove the proposed BMY inequality.

## What is proved in Lean

| Module | Proved result | Geometric limitation |
|---|---|---|
| SplitDeterminant | The actual kernel/image sequence splits when its image is projective. Its top-exterior tensor comparison is independent of the section and both local frames. All transition factors and the kernel-first generator are computed. | Free frames are local data. Global sheaf gluing, identification with actual Prym cohomology, Hermitian compatibility and arithmetic degree transport are not constructed. The image is the unsaturated range, not the full target. |
| MetricDependence | For a fixed integral split projection, the actual induced kernel Gram, least-lift quotient Gram, determinant comparison cost and combined budget are computed. The budget is unbounded among positive Hermitian metrics even when the finite cokernel and full comparison cost vanish. | This disproves a metric-independent linear algebra implication. These arbitrary metrics are not asserted to be geometric Prym Hodge metrics. |
| FS2Lattice | The four-edge cover-chain kernel, deck action, invariant quotient and entire integral anti-eigenspace are constructed over Z. The anti-cycle image has actual cokernel Z/2 in the character quotient. Coedge determinant is 2, Smith matrix is diag(2,1), and the energy Gram determinant is 4 l1 l2. | Realizing this graph lattice as the torus character lattice of an actual family is not constructed. Polarization conventions still need an actual geometric comparison. |
| BananaSections | Arbitrary-node residue-matching coordinates and ranks; two-node ordinary quadratic-product rank from leading coefficients in an integral domain; actual zero mixed products and rank-two squares for separately supported ramified sections. | The normalization residue isomorphisms and the elliptic root/section constructions are geometric inputs not produced by this module. |
| BananaGhost | An explicit pair of commuting ghosts, its simultaneous character frame and character census (125,16,16,32). Both individual negative margins are 48, and the framed two-node adjunction determinant is t1^24 t2^24. | This is an actual representation and invariant-lattice model. Its identification with the geometric banana root packet, including characteristic two, is not proved. |
| K4Packet | Three explicit four-cut matching kernels have rank two. Their actual component-coordinate products have zero mixed term. Six selected squares assemble into a bijective six-coordinate packet, with genuine matrix determinant -1. | The six-coordinate target is a model. Sign-node double-pole vanishing, ordinary-node coefficient identification and nonzero frame factors must be proved for the geometric roots. No metric normalization follows just from this determinant. |
| BoundaryProfiles | Exact grade censuses, ranks and determinant/log norm formulas for coordinate banana and K4 models, including the symmetric quotient metric's middle coefficient 1/2. Actual adapted source Gram matrices and Schur quotients give the determinant factorization; normalized source/quotient limits imply the kernel limit. | The toric census and target grades must be identified with geometric filtrations before these are family asymptotics. |

The companion chat completed the separating-coordinate and analytic package, documented in [PRYM_SEPARATING.md](PRYM_SEPARATING.md). Its full geometric Hodge producer and prescribed-target metric estimate remain open. That report is retained unchanged.

## The combined budget is the right test

Write dE, dK and dF for determinant degrees, and ellM for the full comparison cost, including its metric term. With the actual induced kernel metric, the determinant identity gives

    ellM + (61/63) dE - dK = dF - (2/63) dE.

The packet multiplication still matters for proving the comparison and evaluating its terms. But, with source and prescribed target fixed, changing that map alone cannot change the expression on the right. Testing just dK while omitting ellM can give a misleading verdict.

`MetricDependence` makes this concrete for the integral projection [I_r,0]. Put scalar source Gram blocks u I_r and v I_s and prescribed target Gram w I_r, where u,v,w are positive. The actual kernel Gram is v I_s, and the quotient Gram is u I_r. The full comparison is r/2 log(u/w), while the combined budget is

    B = r/(2(r+s)) [r log u + s log v] - r/2 log w.

For r=6, s=183,

    B = (2/21) log u + (61/21) log v - 3 log w.

Even with the actual quotient metric w=u, the comparison cost is zero but

    B = rs/(2(r+s)) log(v/u).

Taking u=w=1 and letting v grow proves unboundedness while the integral map stays surjective and its cokernel stays zero. Common scaling cancels exactly. Therefore projectivity, metric positivity and an isometric determinant exact sequence alone cannot imply the desired bound. A restriction supplied by actual geometric Hodge metrics is essential. This is not a counterexample to the geometric kernel bound or to arithmetic BMY.

## Boundary calculations: conditional geometric interpretation

Fix the pointed normalization and root-gluing data over C, and approach along a fixed positive ray of node logarithmic lengths L_i=a_i L. The following table records the proposed filtrations. A grade j coordinate has norm of order L^(j/2). The displayed Gram exponent is the weighted grade sum. The coordinate determinant calculations are formalized; identifying their bounded nondegenerate residual Gram matrices with actual families remains unproved here.

| Test | Source grades (0,1,2) | Quotient target grades | Kernel grades | Gram exponents E/Fquot/K | Pure archimedean budget coefficient of log L |
|---|---:|---:|---:|---:|---:|
| Separating, genus 1 + genus 2 | (99,45,45) | (4,1,1) | (95,44,44) | 135 / 3 / 132 | +9/14 |
| Banana, genus 1 + genus 1, two nodes | (111,12,66) | (4,0,2) | (107,12,64) | 144 / 4 / 140 | +2/7 |
| Rational trivalent K4 | (0,0,189) | (0,0,6) | (0,0,183) | 378 / 12 / 366 | 0 |

The complete archimedean expression retains -psi, where

    psi = log ||det F||prescribed - log ||det F||quotient.

No bound on psi is proved. Residual determinant terms are also retained in the Lean formulas; declaring them bounded requires the geometric limit theorem. Equal-rate arithmetic model tests are not global arithmetic degree computations.

### Banana: why the ramified packet matters

Here is a paper-level derivation, using standard normalization, root-counting and Riemann–Roch facts. It is not an end-to-end Lean construction of the elliptic curves or covers.

The 32 ordinary labels include the identity. Eighteen have nontrivial restrictions to both elliptic components and two gluing choices; twelve have exactly one nontrivial restriction; the remaining nonidentity label is the Wirtinger case. Their proposed Prym toric ranks are respectively 2,1,0. The other 32 labels ramify at both nodes: each elliptic component has four square roots of the node divisor, with two gluing choices. Their anti-invariant graph rank is zero. Thus the nonzero-root toric census is (33,12,18) in ranks (0,1,2).

For a rank-two Hodge block, toric ranks 0,1,2 contribute symmetric-square grades (3,0,0), (1,1,1), (0,0,3). Summing gives (111,12,66).

The target grade needs more than ordinary residue squares. On either elliptic component X with node points p,q, a ramified root L has L^2=O(p+q) and degree 1. Its one-dimensional section space has a section vanishing at R_L, with 2R_L linearly equivalent to p+q. Distinct roots give distinct R_L. Their square sections have distinct double-zero divisors, so are not proportional in the two-dimensional quadratic-differential space H0(K_X^2(p+q)). Two such squares therefore span that space. The two components contribute four bounded target directions, including the simple-pole directions. Ordinary both-nontrivial roots supply the two independent node double-pole coefficients. This yields the proposed target grades (4,0,2).

Ordinary mixed products generally do not vanish, since both sections live on the same integral component. The rank-three theorem in `BananaSections` retains this distinction. Separately supported ramified mixed products do vanish. Ignoring ramified squares would incorrectly assign logarithmic growth to target directions already detected by bounded sections.

The FS2 lattice test is another warning against using rational ranks alone: the integral anti-cycle lattice and character quotient have index two. [Casalaina-Martin–Grushevsky–Hulek–Laza, §6.2, equation (6.2)](https://arxiv.org/pdf/1403.1938) explicitly use the invariant quotient and display the rank-two coedges (2,1),(0,1). The Lean calculation constructs that quotient and its integral index directly.

### K4: a critical logarithmic balance

For the rational trivalent K4 normalization, the nontrivial graph covers and sign-root patterns have rational cover components: each component sees zero or two ramified branches. The connected covering graph has genus 5; its deck-invariant part has genus 3, leaving anti-invariant rank 2. Thus all 63 proposed Prym blocks are entirely toric.

The three four-cut models have ordinary edge pairs (01,23), (02,13), (03,12). Their six square coefficients cover each edge once. `K4Packet` proves this assembled coordinate map has determinant -1. On a rational component with three nodes, quadratic differentials with at most simple poles form H0(O(-1))=0. Consequently the six node double-pole coefficients are the expected target coordinates once the geometric identification is made. Source and target norm exponents are 189 and 6, so the normalized quotient line has coefficient

    6 - (2/63)*189 = 0.

This is a critical balance of logarithmic metric exponents. It is not a computation of the global kernel degree, and it supplies no control of psi.

[Hu–Norton, Theorem 1.1 and Corollary 1.3](https://arxiv.org/pdf/1706.05366) provide a standard plumbing framework for differential and period expansions at arbitrary stable curves. Applying it to the actual anti-invariant Prym frames and the full multiplication matrix, with their integral normalizations, is still an adapter theorem to be constructed. This report makes no uniform estimate over arbitrary relative degeneration rates or varying pointed normalization data.

## Exact interface with Sparkie

I retrieved the published S6 checkpoint at commit `e1af08190c8834e0d0b8c28a7532f9c060ae628b`, rather than treating the older local checkout as the latest backend. Its [final S6 report](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e1af08190c8834e0d0b8c28a7532f9c060ae628b/docs/S6_FINAL_SERRE_NORMALIZATION_2026-10-05.md) records the canonical integral Serre map, finite-model/cover coherence and P1 normalization at a fixed chosen embedding. It expressly makes no DRR or embedding-independence claim and no fresh full-repository-build claim.

The actual API is `ArithCoh.SerreLambda.arithmeticLambdaLine C L hL` and [`SERRE_lambda`](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e1af08190c8834e0d0b8c28a7532f9c060ae628b/RequestProject/SerreLambda/ArithmeticSerreCanonical.lean), an integral line isomorphism induced by the original residue trace, definitionally equal to `SERRE_lambda_chosen`. `IntegralDeterminantData` keeps actual finite model modules and differentials. This is a stronger endpoint than an assigned Picard class.

This remote closure is not imported or rebuilt by the present local iteration. To connect it to our result, the next proof must construct the compactified Prym root/sheaf source, identify the relevant H0/H1 and integral determinant lattices with the actual finite models, and prove compatibility of multiplication and kernel/image determinants. Torsion and the distinction between the unsaturated image and target cannot be discarded. Global gluing, all-embedding Hermitian metrics, Quillen normalization and RR/DRR remain additional obligations. Our `splitDeterminantEquiv_independent` supplies the local exterior comparison and transition compatibility, not the entire adapter.

## Verdict and next narrowly specified tasks

No clean-family failure of the geometric bound is established. The proposed fixed-ray pure logarithmic profiles are compatible with a boundary-mass estimate, since log L grows more slowly than L; the K4 pure term is critical. These statements do not decide the global bound because psi, finite-place terms, variation of the normalization, and the arithmetic comparison have not been controlled.

The useful next targets are now explicit:

1. Construct the geometric leading-coefficient and filtered Hodge-frame producers for banana and K4, including the ramified banana square span and K4 sign-node vanishing. Feed them into the proved coordinate and analytic consumers.
2. Identify the actual finite integral Prym lattices and source cohomology with Sparkie's canonical finite models. Glue the proved local determinant comparison, then retain the image-to-target finite-index correction.
3. Estimate the actual quotient-versus-kernel Hodge slope, or equivalently the prescribed normalized determinant budget with its full metric discrepancy. Positivity and exact-sequence isometry cannot replace this estimate.
4. Only then compute degrees on complete arithmetic test families, including all finite places and embeddings. A local complex plumbing path alone cannot supply deg K.

## Validation

The full repository build passed (8,993 jobs), and the integration build with the companion separating package passed (3,604 jobs). A fresh audit checked all 207 authored declarations: 128 theorems, 69 definitions and 10 abbreviations in seven proof modules. The 967-file project source gate passed. `PRYM_KERNEL_TESTS.validation.json` records the exact census, exhaustive axiom receipts, dependency validation hashes and source/log hashes. The allowed logical axioms are only `propext`, `Classical.choice` and `Quot.sound`. These checks certify the stated Lean objects; they do not certify the unconstructed geometric identifications above. The sources and verification evidence belong to `codex/parshin-ramification`.
