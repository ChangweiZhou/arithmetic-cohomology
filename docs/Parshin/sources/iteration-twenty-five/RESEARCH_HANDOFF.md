# Iteration XXV — Integral graph–Hodge adapter and a genuinely signed boundary test

Date: 2026-10-08 (America/New_York). No change to GitHub repository. Mathematical research, not a proof of Parshin.

## Frozen target

Parshin (1990), formula (10), for genus 3 **over number fields**: a bound on the arithmetic canonical self-intersection incorporating finite singularities, weighted archimedean Faltings delta terms, `4 log |D_K|`, and `[K:Q]`, with the precise constants and normalizations of the original paper. The spurious target `W<3 D_node` is not substituted. No Soulé rank-two/small-extension restart: v104/v105 show that the required strict inhomogeneous Hermitian saving is unproved.

The input from Iteration XXIV is the *verified elementary graph identity*, for a polarized genus-three stable graph Gamma with cycle rank r<=3 and oriented integral cycle basis B:

```
P_Gamma(l) = det ( B diag(l_e) B^T ) = sum_{T spanning tree} prod_{e notin T} l_e.
```

Faltings (2021), Theorem 7, supplies a **separate analytic theorem** for the multi-node expansion of Faltings delta, `delta_F(C_t) = D_Gamma(l) - 6 log P_Gamma(l) + O(1)` with the fixed normalizations and `l_e=-log|t_e|`. De Jong (JDG 2019), Theorem 1.1, supplies for one-parameter degenerations the equivalent leading coefficient `sum_e n_e + epsilon_Gamma(n)`, and the same `-6 log det Im(Omega)` term. Neither theorem asserts Parshin's global arithmetic bound.

## Theorem A: integral monodromy and the SAME polynomial

Let R be a strictly henselian DVR with uniformizer pi, residue field algebraically closed, and X/R a stable nodal model of a smooth generic genus-three curve, with split nodes whose completed local equations are `xy = unit*pi^{n_e}` for `n_e>=1`. Write G for its dual graph. Let J be the generic Jacobian and Phi the **geometric** component group of its Neron model. Then

```
Phi ≅ coker[ B diag(n_e) B^T : Z^r -> Z^r ]
|Phi| = P_Gamma(n).
```

The isomorphism as abstract finite groups is noncanonical after choosing integral graph cycle bases; intrinsically it is the weighted cycle-lattice discriminant group. For `r=0`, the group is trivial, `P=1`.

**Proof.** Resolve each A_{n_e-1} node in the total space, replacing edge e by an `n_e`-segment chain (including the loop case). The resulting regular semistable dual graph is the unit-length subdivision G^(n). Raynaud's theorem identifies the geometric Neron component group with the critical/Jacobian group of that graph. By the matrix-tree theorem its order is the number of spanning trees of G^(n), and a spanning tree arises by choosing an original spanning tree T and deleting precisely one of the n_e segments on each original edge e outside T. Hence `#ST(G^(n))=sum_T prod_(e notin T)n_e=P(n)`. The graph-Jacobian pairing identifies its finite discriminant group with the integral cycle lattice paired by `B diag(n) B^T`. Standard geometric Raynaud realization is the external input; the graph counting is independent elementary mathematics.

**Consequence (scale separation).** Set `D(n)=sum_e n_e` (the order of the relative discriminant divisor / node count of the regular semistable resolution). Then, for `r>=1`,

```
1 <= |Phi|=P(n) <= (D(n))^r/r!,
0 <= log|Phi| <= r log(D(n)) <= 3 log D(n).
```

The upper bound follows termwise from elementary symmetric sums: P is a subset of all squarefree monomials of degree r, and `r! e_r(n) <= (sum n)^r`. Note `D(n)` is *not* the number of nodes of the possibly singular total-space stable model; thickness n_e must be retained. Under replacing `n` by `k n` we have

```
D(kn)=k D(n),   |Phi(kn)|=k^r |Phi(n)|,   log|Phi(kn)|=r log k+log|Phi(n)|.
```

So graph monodromy/torsion is sublinear on logarithmic scale while the true discriminant grows linearly. It cannot **by itself** supply or absorb a linear BMY height budget. For a nonsplit local residue field, `|Phi(k_v)|` may be smaller than `|Phi(kbar_v)|`; our result is geometric.

## Theorem B: a uniform-slope *complex* analytic counterpart

Fix a single analytic versal smoothing of a chosen nodal genus-three curve with coordinates `(t_e)`, and restrict to arcs `t_e=z^{n_e}`, `n_e>=1`. Let `L=-log|z|`, and `r=b_1(G)`. By Faltings's polydisc expansion and the exact homogeneity of its primary graph expression, the remainder can be bounded uniformly as all n vary with `L` sufficiently large:

```
delta_F(C_{n,z}) = L A_G(n) - 6r log L - 6log P_G(n) + O_G(1),
A_G(n)=sum_e n_e + epsilon_G(n).
```

The equality `A_G = delta_graph+epsilon_G` may be obtained by comparing Faltings's continuous homogeneous graph coefficient with de Jong's 1-dimensional theorem along all integer rays (then extending by rational-density and continuity). The constant in `O_G(1)` depends on the *fixed* local smoothing chart and its non-node coordinates, not the integer vector n, provided the analytic polydisc remainder and period comparison are taken in the uniform sense stated by Faltings. This is a complex one-parameter degeneration over C((z)), whose Neron geometric component order is `P(n)` by Theorem A. The term `-6log P(n)` is subleading; as a fixed-n O(1) it is not separately observable without uniformity in n.

**CRITICAL:** This is NOT an adelic cancellation identity across different places of a number field. There is no theorem linking one complex parameter `z` to a particular local `pi` across all embeddings. An exact match of the polynomial across geometric realizations is not a global product formula for height.

Examples:

* Tree with g1=1,g2=2 (one bridge): `r=0`, `P(n)=1`, `epsilon=5n/3`, so `delta_F ~ (8/3)n L`, no loglog term.
* Nonseparating one loop, genus two normalization: `P(n)=n`, `r=1`, `epsilon=2n/9`; `delta_F ~ (11/9)nL -6log L -6log n`.
* Two elliptic components connected by two parallel edges: `P(n1,n2)=n1+n2`, `r=1`; `epsilon=2(n1+n2)/9 + (4/3)n1n2/(n1+n2)`.
* K4 (six unit edges): `r=3`, `P(1,...,1)=16`, abstract component group `Z/4 ⊕ Z/4`, `epsilon=11/6`, `delta_graph=6`, hence primary coefficient `47/6`, loglog `-18logL`, and `-6log16` as isolated subleading graph constant.

## Theorem C: a **signed** mixed-edge defect for degree-zero divisors

Let d be a fixed degree-zero vertex charge on a connected graph. Let

```
E_d(l) := min_{boundary(j)=d} sum_e l_e*j_e^2.
```

The feasible affine space of currents is independent of l. There is a unique minimizer `j_l` for l>0. Orthogonality of the minimizer to the cycle space yields, for any two positive vectors a,b,

```
E_d(a+b)-E_d(a)-E_d(b)
  = sum_e a_e (j_{a+b,e}-j_{a,e})^2
  + sum_e b_e (j_{a+b,e}-j_{b,e})^2 >=0.
```

Equality iff the a- and b-optimal currents coincide. For two vertices joined by parallel edges (with vertex genera 1 and 1 so genus 3), and d=v1-v2,

```
E_d(a1,a2)=a1*a2/(a1+a2),
Jump_d(a,b)=(a1*b2-a2*b1)^2/((a1+a2)(b1+b2)(a1+a2+b1+b2)).
```

This is the sign behind diagonal height-jump effectivity of *degree-zero* admissible pairings (cf. Biesel–Holmes–de Jong), with no appeal to their geometric theorem for this graph calculation.

**Limit:** This alone does not control the **canonical** Arakelov self-pairing: canonical admissible measure depends on edge lengths, and a fixed-charge minimization cannot be substituted for the canonical epsilon/Green packet. The previous mixed-node corrected Prym packet changes sign despite nonnegative current jumps. Proportional `a=k b` gives jump identically zero; no uniform strict positive fraction of `sum(a+b)` is possible.

## New genus-three canonical epsilon experiment, with one proved subfamily

For polarized genus-three graphs, a standard graph formula is

```
epsilon_G(l) = (8/3)tau_G(l) + (1/6)theta_G(l),
theta_G=sum_{u,v in vertices}K_u K_v R(u,v), K_v=2g_v-2+valence(v).
```

All K_v are nonnegative for stable curves. The tau constant may be computed from the exact edge formula (choose a vertex y, let q_e=1-R(u,v)/l_e):

```
tau_G = 1/4 sum_{e=(u,v)} [(R(u,y)-R(v,y))^2/l_e + l_e*q_e^2/3].
```

This formula is equivalent to the derivative-of-resistance definition, with `r(x,y)` quadratic along each edge. It avoids approximating any PDE or theta integral.

For the *actual canonical* epsilon on the genus-three two-elliptic-vertex banana graph we get the **proved identity**

```
epsilon(a1,a2) = (2/9)(a1+a2)+(4/3)(a1*a2/(a1+a2)),
epsilon(a+b)-epsilon(a)-epsilon(b)
  = (4/3)*(a1*b2-a2*b1)^2/
    [(a1+a2)(b1+b2)(a1+a2+b1+b2)] >= 0.
```

For K4 with one edge length t and other five 1, exact network calculations give

```
epsilon_K4(t,1,1,1,1,1)=(2t^2+18t+13)/(9(t+1)),
epsilon_K4''(t)=-2/[3(t+1)^3]<0.
```

The purely algebraic diagnostic `probe_epsilon.py` tested 8 integer-length pairs on each of the 41 singular genus-three graph types: 328 exact rational comparisons, 176 strictly positive, 152 zero, 0 negative. This motivates the **unproved** global question

```
(H_eps): epsilon_G(a+b) >= epsilon_G(a)+epsilon_G(b)
         for every stable polarized genus-three graph and a,b>0.
```

This candidate is materially closer to the desired canonical line than fixed-charge energy, but finite tests are not a proof, and one must still identify which algebraic/model/Quillen correction corresponds to its jump. Do not promote `(H_eps)` to a proved theorem or to Parshin BMY.

De Jong's actual complex geometric Lear-extension theorem identifies a canonical signed boundary term `Lear(<omega_Ar,omega_Ar>)=kappa_1-epsilon_G[0]` on **one-parameter degenerations**; this is a known theorem with stated hypotheses. It does not imply that epsilon_G is superadditive in all multi-parameter directions, nor does it yield the number-field global inequality.

## Exact verification/proof-status boundary

`verify_integral_jump.py` checks 42 stable genus-three graph types (41 singular, one smooth), four integer length assignments per type, exact cycle/cotree determinants, actual unit-edge subdivision spanning-tree determinants, Smith normal-form group orders, `P<=D^r/r!`, and the current jump sum-of-squares identity on 123 vertex charge pairs. The K4 SNF is `[1,4,4]`. An exact symbolic banana computation independently verifies the epsilon-jump identity. `probe_epsilon.py` is exploratory *exact rational* evidence only for `(H_eps)`.

NONE of these computations certifies Raynaud's geometric identification (external, independent), Faltings/de Jong's analytic degeneration theorem (external), a globally realized arithmetic family with all integral Hodge lattices, GAGA/Quillen isometry, or Parshin's formula (10).

## Next single research target

**Prove or refute `(H_eps)` at the level of the five maximal stable genus-three graph cones, with explicit rational expression and a global sum-of-squares/variational proof; require contraction compatibility on all faces.** The universal `epsilon` is the canonically relevant signed boundary object; we already understand `P(n)` and the auxiliary fixed-charge height jump. Once `(H_eps)` has a rigorous verdict, instantiate its *actual canonical Deligne/Lear* correction in the existing DRR/Hodge framework, tracking finite lattice index, Quillen norm, dyadic and base-different terms. Only then reassess whether the resulting sign gives a non-tautological piece of Parshin (10).

## Primary references

- Parshin (1990), *On the application of ramified coverings...*, pp. 251–253, formula (10), as already read in the project.
- Faltings (2021), *Arakelov geometry on degenerating curves*, §4 and Theorem 7 (multivariable uniform asymptotic).
- de Jong (JDG 2019), *Faltings delta-invariant and semistable degeneration*, Theorems 1.1 and 1.4, https://arxiv.org/pdf/1511.06567.
- Raynaud's graph Jacobian/Neron component-group comparison; e.g. https://archive.numdam.org/item/10.5802/afst.1667.pdf and https://arxiv.org/abs/2403.09995.
- Biesel–Holmes–de Jong, *Neron models and the height jump divisor*, https://arxiv.org/pdf/1412.8207.
- de Jong, *On the height of Gross–Schoen cycles in genus three*, for tau, theta, epsilon, and pm-graphs, https://pmc.ncbi.nlm.nih.gov/articles/PMC6413647/.
- Repo: `docs/Parshin/Genus3MixedGraph/STATUS.md`, `docs/Parshin/HORIKAWA_DEFECT.md`, `docs/Parshin/PRYM_KERNEL_BLOCKERS.md`, `docs/GENUS3_ITERATION20_21_2026-10-08.md`.
