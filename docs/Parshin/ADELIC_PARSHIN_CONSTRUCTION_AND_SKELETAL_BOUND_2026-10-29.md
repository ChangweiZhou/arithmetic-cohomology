# An adelic Parshin construction and a uniform skeletal theta-lifting bound

Date: 29 October 2026 (discussion date).
Project: ChangweiZhou/arithmetic-cohomology, Parshin programme.
Status: mathematical research and proposed integration; no Lean build or theorem certification. No claim of literature novelty for the deductions. No GitHub files are changed by this artifact.

## 0. Decision and scope

The main target is an **adelic counterpart of Parshin's original Hodge/localization proof**, not an independent theory at each place and not a replacement of the project by the arithmetic-extension non-smallness route. Berkovich/adic geometry, integral p-adic Hodge comparison, complex harmonic theory and adelic duality are local and global realizations of one programme. Retain the original ideal-indexed system I -> Rf_*(L tensor I), its actual maps, torsion, finite indices, metric comparisons and dualities. Full nodal thickness is allowed in the target; do not escalate this into a reduced-conductor or abc problem.

The older project manuscript `arithmetic_cohomology_serre_artin_verdier_v90.tex` already isolates raw Artin–Verdier compact support, its Selmer modification, the correct Leray degree, and the remaining metrized comparison. That is prior project work, not a new construction in this note. Its distinction between raw compact support and Selmer conditions must be preserved. Its suggestions concerning distinguished leading-value elements should not be turned into a requirement to prove BSD/ETNC before pursuing a geometric inequality.

The substantive additions here are:

1. An explicit finite-rank adelic descent realization of the coherent/differential complexes already in the repository; it reuses rather than replaces the integral-to-Dolbeault construction.
2. A proof that the Gaussian lifting defect of a metric-graph incidence sequence is bounded by half the logarithm of the number of spanning trees, **uniformly in all positive edge lengths and temperatures**.
3. An exact description of which arithmetic identification is still needed before that graph theorem can be applied to Parshin.

## 1. The original proof architecture

For a complex surface V -> B, bad-fibre divisor D, and U=V-D, Parshin uses

    H_c^2(U,C) -> H^2(V,C) -> H^2(D,C).

The extreme Hodge sector H^{2,0}(V) plus H^{0,2}(V) restricts to zero because the boundary's H^2 is of type (1,1). Its dimension is therefore bounded by the compact-support middle dimension. A separate Leray calculation bounds that ambient dimension using the punctured base and the rank of the relative H^1 local system. See Parshin [P], printed pages 254–255.

The arithmetic programme must reproduce this **sequence of arguments**:

    actual localization -> actual Hodge-boundary vanishing/lift
    -> quantitative size comparison -> supported ambient bound
    -> arithmetic RR/intersection consequence.

A local Hodge decomposition is not itself the second or fourth arrow. The Hodge method does not automatically supply the sharper constants arising from Kodaira–Spencer or BMY arguments.

## 2. A genuinely global coefficient construction already available

Let f:X -> S=Spec O_K be proper, regular and semistable, with smooth geometrically connected generic curve C and Jacobian J. Write S_bad for the finite bad places. For finite coefficient level n, use

    U_n = Spec O_K[1/(S_bad times primes dividing n)],
    V_n = J[n]|_{U_n} = R^1 f_{U_n,*}(Z/nZ)(1).

At this level the equality with the relative etale H^1 coefficient has the indicated invertibility hypotheses. Finite-flat fppf methods allow further refinements at primes dividing n without treating them as etale.

Define the raw compact-support complex by the actual restriction morphism:

    C_c,n = Fib(RGamma(U_n,V_n) -> direct_sum_{v outside U_n} C_v(V_n)).

Real places require the usual Tate correction; for bounded/perfect determinant statements start with odd n or a totally imaginary base, and record the omitted real 2-primary correction explicitly.

The relative degree-one piece is C_c,n[-1]. Thus

    H^2(C_c,n[-1]) = H_c^1(U_n,V_n),

not H_c^2(U_n,V_n). This is a Leray channel/subquotient; an integral direct-summand claim additionally needs an actual projector and its denominator/saturation accounting.

Cesnavicius [PT] proves that, under its stated finite-flat hypotheses, the restricted products of local cohomology groups are cohomology of an adele ring, not merely a suggestive notation. This makes the global-to-local map genuinely adelic. Use that theorem's topology and restriction conditions; do not replace the restricted product by an arbitrary direct product.

For local-condition complexes L_{v,n} -> C_v(V_n), define

    C_F,n = Fib(RGamma(U_n,V_n) plus direct_sum_v L_{v,n}
                -> direct_sum_v C_v(V_n)).

There is the exact triangle

    C_c,n -> C_F,n -> direct_sum_v L_{v,n} -> C_c,n[1].

This is the existing v90 construction. It should be attached to the geometric maps, rather than reintroduced as an unproved "absolute compact-support object".

### What is and is not automatic

- Raw compact support is paired with ordinary cohomology by Artin–Verdier/Poitou–Tate duality; it is not automatically self-dual.
- The arithmetic-base duality has shift three. Do not identify it without comparison with the shift-two compact/coherent polarity in the project's adelic–Dolbeault construction.
- At p-adic places, semistable syntomic conditions and Bloch–Kato finite/Kummer conditions are not interchangeable. The explicit semistable complex in [NN, Remark 2.6] computes H_st; the Kummer/finite condition used for an abelian variety has its own specification.
- Rational p-adic Hodge comparisons do not determine the integral lattices or remove torsion.
- Constructing a global system of complexes and comparisons is different from choosing a special zeta element whose leading-value identity would invoke BSD/ETNC. The latter is not our prerequisite.

## 3. Actual local realizations and existing comparison theorems

At v dividing p, use semistable Hyodo–Kato/filtered de Rham data with (phi,N), its period map, and the relevant syntomic/local-condition construction. Deglise–Niziol [DN, Section 4.4, Proposition 4.24] gives rational comparison maps **with compact supports**, compatible with cup products and the ordinary/compact-support pairing. These are appropriate donors for Parshin's diagram.

For integral comparisons, Cesnavicius–Koshikawa [CK] constructs the semistable A_inf theory; its model-independent integral de Rham lattice conclusion has explicit log-de Rham torsion-freeness hypotheses. Keep the complexes and their torsion when those hypotheses are unavailable. The Cais dualizing de Rham lattice is the curve-level donor already identified in the preceding research memo.

At infinity use the actual integral Betti realization, complex de Rham/Dolbeault comparison, harmonic metric, polarization and determinant metric. A Deligne period cone is a real/Hodge realization, not the finite-coefficient Galois cochains at an archimedean place. Compare them; do not identify their types.

Berkovich/Huber geometry supplies semistable charts and analytic realizations. It does not justify forming a direct sum of real forms and p-adic period spaces without comparison maps. Retain a system of realizations of the same geometric object.

## 4. Explicit adelic descent of the existing integral complexes

This is a concrete construction available without inventing a new cohomology theory.

Let P be a bounded complex of finite projective O_K-modules with its specified geometric meaning. It can be the existing representative of RGamma(X,L tensor I). For the dualizing de Rham complex [O_X -> omega_X/S], the differential is O_K-linear, not O_X-linear: construct the appropriate relative-linear hypercohomological representative before using this paragraph.

Set

    P_K = P tensor K,
    P_f = product_{v finite} (P tensor O_{K_v}),
    P_Af = restricted_product_{v finite} (P tensor K_v),
    P_infinity = P tensor_Q R after restriction of scalars.

Termwise approximation and intersection of local lattices give an exact sequence

    0 -> P -> P_K plus P_f -> P_Af -> 0,

where (a,b) maps to a-b. The intersection is the original integral module, and the quotient map is surjective by additive approximation. These maps are strict in the usual finite-dimensional adelic topologies: P_f is compact open, P_K is discrete in the source, and the original P is the closed discrete kernel.

Define the compact-polarity adelic complex

    C_ad(P) = Fib(P_K plus P_f -> P_Af plus P_infinity),
    (a,b) |-> (a-b, a_infinity).

The preceding arithmetic square gives a natural derived comparison

    C_ad(P) ~= Fib(P -> P_infinity).

Proof: the homotopy fibre of the finite-component map is represented by its literal kernel P; the archimedean component restricted to that kernel is precisely P -> P_infinity. Taking the additional fibre yields the displayed comparison. It is a comparison of complexes, not a claim that their individual cochain terms are isomorphic.

For a projective module M in degree zero, H^0(C_ad(M))=0 and

    H^1(C_ad(M)) = M_infinity/M.

The coherent/discrete M remains a separate polarity. For a complex P, its actual differentials retain torsion. This agrees with the original project rather than replacing it with a different H^0 convention.

The construction is functorial in the specified complex and in the original ideal/coefficient transition maps. Localization cones can be transported through it. It is **not yet** the etale/Selmer realization: an actual all-realization comparison is still required. This separation prevents the false shortcut "the compact torus is the Selmer group".

### The theta observable is global, not a product of independent local answers

For one actual O_K-lattice M with specified archimedean metrics,

    Theta_M(t) = sum_{a in M_K} [product_{v finite} 1_{M_v}(a)]
                 exp(-pi t sum_sigma ||a_sigma||^2).

All factors are evaluated on the **same diagonal rational vector a**. The finite characteristic functions encode integrality at every finite place; the archimedean Gaussian uses the genuine Hodge metric. This is exactly the theta sum of the resulting global lattice. Fourier duality uses the trace/codifferent-corrected dual. Replacing this diagonal sum by a product of unrelated local sums discards global compatibility.

Morrow's actual adelic residue description of the trace [M] is a useful donor for ensuring that this Fourier pairing agrees with geometric Serre duality.

## 5. The precise lift in a localization complex

There is a simple cochain-level specification of the missing map.

Let r:B -> D be the actual boundary morphism and A=Fib(r). Let F be the actual filtered Hodge contribution, already defined independently, and let i:F -> B be its geometric map. To lift i to A, construct a nullhomotopy h of r i:

    r i = d_D h + h d_F.

Then the pair (i,h) defines a chain map F -> Fib(r), with the standard fibre differential. This is the precise analogue of Parshin's boundary-annihilation/lifting step. Its quantitative version measures h and its integral denominators through the same comparison maps.

Do not define F to be ker(r) and claim to have identified the Hodge sector. Do not infer r i=0 from the residue theorem: a sum of residues equal to zero is only one relation, not vanishing of the full boundary vector.

The latter distinction is visible on a Tate annulus: dT/T has residue 1. Local Hodge membership does not by itself make its boundary residue vanish. This does not contradict Parshin, whose relevant map is the restriction of **absolute total-degree-two extreme Hodge classes**, not the residue of every relative one-form.

## 6. Retain the full metrized complex, not only the Jacobian skeleton

At a finite semistable place retain

    (Gamma_v, edge lengths, normalized components, marked branch points,
     node smoothing parameters, integral residue maps, component cohomology).

The graph incidence complex is part of this object, not all of it. Baker–Rabinoff [BR] identifies the Jacobian skeleton with the tropical Jacobian of the graph. A bridge has zero coefficient in every cycle and is invisible in this cycle pairing. Consequently a separating degeneration can have nonzero node thickness while its graph Jacobian has no corresponding toric direction.

For example, two positive-genus components joined by a bridge of length L have trivial graph H_1, but resistance L between the endpoint vertices and a nonzero discriminant contribution. A cycle-only theta calculation loses this term. Metrized complexes [ABBR] retain the component curves and marked attachment points.

Besser–Zerbes [BZ] gives a useful local gluing donor: Vologodsky primitives restrict to Coleman primitives on component domains, and their differences on the connecting annuli form harmonic graph cochains. This supplies actual analytic transition data, but does not make a p-adic integral into a real Hermitian norm or prove a global arithmetic lifting bound.

## 7. A uniform graph-incidence theta-lifting theorem

### Statement

Let Gamma be a finite connected multigraph with positive edge lengths l_e. Loops are allowed. Put

    E = Z^{edges},   ||x||_E^2 = sum_e l_e x_e^2,
    N = ker(partial:E -> Z_0^{vertices}),
    W = Z_0^{vertices}.

Give N its restricted norm and W the real quotient norm. The incidence sequence is integrally exact:

    0 -> N -> E -> W -> 0.

For t>0 define h_theta(M;t)=log sum_{m in M} exp(-pi t ||m||^2) and

    beta_Gamma(t) = h_theta(N;t)+h_theta(W;t)-h_theta(E;t).

Let tau(Gamma) be the number of spanning trees, counting parallel edges as distinct and excluding loops. Then

    0 <= beta_Gamma(t) <= (1/2) log tau(Gamma)   for every t>0.

The bound is independent of all positive lengths. A sharper weighted form appears below. This is a mathematical deduction here; no claim of a new literature result or a Lean proof is made.

### Proof, step 1: an integral tree lift

Remove one vertex row from the oriented incidence matrix to obtain A, of size r by m with r=|V|-1. Let D=diag(l_e). Identify W with Z^r. Its quotient Gram matrix is

    Q = (A D^{-1} A^T)^{-1}.

For a spanning tree T, the square incidence submatrix A_T has determinant +/-1 (proved by removing leaves). Thus

    S_T:Z^r -> Z^m

supported on the tree and with tree coordinates A_T^{-1}b is an **integral** right inverse of A. Its induced Gram matrix is

    R_T = S_T^T D S_T,
    det R_T = product_{e in T} l_e,
    Q <= R_T.

These are actual lifts, not assumed inexpensive sections.

### Proof, step 2: symmetric Gaussian summation

For each b in Z^r, write every lift as n+S_T b with n in N. Pair n with -n:

    sum_{n in N} exp(-pi t ||n+S_T b||^2)
       >= exp(-pi t ||S_T b||^2) Theta_N(t),

because the cross terms average to a cosh >=1. Summing over b gives

    Theta_E(t) >= Theta_N(t) Theta_{Z^r,R_T}(t).

Therefore

    beta_Gamma(t) <= log Theta_Q(t)-log Theta_{R_T}(t).

### Proof, step 3: the determinant comparison by Poisson

For positive Gram matrices Q<=R_T,

    Theta_Q(t)/Theta_R_T(t)
       <= sqrt(det R_T/det Q).

Indeed Poisson expresses this ratio as the determinant factor times the ratio of dual theta sums. Since R_T^{-1}<=Q^{-1}, the dual theta sum for R_T is at least the one for Q. Hence

    beta_Gamma(t) <= (1/2) log(det R_T/det Q).

Nonnegativity of beta follows independently from the shifted-Gaussian maximum at zero, i.e. the existing Gaussian quotient theorem.

### Proof, step 4: a maximum-conductance tree

Cauchy–Binet and the unimodularity of incidence minors give the weighted matrix-tree identity

    det(A D^{-1} A^T) = sum_{T'} product_{e in T'} l_e^{-1}.

Write w(T')=product_{e in T'} l_e^{-1}. Choose T maximizing w(T). Then

    det R_T/det Q = (sum_{T'} w(T'))/max_T w(T)
                 <= tau(Gamma).

Combining the steps proves the theorem and the sharper estimate

    beta_Gamma(t) <= (1/2) log[(sum_T w(T))/max_T w(T)].

This argument also applies to the analogous surjection defined by a full-row-rank totally unimodular integer matrix: nonzero basis minors equal +/-1. It does not apply to arbitrary integer matrices.

### Why the project's q_n counterexample is not an obstruction here

For q_n=(1,n):Z^2 -> Z, the second nonzero minor is n, not +/-1. With the integral splitting using the first coordinate, det R/det Q=1+n^2, so the same argument permits an unbounded logarithmic defect. Graph incidence brings a genuine structural restriction that is absent from arbitrary quotients.

## 8. Global consequences of the graph theorem, with exact scope

For an unmarked stable genus-g dual graph with g>=2, the number of edges is at most 3g-3. Since tau<=2^{|E|},

    beta_Gamma(t) <= ((3g-3)/2) log 2.

This is uniform as any smoothing thickness tends to infinity. For a finite set of split stable degenerations, summing these **graph-layer** errors gives

    sum_{v in S_bad} beta_Gamma_v(t_v)
       <= ((3g-3)/2) log(2) #S_bad
       <= ((3g-3)/2) sum_{v in S_bad} log Nv.

This is a bound for a sum of local graph quantities. It is NOT an identification of the global arithmetic Hodge defect with that sum.

### Regular models and subdivision

A regular resolution can subdivide a stable edge into many edges, so its unrestricted graph can have far more than 3g-3 edges. To use the stable graph, new exceptional vertices must carry zero prescribed charge. Then the flow is equal along all pieces of a subdivided edge and

    sum_i l_i x^2 = (sum_i l_i) x^2.

This is an isometric integral identification of the constrained flow problem with the original edge. If arbitrary charges at the new vertices are allowed, the problem has changed; there is no such automatic identification. Component torsion, indices and discriminant terms must remain in the comparison.

### Bridge test

For a tree, tau=1 and beta=0: the boundary map is an integral isometry for its quotient norm. Yet for two endpoints separated by a long bridge, the squared norm of the unit charge difference is the effective resistance, which grows with the bridge length. Thus even a zero lifting defect does not bound the absolute size of the charge lattice or the geometric height. The supported ambient estimate remains separate.

### What has actually advanced

The skeletal **incidence-lattice** lifting estimate is no longer an unspecified geometric hope. It has an explicit proof, uniform in the degeneration parameters. The next task is to show that the relevant block of the actual boundary/nullhomotopy construction is this incidence map, with the stated integral and metric identification. Component Hodge pieces, integral saturation and the global period/Selmer contribution are still retained.

## 9. The immediate geometric work package

The first package should work on a semistable curve together with the entire compatible adelic system, not an isolated Tate curve calculation:

1. Produce the normalization/residue diagram with the full metrized complex at every bad place. Identify its incidence block, component blocks and node-length terms; use the existing residue/dualizing and Cais infrastructure.
2. Compare this diagram with the compact-support p-adic realizations using [DN] and the appropriate integral refinement [CK]. Verify the actual maps, not just cohomology dimensions or period determinants.
3. Attach it to the global restriction/compact-support triangle above. Retain the ideal-indexed coherent realization and the archimedean Hodge/nullhomotopy comparison.
4. Apply the graph theorem only to the identified incidence block. Bound finite-index and component terms separately. Construct the residual global object from the actual cone; do not define its norm as the difference of the desired two sides.
5. Seek a one-sided estimate for that residual object within the allowed full-thickness, base-discriminant and archimedean normalization budget. Use determinant/Quillen theory only after the maps and inequalities have been established.

This is faithful to Parshin's localization mechanism. It does not return to the retired short-extension/Soule route, and it does not require reconstructing every Berkovich, adic or motivic theorem inside Lean before checking the concrete consequences.

## 10. Reproducibility and status

`graph_theta_checks.py` verifies with exact rational matrix arithmetic:

- incidence minors are 0 or +/-1;
- the selected tree gives an integral right inverse;
- the fundamental-cycle kernel basis and tree lift form an integral basis of edge chains;
- the weighted matrix-tree identity;
- the quotient/section determinant formula and its bound by the tree count;
- covolume factorization and the zero-charge subdivision identity.

It also tests the theta inequality numerically. Those computations use floating-point Gaussian sums with tail estimates based on numerical eigenvalues; they are not interval certificates. The mathematical proof is Section 7. No Lean kernel was run.

The tested set consists of 21 exact graph/length cases and 42 numerical graph/temperature cases, including loops, parallel edges, bridges, K4 and length ratios up to one million. Extreme ratios are checked algebraically, not with a prohibitively large theta box. The primitive maps (1,n) are included as negative-control examples for the attempted unimodular extension.

## Sources

[P] A. N. Parshin, *On the application of ramified coverings in the theory of Diophantine equations*, Math. USSR-Sb. 66 (1990), 249–264, particularly 254–255.
https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&option_lang=rus&paperid=1608&what=fullteng

[PT] K. Cesnavicius, *Poitou–Tate without restrictions on the order*, especially Theorems 2.18, 2.20 and the topological restricted-product comparison.
https://arxiv.org/abs/1410.2621

[NN] J. Nekovar and W. Niziol, *Syntomic cohomology and p-adic regulators for varieties over p-adic fields*, especially the syntomic descent and Remark 2.6.
https://arxiv.org/abs/1309.7620

[DN] F. Deglise and W. Niziol, *On p-adic absolute Hodge cohomology and syntomic coefficients, I*, Section 4.4 and Proposition 4.24.
https://arxiv.org/abs/1508.02567

[CK] K. Cesnavicius and T. Koshikawa, *The A_inf-cohomology in the semistable case*.
https://arxiv.org/abs/1710.06145

[M] M. Morrow, *Grothendieck's trace map for arithmetic surfaces via residues and higher adeles*.
https://arxiv.org/abs/1101.1883

[BR] M. Baker and J. Rabinoff, *The skeleton of the Jacobian, the Jacobian of the skeleton, and lifting meromorphic functions from tropical to algebraic curves*.
https://arxiv.org/abs/1308.3864

[ABBR] O. Amini, M. Baker, E. Brugalle and J. Rabinoff, *Lifting harmonic morphisms I: metrized complexes and Berkovich skeleta*.
https://doi.org/10.1186/s40687-014-0019-0

[BZ] A. Besser and S. L. Zerbes, *Vologodsky integration on curves with semi-stable reduction*.
https://arxiv.org/abs/1711.06950

Prior project source: *Serre Compact Support on the Arithmetic Base: The Artin–Verdier Coefficient Complex, the Correct Leray Degree, and the Fundamental-Line Obstruction*, iteration 90, August 2026 (`arithmetic_cohomology_serre_artin_verdier_v90.tex`, Library).

Repository predecessors: `docs/Parshin/THETA_HODGE_LOCALIZATION_RESEARCH_NOTE_2026-10-29.md` and `docs/Parshin/THETA_HODGE_RESEARCH_FINDINGS_2026-10-29.md` on `codex/parshin-branch`.