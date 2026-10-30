# Adelic Parshin: the actual comparison map, theta energy, and the signed metric budget

Date: 30 October 2026.

**Status:** research refinement and documentation only. This note distinguishes published mathematical inputs, deductions proved below, and unconstructed geometric comparisons. It contains no new Lean declarations, no fresh Lean build, and no claim that the Parshin/BMY target is proved. No claim of literature novelty is made for the deductions.

**Reviewed snapshots:** `codex/parshin-branch` at `218632c7fd12f8b398b769f5c0f3c2fad2687003`, and Claude's review at `f3fadccb6e416d4a124a41df4eed36bd0ad0db6d` on `claude/great-maxwell-jerb6w`. Publication of this note does not merge that branch or modify the existing proofs.

This refines the [adelic construction and graph bound](ADELIC_PARSHIN_CONSTRUCTION_AND_SKELETAL_BOUND_2026-10-29.md) and [theta-Hodge findings](THETA_HODGE_RESEARCH_FINDINGS_2026-10-29.md), in response to [Claude's review](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/f3fadccb6e416d4a124a41df4eed36bd0ad0db6d/docs/Parshin/DISCUSSION_RECORD_2026-10-30_REVIEW_OF_THETA_HODGE_AND_ADELIC_NOTES.md).

## 0. Decisions after the audit

Keep the **global adelic imitation of Parshin's localization proof** as the main direction. Berkovich/Huber geometry, nearby cycles, integral de Rham theory, and compact-support p-adic comparison supply realizations and actual maps. They are not a collection of unrelated local analogies. Preserve full stable-node thickness, component geometry, ordinary Arakelov self-intersection, and the archimedean Faltings delta term. Do not replace the target by reduced conductor, abc, or a short-H1 extension construction.

Accept Claude's validation of the graph proof and its correction concerning archimedean degeneration. Accept genus one as an end-to-end normalization test, not as a new full-thickness height inequality. Do **not** infer that all finite-place terms have been controlled merely because the Cais index and graph-incidence defect have bounds.

Do not remove established p-adic comparison theorems from the mathematical architecture because they are not yet in Lean. Using an accurately stated published theorem is not circular; assuming the desired new inequality is. Keep general foundational formalization off the immediate implementation queue, and use narrower curve-specific donors whenever they supply the necessary maps and compatibilities.

The main refinement is to replace the vague instruction “attach theta to Quillen” with three concrete obligations:

1. Identify the actual global Hodge-to-localization morphism and its integral obstruction to lifting.
2. Determine the direction and norm of the SAME geometric map, retaining its complement, finite indices, and canonical normalization.
3. Check a numerical coefficient budget before claiming that available local estimates imply the requested inequality.

## 1. Fix the target and its normalization first

Work in an explicitly declared class or family of proper regular semistable arithmetic surfaces of genus three. A family-specific result must remain family-specific; no assertion for all genus-three curves follows automatically. Record exactly which constants may depend on the family, field, and model. Keep any semistable extension and exceptional-prime costs visible.

For an allowed number field K, put d = [K:Q] and

$$
\lambda=\det f_*\omega_{X/O_K},\qquad
h_\lambda=d^{-1}\widehat{\deg}\bar\lambda,\qquad
w=d^{-1}\bar\omega^2,\qquad
 d_K=d^{-1}\log|D_K|.
$$

Use the Hodge metric induced by $(i/2)\int\alpha\wedge\bar\alpha$ and the corresponding Arakelov metric. The self-intersection is the ordinary Arakelov one in the project target, not an unannounced replacement by Zhang's admissible self-intersection.

Let

$$
D_{\rm fin}=d^{-1}\sum_{v<\infty}m_v\log Nv,
\qquad
A_\infty=d^{-1}\sum_{\sigma:K\hookrightarrow\mathbf C}\delta_F(X_\sigma),
\qquad B=D_{\rm fin}+A_\infty.
$$

Here m_v is the total thickness, with residue degrees: equivalently the geometric node count on the regular semistable model. It is not the Artin-conductor exponent or the reduced bad-place indicator. Count all complex embeddings, including both members of a conjugate pair.

In this normalization arithmetic Noether is

$$
12h_\lambda=w+B-4g\log(2\pi). \tag{1.1}
$$

The normalization is pinned by [N, Corollary 1.6.3]. Do not silently combine it with a source that has incorporated the constant into its determinant metric or its delta convention.

**Algebraic consequence.** For g = 3, the intended comparison

$$
w\le 3B+b\,d_K+C
$$

is equivalent to

$$
h_\lambda\le \frac13 B+\frac b{12}d_K+\frac C{12}-\log(2\pi). \tag{1.2}
$$

This is an equivalence of targets, not a proof. In particular, a proposed estimate for h_lambda with archimedean coefficient 5/12 cannot simply be reported as giving the coefficient-3 target. The contribution of every additional line and error must be included.

For genus one, with the minimal regular semistable elliptic model and its usual invariant Arakelov metric, w = 0. Recovering (1.1) is therefore a calibration of the construction, not a new height bound. Higher-genus estimates remain the substantive goal.

## 2. Separate three mathematical roles

The following objects must not be conflated.

| Object | Role | What it does not supply |
| --- | --- | --- |
| Integral coherent/dualizing de Rham complexes, with original ideal transitions | Global algebraic lattices, torsion, Hodge filtration, trace | An identification with arithmetic-base compact support |
| Artin–Verdier/Selmer localization complexes and their local conditions | Actual global-to-local restriction and compact-support channel | A real Hermitian lattice merely from their definition |
| Hodge, theta, Green and Quillen realizations | Metrics, Gaussian lift distributions, canonical analytic corrections | A one-sided inequality without a map and a sign calculation |

The relative degree-one channel of the arithmetic-base compact-support complex has the total shift already recorded in the preceding note: $H^2(C_c[-1])=H_c^1(U,\mathcal V)$, not $H_c^2(U,\mathcal V)$. Raw compact support and its Selmer modification are different complexes. Arithmetic-base duality, the compact/coherent duality in the manuscript, and real Hodge duality have different shifts and coefficient categories.

The arithmetic square

$$
C_{\rm ad}(P)\simeq\operatorname{Fib}(P\to P_\infty)
$$

is useful descent for an already specified perfect integral complex, not a new estimate or an automatic Selmer identification. Precisely, $P_\infty=P\otimes_{\mathbf Z}\mathbf R$, equivalently $(P\otimes_{O_K}K)\otimes_{\mathbf Q}\mathbf R$; an integral P is not itself a Q-vector space.

At finite places, retain lattices in a common rational realization whenever that comparison has actually been produced. If V is a fixed K-vector space and L_v are compatible O_{K_v}-lattices, standard outside finitely many places, their intersection

$$
M=\{x\in V:x\in L_v\text{ for every finite }v\}
$$

is the global lattice, with the expected completions. This construction does not apply to an arbitrary list of unrelated p-adic representations. The common V and its comparison maps are part of the theorem to establish.

At infinity attach the actual Hodge metric to that same global lattice. Its theta sum is a diagonal sum over V with all finite integrality conditions imposed, not a product of independently chosen local theta sums. Model changes and rational scalar changes must satisfy the product formula; one cannot improve the archimedean estimate by rescaling only the infinite component of a canonical map.

## 3. State the missing lift as an actual obstruction

Let $r:C^\bullet\to D^\bullet$ be the original adelic boundary map. Let $F^\bullet$ be an independently defined candidate for the relevant Hodge contribution, and let $i:F^\bullet\to C^\bullet$ be its geometric comparison.

The obstruction to lifting i through Fib(r) is

$$
\mathfrak o(i,r)=[r\circ i]\in
\operatorname{Hom}_{D}(F^\bullet,D^\bullet).
$$

If this class vanishes, the exact Hom sequence of the localization triangle supplies a lift. In suitable chain models the required datum is a homotopy h satisfying

$$
r i=d_Dh+h d_F. \tag{3.1}
$$

Then (i,h), with the chosen fibre sign convention, defines $F\to\operatorname{Fib}(r)$.

This is stronger than having matching dimensions or knowing that the sum of residues is zero. It also makes the local-to-global issue explicit: vanishing after rational period-ring comparison does not automatically annihilate an integral torsion obstruction or give compatible, inexpensive integral homotopies. The admissible lifts have a translation ambiguity coming from the degree-minus-one Hom terms in the exact sequence; its integral size must be controlled rather than suppressed.

**Do not define F to be ker(r).** The intended Hodge sector must first be identified from the geometry. For X/O_K the complex fibres are curves, so literal H^{2,0}(X_sigma) is zero. The classical extreme total-degree-two contribution is not obtained by renaming the relative F^1 of a curve. Nor does relative Hodge membership imply zero residue: dT/T on a Tate annulus is the elementary regression.

Published compact-support comparisons are relevant here. [DN, Proposition 4.24] gives rational comparison maps for ordinary and compact-support cohomology, compatible with cup products and their mixed pairing. It does not assert the new arithmetic norm inequality, nor does it identify integral lattices without further work. Keep this theorem available as an external input with its hypotheses, and separately prove the integral attachment required by (3.1).

**First acceptance test:** specify F, C, D and the exact maps in one fixed class of semistable curves. Compute the obstruction and the allowed lift ambiguity. A new record containing an assumed Hodge lift is not a construction of (3.1).

## 4. A better archimedean theta quantity: a nonnegative exact decomposition

The positive Gaussian mass of a polarized period lattice is not the only theta observable. It loses the linear cusp scale in the elliptic experiment. Normalized holomorphic theta data retain that scale.

Let X be a compact Riemann surface of genus g, let $d\nu=\nu^g/g!$ be the probability measure on its Picard torus, and put

$$
H_\theta(X)=\int_{\operatorname{Pic}^{g-1}(X)}\log\|\theta\|\,d\nu,
\qquad
J_\theta(X)=-H_\theta(X)-\frac g4\log2.
$$

The logarithmic singularities are integrable. In the normalization of [W], $\int\|\theta\|^2d\nu=2^{-g/2}$, so Jensen gives $J_\theta\ge0$. Let $\varphi(X)\ge0$ be the Kawazumi–Zhang invariant. Wilms's identity is

$$
\delta_F=-24H_\theta+2\varphi-8g\log(2\pi).
$$

**Deduction.** Define the fixed genus constant

$$
\kappa_g=2g\log(2\pi^4)=8g\log(2\pi)-6g\log2.
$$

Then

$$
\boxed{\delta_F^*:=\delta_F+\kappa_g
       =24J_\theta+2\varphi\ge0.} \tag{4.1}
$$

This is an exact change of normalization, not replacement of delta by its positive part. It provides a positive two-term quantity with the correct geometric scale. It neither asserts that J_theta is the old Gaussian theta mass nor installs a metric on an unconstructed arithmetic Hodge object.

Set $A_\infty^*=d^{-1}\sum_\sigma\delta_F^*(X_\sigma)$ and $B^*=D_{\rm fin}+A_\infty^*=B+\kappa_g$. Both summands of B* are nonnegative. Replacing B by B* in the target changes only the genus-dependent additive constant. This avoids a hidden error in coefficient comparisons: the unshifted delta itself can be negative.

A useful conditional norm conversion is now immediate. If an ACTUAL map satisfies

$$
\log\|u_X\|\le aJ_\theta(X)+b\varphi(X)+C,
\qquad a,b\ge0,
$$

then

$$
\log\|u_X\|\le\max\{a/24,b/2\}\,\delta_F^*(X)+C. \tag{4.2}
$$

The task is to derive its left inequality from the original map. Formula (4.2) is not a substitute for that derivation. Importing [W] does not make the project a different theory: it supplies the analytic estimate that the adelic comparison is meant to consume.

## 5. Direction of the map and its determinant cannot be omitted

Suppose the geometric construction really produces a nonzero INTEGRAL map of arithmetic lines

$$
\alpha:\lambda^{\otimes a}\longrightarrow M,
\qquad a>0,
$$

with both metrics specified independently. Its exact degree formula is

$$
\widehat{\deg}M-a\widehat{\deg}\lambda
=\log\#\operatorname{coker}\alpha
 -\sum_\sigma\log\|\alpha_\sigma\|.
$$

Consequently,

$$
\boxed{
 a h_\lambda=d^{-1}\widehat{\deg}M
 -d^{-1}\log\#\operatorname{coker}\alpha
 +d^{-1}\sum_\sigma\log\|\alpha_\sigma\|.
} \tag{5.1}
$$

An **upper** bound on this map's norm is useful for an upper bound on h_lambda. An upper bound for the inverse map is not the same assertion. For a merely rational map, the negative part of its finite divisor gives an additional positive denominator cost; record that cost before discarding any finite term.

There is also a categorical issue: an arbitrary map between perfect complexes does not automatically produce a canonical nonzero map between their determinant lines. For an actual triangle

$$
F\longrightarrow C_c\longrightarrow R\longrightarrow F[1]
$$

one has $\det C_c\simeq\det F\otimes\det R$. The residual determinant R is still present. A claimed map out of lambda must explain its rank matching, its relation to det F, and the nonzero section or comparison used for det R. Defining M using the desired height difference, or setting the norm of det R by the target inequality, is circular.

The theta alternative is to retain the actual metrized subquotient and prove its lifting and ambient theta estimates directly. That avoids a fictitious determinant map, but it does not avoid the ambient estimate. Neither presentation permits deleting the complementary object.

### Coefficient test

After deriving (5.1), suppose genuine estimates yield

$$
a h_\lambda\le uD_{\rm fin}+vA_\infty^*+k d_K+C.
$$

For the coefficient-3 genus-three target, a simple sufficient test is

$$
\boxed{u\le a/3,\qquad v\le a/3,\qquad k\le ab/12,} \tag{5.2}
$$

with the fixed normalization constants included in C. This uses positivity of D_fin and A_infinity*. The power a is determined by the geometric comparison, not a freely adjustable parameter. A larger u or v may still be compensated by a separately proved correlated negative term; dropping such terms and then claiming (5.2) is not valid.

## 6. Worked analytic adapter: cancel negative Green terms before bounding

This section gives a concrete deduction for an actual geometric map. It is a diagnostic for norm estimates, **not** a replacement of the adelic programme by the previously explored high-power point-evaluation route.

For a genus-three Riemann surface X, take distinct points P1,P2,P3 for which

$$
\mathrm{ev}_P:H^0(X,\omega_X)\longrightarrow
\omega_{P_1}\oplus\omega_{P_2}\oplus\omega_{P_3}
$$

is an isomorphism. Let D(P) be the norm of its determinant, with the Hodge metric on the source and the tensor product of Arakelov cotangent metrics on the target. This is a line-map norm, not a bound on the norm of the inverse matrix.

Write $g_X(P,Q)=\log G_X(P,Q)$ with $\int_Xg_X(P,Q)\mu(Q)=0$. In [W, Section 2.2, printed p.8], the bosonization normalization gives, away from its zero loci,

$$
\log D(P)=\frac18\delta_F(X)
 +\log\|\theta(P_1+P_2+P_3-Q)\|
 +\sum_{i<j}g_X(P_i,P_j)-\sum_i g_X(P_i,Q). \tag{6.1}
$$

The last terms have negative coefficients. A bound on sup g_X does not bound their negatives. In particular, as Q approaches P_i, theta vanishing cancels the Green singularity; independently replacing each factor by an upper bound destroys this cancellation.

Instead, integrate (6.1) over Q against the canonical probability measure. The left side is independent of Q, all logarithmic singularities are integrable, and every $g_X(P_i,Q)$ has integral zero. Thus

$$
\log D(P)=\frac18\delta_F(X)
 +\int_X\log\|\theta(P_1+P_2+P_3-Q)\|\mu(Q)
 +\sum_{i<j}g_X(P_i,P_j). \tag{6.2}
$$

Now all remaining Green terms have favorable signs. [W, Corollary 5.7] at r=1 gives

$$
\log\|\theta(z)\|\le-H_\theta(X)+\log(5/2),
$$

while [W, Corollary 1.5] at g=3,r=1 gives

$$
\sup g_X\le\delta_F/12+2\log(2\pi)+\log(5/2).
$$

Substitute these into (6.2), and use
$-H_\theta=\delta_F/24-\varphi/12+\log(2\pi)$. One obtains

$$
\boxed{
\log D(P)\le
\frac5{12}\delta_F(X)-\frac1{12}\varphi(X)
+7\log(2\pi)+4\log(5/2).
} \tag{6.3}
$$

Equivalently the right side gives an exponential upper bound for the determinant norm; if the evaluation determinant is zero, that exponential statement is automatically true. The derivation for nonzero determinant requires no lower bound on pairwise distances: the auxiliary-Q singularities have been canceled before estimating.

This is a usable source-faithful analytic adapter. It does not prove a height bound. The target line in this example is the tensor of the actual point cotangent lines, whose arithmetic degree involves point heights. Its degree is not automatically bounded by the permitted boundary data. It is not yet the determinant map of Parshin's global localization.

It is also a useful **coefficient warning**: after discarding the favorable phi term, 5/12 exceeds the simple a=1 archimedean budget 1/3 by 1/12. Thus even a correct, uniform norm theorem can be too expensive for the intended coefficient. This does not establish optimality or rule out sharper analysis, cancellation, or a different actual localization map. It prevents claiming that the presently quoted Green estimate alone closes the target.

## 7. Graph estimates, filtrations, and what remains to glue

Retain the proved-at-paper-level incidence estimate

$$
0\le\beta_\Gamma(t)\le\tfrac12\log\tau(\Gamma).
$$

Before using it, identify the ORIGINAL geometric integral sequence with the incidence sequence and verify its metrics. An isomorphism of rational vector spaces, or equality of Betti numbers, is insufficient.

For an unmarked stable genus-g graph with g>=2, $|E|\le3g-3$ and $\tau\le2^{|E|}$, so $\beta_\Gamma\le(3g-3)\log2/2$. A sum over actual bad places can consequently be bounded by a constant times the full finite-thickness term, **once** the global-to-local decomposition has been proved. Local estimates do not independently establish that decomposition. Nonsplit descent and changes of scalar field may add integral comparison terms.

A useful exact diagnostic for a genuine saturated Hermitian filtration $0=E_0\subset\cdots\subset E_r=E$ is

$$
\sum_{i=1}^r h_\theta(E_i/E_{i-1};t)-h_\theta(E;t)
=\sum_{i=1}^r\beta_i(t),
$$

where each graded piece has the induced quotient metric and
$\beta_i=h_\theta(E_{i-1})+h_\theta(E_i/E_{i-1})-h_\theta(E_i)$. The identity telescopes. It clarifies the missing issue: a graph bound controls only those beta_i for which the geometric sequence is actually a graph-incidence sequence. Cross-component or global extensions introduce further beta_i; a formal associated-graded decomposition does not bound them. An independently prescribed Hodge metric also needs comparison with these quotient metrics.

Do not reduce the local object to the Jacobian cycle lattice. Retain the metrized graph, component genera and curves, marked branches, and smoothing/trace data. A bridge has no cycle contribution but still carries Green energy and discriminant thickness.

## 8. Two genus-three regressions and the uniformity requirement

The one-parameter degeneration theorem [D, Theorem 1.1] gives

$$
\delta_F(X_t)=-(\ell(\Gamma)+\varepsilon(\Gamma))\log|t|
 -6\log\det\operatorname{Im}\Omega(t)+O(1).
$$

It retains the full polarized graph, not only its cycle pairing. Differences in fixed genus normalization affect the constant, not these leading coefficients. For the one-node tests, put s = -log|t|:

| Degeneration | Incidence theta defect | Required delta behavior |
| --- | --- | --- |
| Genus-three curve, one nonseparating node, normalization genus two | 0 | (11/9)s - 6 log s + O(1) |
| One separating node, components of genera one and two | 0 | (8/3)s + O(1) |

For the first graph the quotient in the incidence sequence is zero. For the second the kernel is zero. Thus these zero defects cannot possibly provide the required linear term. The linear term belongs to the geometric metric/comparison data, as (4.1) and the degeneration theorem make precise.

The epsilon-invariant is not generally a linear sum of independent one-node coefficients. Several simultaneously vanishing plumbing parameters require the full graph expression. Moreover, an O(1) remainder for each specified one-parameter family is not automatically uniform in all families, markings, or degeneration ratios. Rescaling a plumbing coordinate changes the bounded term. Treat these asymptotics as stringent regressions unless a uniform remainder theorem is supplied.

The global Wilms estimates used in Section 6 are valuable partly because they avoid deriving a global bound from unproved uniformity of all plumbing remainders. They still have to be applied to the SAME geometric map, with correct signs, and do not control inverse Green factors or arbitrary auxiliary point heights.

## 9. The next work package

The immediate research task is the construction and analysis of one actual adelic boundary diagram in a declared genus-three class. It is not a new general Berkovich library, not another genus-one full-thickness inequality, and not an assumption package containing the target.

**Work package A — source and lift.** Specify F, C, D, their integral lattices/complexes, all local conditions, and the common rational realizations. Construct i and r from the original geometry. Determine the obstruction [ri], including integral torsion. Produce the nullhomotopy or an explicit, bounded comparison correcting it. Use existing published comparison theorems with exact hypotheses.

**Work package B — graph and component attachment.** Derive the normalization/residue sequence at finite semistable places. Identify the actual incidence block, retaining component cohomology and non-cycle terms. Attach the spanning-tree bound to it. Prove the geometric filtration and metric compatibility before summing errors. Formalizing the graph theorem can proceed in parallel, but is not a replacement for this attachment.

**Work package C — signed archimedean norm.** From the SAME lift/comparison, derive a Green/theta/Quillen norm formula. Cancel singular and inverse factors at the formula level; Section 6 shows one successful averaging mechanism. Try to express the remaining favorable terms through J_theta and phi and apply (4.2), or use Wilms's direct Green estimate. Preserve the actual determinant or residual line and prove its normalization using shared Faltings/DRR–Mumford donors.

**Work package D — global sum and coefficients.** Assemble the diagonal adelic lattice and the actual degree/theta inequality. List source, target, power a, finite divisor/index, metric distortion, graph defects, residual global contribution, and allowed constant dependencies. Verify (5.2), or exhibit an independently proved compensation for any excess. Test the two degenerations in Section 8 and the old horizontal evaluation example on P1_Z. An unbounded new residual must remain an open estimate, not be renamed “boundary.”

The first publishable geometric milestone should be a commutative comparison diagram plus its signed norm identity, with the unresolved global term explicitly identified. The next milestone is a uniform one-sided bound on that term in the chosen class. An arithmetic extension-size computation may remain a secondary diagnostic, but it should not replace the approved adelic compact-support strategy.

## 10. Source ledger and verification scope

- **[W]** Robert Wilms, *New explicit formulas for Faltings' delta-invariant*, [arXiv:1605.00847v3](https://arxiv.org/abs/1605.00847). Theorem 1.1, Proposition 2.1, Section 2.2 (printed p.8), Corollaries 1.5 and 5.7 were checked in the primary PDF, including page images. These fix the theta normalization and the analytic inputs to Sections 4 and 6.
- **[D]** Robin de Jong, *Faltings delta-invariant and semistable degeneration*, [arXiv:1511.06567v2](https://arxiv.org/abs/1511.06567). Theorems 1.1–1.2 and the one-node specializations are the degeneration inputs; their one-parameter scope is retained.
- **[DN]** Frederic Deglise and Wieslawa Niziol, *On p-adic absolute Hodge cohomology and syntomic coefficients, I*, [arXiv:1508.02567v2](https://arxiv.org/abs/1508.02567). Proposition 4.24, checked in the PDF and page image, is a rational compact-support comparison theorem, not an integral metric estimate.
- **[N]** Robin de Jong, *Explicit Arakelov Geometry*, [thesis](https://math.leidenuniv.nl/scripties/RdeJong.pdf), Corollary 1.6.3, printed p.24. The formula and normalization in (1.1) were checked from the page image.
- **Project donors.** The two preceding Parshin research notes record Cais/Liu–Saito, the arithmetic-square construction, and the graph proof. This note does not upgrade their geometric attachment or Lean status. Claude's audit is linked above as an assessment source, not a substitute for the primary mathematical theorems.

The algebraic identities in (4.1), the coefficient 5/12 and constants in (6.3), and the 1/12 budget excess were independently checked with exact symbolic/rational arithmetic in this session. That check verifies only the displayed algebra. The proofs of the norm implication and averaging step are the mathematical arguments written above. No new numerical experiments or Lean certification are claimed.

**Final assessment:** the audit improves the programme without displacing its adelic core. The relevant question is now which actual arithmetic Hodge-localization map admits the required integral lift and a norm estimate within the explicit budget. The graph theorem controls a genuine part of that estimate; the theta log-average and phi identify the correct archimedean scale; neither removes the need to construct and bound the remaining global comparison.
