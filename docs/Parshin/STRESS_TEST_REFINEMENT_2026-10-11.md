# Genus-three BMY: stronger stress-test construction protocol

**Construction priorities superseded:** the [exact global power protocol](STRESS_TEST_CONSTRUCTION_2026-10-11.md) replaces the main three-conic and inverse-cusp constructors below. Its capacity audit finds their generic payment too large. The score conventions and complex cancellation streams here remain supporting material; this document does not certify adequate stress.

**11 October 2026. Design revision; no new stress test executed.** This supersedes the priorities and admission rules of [the previous design](STRESS_TEST_DESIGN_2026-10-11.md). The primary target is **full stable thickness with the field term retained**. The revision changes the objective, the constructors, and what counts as stress. More local contact or more certified algebra is not an adequate outcome by itself.

## Why the completed iteration did not produce enough stress

The [cusp execution report](CUSP_STRESS_2026-10-11.txt) now supplies an ordinary mathematical stable-reduction and height argument, alongside a narrower Lean polynomial certificate. Its archived [construction receipt](sources/cusp_stress_20261011/search.json) records 256 attempts, zero sufficient-cofactor admissions, and a best residual logarithmic ratio about 0.731934. These are existing receipts, not new calculations in this revision. The field-free obstruction is a calibration; it does not defeat the retained-field target.

Three shortcomings of the previous design are substantive:

1. A several-node extension can improve a **reduced-node** score, but additional field discriminant weakens the **full-thickness** target. It cannot be the main adversary here.
2. Forcing one sixth-power divisor by taking a least Hensel lift leaves almost all of the remaining payment uncontrolled. The observed residual near three quarters matches that construction's scale.
3. Requiring a positive asymptotic defect as the only admission criterion confuses meaningful stress with an eventual refutation. We need certified points approaching the full payment threshold from below as well as points crossing it.

The new main construction varies families, suppresses a concrete denominator penalty before searching, and optimizes all remaining payments together. The special cusp pencil receives a capped exceptional-value and coefficient-frontier role.

## The target and the quantity to optimize

Normalize by the semistabilizing field degree. Put

\[
D=D_0+D_1,\quad d_L=\frac{\log|\operatorname{Disc}(L/\mathbb Q)|}{[L:\mathbb Q]},\quad
A_T=2\delta_F+\mathcal L,\quad J=H-A_T.
\]

Here D counts **every stable node thickness**; it is never replaced by a radical or by reduced nodes. H is the actual primitive Petri index, after subtracting twice the separating thickness, and \(\mathcal L\) is the actual archimedean Petri norm. The stable lattices and common metric convention remain required producers. See [the Petri audit](PETRI_SUPPORT_CERTIFICATE_2026-10-10.md) and [the convention record](DISCUSSION_RECORD_2026-10-10_FIFTH_SCAN.md).

For a prespecified coefficient \(\beta\ge0\), the primary target is

\[
T_\beta:\quad W\le3(D+\delta_F)+\beta d_L+C.
\]

Its H-form discrepancy and W-form discrepancy satisfy

\[
G_\beta=J-2D_0-\frac{3\beta}{4}d_L,\qquad
W-3(D+\delta_F)-\beta d_L=\frac43G_\beta+c.
\]

The separate target \(W\le3D+\beta d_L+C\) has H-score
\(H-2D_0+\delta_F/4-\mathcal L-3\beta d_L/4\). Its delta term differs and must be scored separately outside compact complex regions. The convention-dependent c is fixed, not a family-dependent allowance.

Use \(T=1+\max(0,h_F)\) as intrinsic scale. When J is positive define

\[
\rho_\beta=\frac{2D_0+(3\beta/4)d_L}{J},\qquad
\mu_\beta=\frac{W-3(D+\delta_F)-\beta d_L}{T}.
\]

Minimize the **complete** rho, retaining signed archimedean contributions in J. Optimizing H, a plane discriminant, or a single ramification factor is only a construction heuristic. Using J rather than H also admits stress arising from complex approach to H, where \(\mathcal L\) tends to minus infinity.

Freeze the principal test at beta=3. Also report the coefficient frontier at beta=0, 1/2, 1, 2, 3, and 6. For d positive the finite diagnostic \((W-3(D+\delta_F))/d_L\) measures field-coefficient pressure; only an unbounded-height sequence with controlled errors gives an asymptotic coefficient constraint. A positive discrepancy with \(d_L=o(T)\) can challenge every fixed beta. One high ratio does not refute an unspecified C.

Use the economical **certified** semistabilizing field. For beta nonnegative, gratuitous extension can only lower the full-thickness score. A local lower bound for d can exclude a proposed attack; admission needs an explicit upper bound for the chosen field's entire discriminant. Field degree, splitting, wild different, and auxiliary extensions are all part of the record.

## Stress has an intensity ladder, not a counterexample-only gate

The following are operational gates for future execution, not assertions that any points already satisfy them. Require a complete ledger, \(J/T\ge1/4\), and a score interval narrow enough to decide its gate. The choice 1/4 fixes a substantial driver on the intrinsic scale; a separate slower-growth stream can investigate unbounded discrepancies not meeting it.

| Status | Required full payment ratio |
| --- | --- |
| construction scout | any complete ratio; records progress but is not admitted stress |
| near-critical stress at tolerance epsilon | \(|\rho_3-1|\le\epsilon\) |
| adverse stress at tolerance epsilon | \(\rho_3\le1-\epsilon\) |
| asymptotic obstruction | unbounded intrinsic height and a certified unbounded full discrepancy with uniform error control |

Use epsilon=1/4, 1/10, 3/100, and 1/100 in that order. Keep a near-critical row with negative discrepancy: it tests a small remaining allowance. Require the total ledger uncertainty to be at most epsilon J/10. Finite stress remains finite stress; an asymptotic claim requires a sequence argument.

A cohort is successfully stressed only when admitted rows persist through at least three successive intrinsic-height bins with growing driver, or when a certified asymptotic construction replaces that finite ladder. Coefficient-height growth and repeated coarse moduli images do not count. If all complete rows remain far from the threshold, report the best full ratio and the payment that prevents admission. Do not describe them as stressful merely because their local H is large.

## Exact cusp inertia: replace the radical proxy

Retain the pencil

\[
(XZ-Y^2)^2=M^2(X^2+2Z^2)(X^2-8XZ-2Z^2),\qquad P=432M^4-1.
\]

On the certified exceptional-prime progression, the execution report gives

\[
W-3(D+\delta_F)=\frac13\log P+O(1),\qquad
d_{L_M}=S(P)+O(1),
\]
\[
S(P)=\sum_{p\ge5,\ p\mid P}w(v_p(P))\log p,
\qquad w(k)=1-\frac{\gcd(6,k)}6.
\]

The local minimum ramification index is \(6/\gcd(6,k)\). The report also constructs an economical field \(K_0(P^{1/6})\). The fixed wild neighborhoods still need effective precision before an executable numerical ledger can claim a uniform bound. Polynomial verification alone does not supply that precision or the metrized global objects.

| k modulo 6 | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- | --- |
| w(k) | 0 | 5/6 | 2/3 | 1/2 | 2/3 | 5/6 |

Thus, writing \(\sigma=S(P)/\log P\), the beta=3 critical value is **1/9**. The full score is \((1/3-\beta\sigma)\log P+O(1)\). This is not the earlier reduced-node radical threshold 5/18. A prime with valuation six contributes thickness and radical support but zero cusp inertia cost.

An exact decomposition

\[
P=Z^6\prod_{r=1}^5B_r^r
\]

uses squarefree, pairwise coprime B_r, classified by valuation residue r. Primes of Z may also occur in a B_r. Its weighted cost is

\[
S(P)=\frac56(\log B_1+\log B_5)
+\frac23(\log B_2+\log B_4)+\frac12\log B_3.
\]

Optimize these residue classes, not just the size of Z. With only a partial factorization \(P=(\prod p_i^{k_i})R\), first remove every occurrence of each known p_i. Then
\(S_{\rm known}\le S(P)\le S_{\rm known}+(5/6)\log|R|\).
An unresolved R is neither a prime nor a certificate of small inertia. Improving this bound by exact power extraction is allowed.

The old size gate can reject useful candidates. If the sixth-power-free kernel has only valuation residues 3, 4, and 5, its inertia cost is one sixth of its logarithmic size. It can occupy nearly two thirds of log P at the critical threshold, rather than the old sufficient limit 2/15. Price the pattern before discarding it.

### Why the previous lift is structurally weak

For a forced divisor \(Q\mid P(M)\), an ordinary least lift has M on the scale Q, so \(\log P\) is on the scale \(4\log Q\). If Q is a sixth power, its forced power mass is only about one quarter; the remaining logarithmic mass is about three quarters. This is a scale diagnosis, not a theorem excluding unusually short roots.

The sufficient gate \(P=A Z^6\), \(\log A/\log P<2/15\), instead requires forced sixth-power mass greater than 13/15. If the forced Q itself accounts for that saving, it needs

\[
M\ll Q^{15/52},
\]

up to the chosen strict margin and fixed constants, rather than M on the scale Q. Any replacement CRT proposal must declare this short-root window before generating rows. Enumerating more ordinary lifts does not repair the mismatch. Multiple root branches and moving primes are permitted, but their short-root yield and unforced residue mass must be measured explicitly.

### A conditional feasibility warning changes the priority

For every k, \(1\le k/6+w(k)\). Therefore

\[
\log\operatorname{rad}P\le\frac16\log P+S(P),\qquad
\log\operatorname{rad}(432M^4P)\le\frac5{12}\log P+S(P)+O(1).
\]

The coprime abc triple is \(1+P=432M^4\). A beta=3 near-critical growing stream with \(S/\log P\to1/9\) would have abc quality at least \(36/19+o(1)\). Assuming the usual abc conjecture, the second bound forces \(S/\log P\ge7/12-o(1)\); this pencil's asymptotic field-coefficient pressure is then at most 4/7. These are deductions for this fixed pencil, not unconditional impossibility claims or a proof of genus-three BMY. The conjecture's standard formulation is stated in [Ellenberg's paper](https://arxiv.org/abs/math/9909098).

Consequently the cusp power equation is a capped finite exceptional-value challenge and a field-coefficient calibration. It is not a credible sole producer of generic beta=3 stress. A proposed infinite fixed-twist stream also faces the genus-seven Faltings obstruction recorded in the execution report. Main effort must change the family and the competing payments, rather than presume infinitely many extraordinary values of this one polynomial.

### A real point generator for the capped cusp cohort

Write \(P=KT^3\) with K positive and cube-free. Generate integral points on the explicit Mordell twist

\[
E_K:\ y^2=x^3+27K^2,\qquad x=3KT,\quad y=108KM^2.
\]

Filter for x/(3K) integral and positive, and y/(108K) a positive integer square. These equations recover M and T exactly. Vary the normalized twist K; repeatedly solving equivalent cubic twists is not new coverage. Use local congruence sieves before integral-point work.

Next extract or certify \(T=RZ^2\). The safe bound
\(S(P)\le S(K)+(1/2)\log R\)
prices a cube residual as well as the sixth-power part. With subleading K-cost, an ordinary cube profile has pressure rho_3 about 3/2, versus 15/2 for a squarefree P. A square part taking more than one third of log T can reach the critical cusp cost, subject to the remaining kernel and model errors. Neither integral points nor the required square coordinate are presumed to exist at each scale.

The solver is a specified producer rather than an instruction to solve an unspecified high-genus equation. It must record rank and saturation evidence before claiming a complete list; [Magma's documentation](https://magma.maths.usyd.edu.au/magma/handbook/text/1567) distinguishes integral-point searches using supplied Mordell–Weil data. An incomplete subgroup search remains a valid source of individual verified points, not a completeness certificate. Solver fields are auxiliary; they do not silently become the curve's stabilizing field.

## Main constructor: contact at three sets of primes, then inverse cusp design

Choose three smooth rational conics Q0,Q1,Q2, with no common projective zero over an algebraic closure, and use

\[
F=(uv)^2Q_0^2+(uw)^2Q_1^2+(vw)^2Q_2^2.
\]

Take pairwise coprime positive u,v,w in a common size window. At a prime dividing u, Q2 is the dominant double conic. Dividing by the unit \((vw)^2\) gives an actual weighted proposal
\(Q_2=uU\), \(U^2=-Q_0^2/w^2-Q_1^2/v^2\).
If Q2 is smooth and its branch octic is simple, this has smooth hyperelliptic reduction and candidate contact \(v_p(u)\), with no stabilizing ramification. The analogous statements hold cyclically for v and w. Thus H-contact can be accumulated at three disjoint prime sets without adding an artificial A+B pole. Prove the canonical-lattice comparison and exclude the conics' exceptional primes before counting that contact.

Vary the conics across families. There is an independent dimension route: three quadrics with no common projective zero over an algebraic closure form a regular sequence, and their degree-four multiples span all 15 quartic coefficients, with the three Koszul relations. Hence the differential \(\sum_i2\alpha_iQ_i\,dQ_i\), with nonzero weights alpha_i, can be surjective before taking projective-coordinate equivalences. Certify the actual six-dimensional moduli rank, automorphism locus, and a smooth compact complex patch. Choosing symmetric conics that share points or preserve a Klein-four quotient defeats this purpose.

The generic residual singularity is still a nonseparating node. Its stable cost is its **full valuation**. Making its discriminant factor a sixth power does not reduce D0. The main adversary must redirect a large fraction of that residual mass into separating stable replacements, while controlling the remaining nodal mass.

At a selected residual prime p at least 5 with p not dividing uvw, require the conics to remain a regular sequence over the algebraic closure of the residue field, and impose an actual A2 normal-form chart

\[
y^2=x^3+\alpha_p x+\beta_p+
\text{integral terms of weighted degree greater than 6},
\]
\[
v_p(\alpha_p)\ge4k,\qquad v_p(\beta_p)\ge6k,
\qquad
4(\alpha_p/p^{4k})^3+27(\beta_p/p^{6k})^2\text{ a unit}.
\]

Use weights 2 for x and 3 for y, with a unit cubic coefficient; p is outside 2 and 3. The substitution \(x=p^{2k}X,y=p^{3k}Y\) supplies a smooth elliptic-tail equation over the original local field. Require a smooth genus-two normalization and a non-Weierstrass attachment. The proposed stable node has thickness k and is separating, the local cusp discriminant has valuation 12k, and this replacement needs **no new ramified field extension**. These claims must be realized by the actual birational node chart, stable lattices, and gluing, as in the cusp report. A singularity label alone does not certify them.

This is an inverse construction: select residue-rational singular points and lifted tangent directions, impose the weighted jet conditions on the quartic, and then solve for the conic coefficients and u,v,w. Produce an actual conic seed with the desired cusp and a full-rank coefficient map over each selected residue field; characteristic-zero parameter counting does not guarantee those seeds. Include the incidence and normal-form conditions, not only one discriminant congruence. Use at least two residual primes, and include unbalanced cusp depths alongside balanced ones. Preserve the independent H-prime conditions. Each solve prices its modulus, actual free dimension, branch simplicity, and coefficient growth.

Optimize the **unredirected** nodal cofactor after dividing out certified double-conic and cusp factors. Account separately for any collisions, extra nodes, and different introduced elsewhere. The plane discriminant is used only to organize that audit. A large forced cusp factor with a large remaining nodal factor is a scout, not admitted stress.

Build three levels: a single certified local cusp replacement; simultaneous H-contact and two stable cusp replacements; then the complete global payment frontier across intrinsic-height bins. If the conic ansatz proves rigid or its unavoidable residual D0 cost already exceeds J, retire it. Local power forcing is not allowed to conceal that obstruction.

The moving-prime loop takes a costly nonseparating prime from the current residual ledger and imposes \(F=F_x=F_y=\det\operatorname{Hess}F=0\) in its residue chart, with rank-one Hessian and nonzero cubic jet. Lift its actual two versal coordinates to the weighted bounds above while freezing earlier contact and cusp congruences. Check the constraint Jacobian, lattice index, available integer-box volume, and height increase before lifting. Recompute the **entire** payment after each mutation; a new cofactor can cost more than the node removed. Keep only improvements or distinct tradeoffs on the full frontier.

Do not demand an infinite stream with a fixed field and fixed nonseparating bad support. Separating stable fibers are of compact type and do not create bad reduction of the Jacobian; under those fixed conditions, Shafarevich–Faltings finiteness and Torelli allow only finitely many curves. This uses [Faltings' finiteness theorem](https://math.uchicago.edu/~drinfeld/Deligne%27s_conjecture_Manin_conf/Faltings_argument/Faltings.pdf). Allow a genuinely moving small D0 support, or changing fields with their different priced. Turning every moving node into a separating tail cannot evade that obstruction.

## Co-primary constructor: a six-direction chart with three smooth pole models

Put \(q=XZ-Y^2\), \(f_0=(X^2+2Z^2)(X^2-8XZ-2Z^2)\), and \(\zeta=t/(t+1)\). Use

\[
q^2=t^4f_0+\zeta^4\left[
t^3(\eta_1X^3Y+\eta_2YZ^3)
+t^4(\eta_3X^3Z+\eta_4X^2Z^2+\eta_5XZ^3)
+\eta_3Y^4\right].
\]

The added Y4 term is essential. A rational map using only the five old perturbations can remove the infinity penalty and create a large nonseparating penalty at t=-1. This construction instead has explicit candidates for smooth reduction at **all three parameter poles**:

| Parameter | Actual limiting-model proposal |
| --- | --- |
| t=0, in the weighted model with \(a=t^2\) | branch quartic \(f_0+\eta_3Y^4\); candidate \(H=2v(t)\), no nodes, when its conic restriction is squarefree |
| t=infinity, set \(Y=tY_1\) rationally | \((1-\eta_3)Y_1^4=f_0+\eta_1X^3Y_1+\eta_2Y_1Z^3+\eta_3X^3Z+\eta_4X^2Z^2+\eta_5XZ^3\) |
| t=-1, clear \((t+1)^4\) | \(\eta_3Y^4-\eta_1X^3Y-\eta_2YZ^3+\eta_3X^3Z+\eta_4X^2Z^2+\eta_5XZ^3=0\) |

At \(\boldsymbol\eta_*=\epsilon(0,0,1,0,1)\), for suitable small nonzero rational epsilon, the last model is the smooth quartic
\(Y^4+XZ(X^2+Z^2)=0\), up to a nonzero scalar. The infinity model is also a small perturbation of the smooth cyclic-four limit. Certify a fixed box around eta_* and \(1\le t\le2\) with smooth complex fibers, branch-simple zero model, and actual rank-six moduli map. Permit nonzero odd eta_1,eta_2; remaining in the symmetric slice does not test general moduli.

Here is an explicit integer constructor. Write \(t=U/V\) in lowest terms and \(\eta_i=r_i/Q\), using one common positive Q coprime to \(UV(U+V)\). Choose the r_i in the declared rational eta-box times Q. Prescribe deep contact at selected primes dividing U and exact integral local profiles for the r_i. Keep \(1\le U/V\le2\). The ranges are finite integer boxes, not an instruction to sample arbitrary quartics.

At a prime dividing Q, t is a unit. After the rational \(Y=tY_1\) coordinate change, the leading primitive plane model is

\[
r_3Y_1^4+r_1X^3Y_1+r_2Y_1Z^3+
r_3X^3Z+r_4X^2Z^2+r_5XZ^3=0.
\]

Require its discriminant to be coprime to Q. Require the corresponding zero, infinity, and minus-one limiting discriminants to be coprime to the relevant supports of U,V,U+V after clearing the fixed denominators. These are explicit gcd certificates; individual factors of Q need not be guessed. They give good reduction only after verifying the displayed primitive models, their unit transitions, and exceptional residue characteristics.

This chart suppresses mandatory pole and common-denominator compensation **before** the optimization. Its remaining stable discriminant is still the hard part. Apply the same inverse weighted-cusp constraints to its five tangential coordinates, keeping the existing contact conditions and pole smoothness. Optimize the unredirected D0 mass and full different; a high sixth power at an ordinary node is still unhelpful.

Maintain fixed eta, moving eta, and jointly growing denominator/contact streams. Varying the family at comparable contact tests family-dependent height constants. Shared denominators, gcd conditions, and independent tangential ranges must be included in the lattice feasibility calculation. If the ranges force the odd parameters to zero, label the row structured rather than generic.

## Square-cover and all-embedding number-field stream

The original rational cusp parameter \(a=U/V\) can require quadratic inertia at an odd denominator valuation. Away from the exceptional set its infinity contribution is

\[
I_\infty(V)=\frac12\sum_{v_p(V)\ {\mathrm{odd}}}\log p.
\]

This comes from the nontrivial involution on the smooth infinity limit. It must be certified in the actual local chart. Square denominators, or a square parameter \(a=t^2\), eliminate this specific inertia channel. They do not eliminate other stable discriminant factors.

For the special pencil with coprime U,V, use the homogeneous cusp factor \(432U^4-V^4\), and price its weighted S **plus** infinity inertia and exceptional terms. The integral formula for P(M) cannot be used unchanged. No apparent cofactor saving qualifies if it moves payment into V.

A concrete all-embedding variant uses \(K=\mathbb Q(\sqrt2)\), \(\epsilon=3+2\sqrt2\), and

\[
t_N=\frac{2\epsilon^N+1}{\epsilon^N+1},\qquad a_N=t_N^2.
\]

Both real t-images lie in [1,2], while parameter height grows. In the unperturbed square-cover chart its cusp factor is
\(432(2\epsilon^N+1)^8-(\epsilon^N+1)^8\).
The squared parameter removes the former odd-denominator quadratic penalty. In the pole-balanced six-direction chart the factor \(3\epsilon^N+2\) is a minus-one pole support: certify its smooth limiting model rather than automatically charging inertia. The tangential denominator support must pass the common leading-quartic gcd test. Any failed smoothness condition returns to the full stable-reduction and different ledger. Use normalized ideal norms and factorization, and control every embedding. The fixed base-field discriminant is not the total stabilizing-field discriminant.

Exceptional local/model errors must be proved bounded or sublinear on the chosen subsequence. Bounded complex coordinates of units alone do not give growing intrinsic height; the denominator map and its actual stable-height comparison are part of the certificate. The unit stream is a constructor, not a claim that its cofactors already meet any stress gate.

## Attack cancellation and complex H-contact explicitly

Compact complex boxes are useful but exclude a genuine adverse direction: approach to H makes the Petri norm small while delta stays bounded. Include smooth H-approach streams with \(\ell_H=-\log|z_H|\) growing, all embeddings controlled, and finite-place denominator costs priced. The leading contribution to \(A_T\) is then \(-\ell_H+O(1)\) in an actual simple transverse chart.

Also use the separating witness and a nonseparating H-intersection producer from the [support audit](PETRI_SUPPORT_CERTIFICATE_2026-10-10.md). In a certified one-node chart with a simple primitive H-coordinate and uniform component geometry, the proposed leading allowances are

\[
A_T=5\ell_s-\ell_H+O(1)\quad\text{(separating)},
\]
\[
A_T=\frac83\ell_s-\ell_H+O(\log\ell_s)
\quad\text{(nonseparating)}.
\]

These require the actual section-norm comparison, not just a determinant vanishing order. Do not use them at singular H-intersections or multiple nodes without their own graph and metric certificate.

Construct ratios \(\ell_H/\ell_s\) on both sides of 5 and 8/3. Include offsets of order one, log ell_s, and a fixed fraction of ell_s; they test bounded, logarithmic, and leading-order compensation separately. Precisely cancelling the leading terms and then dropping the remainder would miss the difficult regime. Continue toward the full rho threshold and record which finite or field payment increases.

For several nodes use actual polarized graphs, with edge-length ratios 1:1, 1:8, 1:64, and successively separated scales. Include bridges, cycles, mixed graphs, and intersections with H. Solve for primitive H-depth that places the **graph-specific full allowance** in a narrow cancellation band. The one-node coefficients cannot be added independently to arbitrary edges. Cover residue characteristics 2 and 3 with actual local producers rather than keeping them forever outside the attack.

## Execution plan and the result that would count

Do not begin another broad census. The next executor must first supply the three-conic contact producer, the pole-balanced chart, the inverse weighted-cusp charts, effective exceptional neighborhoods, and the residual-factor ledger. Use those certificates to build four cohorts: general-moduli contact with inverse cusp allocation; all-embedding square-cover points; H/node cancellation; and capped cusp coefficient-frontier exceptions. The three-conic and pole-balanced ambient families are independent construction routes, not duplicate moduli samples.

Use intrinsic-height bins and normal-contact scales with a declared relation between them. Rational contact \(v_{p_i}(t)=N_i\) requires numerator size at least \(\prod p_i^{N_i}\), before clearing the full equation's denominators. Declare compatible coefficient caps from 64 through 16,384 bits and increase them only when the profile's proven cost requires it. Growing coefficients without growing intrinsic height does not advance a stress bin.

The first stage permits 128 constrained proposals per cohort at each selected feasible scale. At least 80 percent of construction effort belongs to the inverse-cusp, moving-family, and cancellation cohorts; the fixed cusp pencil gets at most 10 percent. Ordinary points and known Ciani/Picard compensation controls are calibration, not substitutes. Fixed-prime towers alone cannot fill the moving-prime allocation.

Keep at most 20 non-equivalent candidates on the full payment frontier per cohort and scale. Each candidate records H, D0, D1, signed delta, Petri norm, the complete different, field degree, intrinsic height, forced valuation classes, all remaining cofactors, and its stress status. Rank with certified score bounds in the correct direction. An unresolved prime or uncertain metric yields an incomplete row. Full accounting includes contents, coordinate changes, tangential denominators, infinity-limit discriminants, wild primes, and auxiliary extensions actually used to define or stabilize the curve. Record solver-only fields separately without adding them to d_L.

Set a finite manifest budget for every lattice/power solve and factorization. Record failure at the feasibility, construction, factorization, local-model, or stress-admission stage separately. A constructor is expanded only after it improves the complete ratio frontier across scales; otherwise change its equations or retire it. Repeating a zero-yield least-lift scan at higher primes is not the next stage.

The execution deliverable is a **stress dossier**, not merely a certificate inventory: at least one near-critical or adverse sequence of complete rows across the height ladder, an asymptotic coefficient constraint when justified, and an explicit account of the payment transferred at each refinement. If no cohort reaches the admission bands, the honest result is that adequate stress has not yet been generated. This revision does not claim otherwise in advance.

The reduced-node several-node extension campaign remains a separate optional project under the [ramification complement](PARSHIN_VERSION_RAMIFICATION_COMPLEMENT_2026-10-09.md). Its gains must not be reported as progress against T_beta. No formal identity, field-free example, or fixed-family control completes the retained-field full-thickness stress programme.
