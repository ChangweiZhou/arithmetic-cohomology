# Genus three stress test with an exact global power constructor

**Execution update:** the [bounded four-chunk run](NORM_STRESS_EXECUTION_2026-10-11.txt) inspected 1,152 source profiles and 2,723,840 divisor pairs, producing zero algebraic seeds. This design did not achieve adequate stress in that run. The original design statement below is preserved as its specification.

**11 October 2026. Design and future-use generator; no new stress campaign executed.** This replaces the construction priorities in the [previous refinement](STRESS_TEST_REFINEMENT_2026-10-11.md). The target remains
\[
W\le3(D_0+D_1+\delta_F)+3d_L+C.
\]
The main change is an exact simultaneous power construction with a priced denominator. It removes the unspecified residual-discriminant search. Its arithmetic equations may have no solutions at the requested pressure; that is a measurable constructor failure, not evidence for BMY.

**Same-day reverse audit:** the [executed reverse analysis](STRESS_REVERSE_OBSTRUCTION_2026-10-11.txt) proves fixed-source genus-15 finiteness and rules out high-pressure polynomial streams under explicit polynomial coprimality gates. Ordinary Q-abc would also cap all integer seeds at `log U / log s <= 1/5 + o(1)`, independently of the four chunk allocations. A bounded exact search inspected 524,288 pairs and found no seed. A concrete smooth control curve was checked, but no complete near-critical stress row was obtained. Thus the planned pressure scales below are construction objectives, not demonstrated feasible scales; their arbitrary-integer feasibility remains unresolved unconditionally.

The [campaign manifest](STRESS_TEST_CAMPAIGN_2026-10-11.json) fixes budgets and admission rules. The [generator](../../scripts/design_genus3_norm_stress.py) implements the finite factor-allocation step for future execution. Its default command validates the design only. Construction requires an explicit input file and flag, and emits algebraic seeds, never certified stress rows.

## Why the earlier main constructor was too weak

Three independent contact supports do not increase intensity by themselves. For fixed generic conics, the three-conic quartic has coefficient degree four in u,v,w. Its degree-27 plane discriminant factors as
\[
\operatorname{Disc}F=(uvw)^{28}R,\qquad \deg R=24.
\]
On a compact smooth normalized patch with \(u,v,w\asymp M\), this predicts \(H=3\log M+O(1)\) and generic nodal payment \(D_0=24\log M+O(1)\): \(2D_0/H\) is about 16. Reaching the critical ratio requires removing at least fifteen sixteenths of that residual mass, even before the field term.

An A2 chart with \(\alpha\in p^{4k}\), \(\beta\in p^{6k}\) imposes congruence index \(p^{10k}\) in its two versal coordinates. Ordinary coefficient growth can recreate more discriminant mass than its \(12k\) saving. A box-volume forecast is a density estimate; it cannot prove that exceptional short representatives do not exist.

There was also a geometric error in the proposed mutation loop. A node has invertible Hessian modulo p. A lift preserving that residue class keeps the Hessian invertible and cannot turn the node into a cusp. Replacing the residue class means rebuilding the global point and pricing its new cofactor.

These facts demote generic inverse-cusp CRT to an experimental control. Promotion requires an actual global factor identity or an exceptional short-representative certificate and a better complete score. The discriminant degree and multiplicities \(28H+12D_1+D_0\), for the stated simple local models, are recorded in [Ottaviani and Sernesi, page 1765](https://people.dimai.unifi.it/ottaviani/pubblic/singmorleyfinal.pdf). They are not a rule for every singular plane model.

## The score and the required pressure

Use the stable lattices and metrics from the [Petri support audit](PETRI_SUPPORT_CERTIFICATE_2026-10-10.md). Normalize arithmetic quantities by the semistabilizing field degree. Put
\[
A_T=2\delta_F+\mathcal L,\quad J=H-A_T,\quad
G_3=J-2D_0-\frac94d_L,\quad
\rho_3=\frac{2D_0+(9/4)d_L}{J}.
\]
The actual W-discrepancy is \(4G_3/3+c\). Keep the convention constant c and every finite model/metric error; unknown constants are not zero.

For intrinsic scale \(T=1+\max(0,h_F)\), require a certified \(J/T\ge1/4\). Construction milestones are complete ratios at most 4, 2, and 5/4. They document an improvement, but do not complete the strong-stress goal. Strong stress requires \(|\rho_3-1|\le1/10\); the principal band is \(|\rho_3-1|\le1/50\). A certified ratio below one is a separate adverse status. Each band needs total score uncertainty at most one tenth of its width times J.

Maintain admitted rows in three successive intrinsic-height bins with growing J. Negative discrepancies close to zero count as stress. One positive finite discrepancy cannot refute an unspecified C. Report the coefficient frontier for beta=0, 1/2, 1, 2, 3, 6 separately.

For interval ledgers, rank with numerator upper bound divided by denominator lower bound, with a positive denominator. Use both ends of the resulting ratio interval for near-critical admission. A partial factorization, unpriced pole, missing wild chart, or unresolved metric yields an incomplete seed.

## A two-parameter family with an explicit complete discriminant

Let \(q=XZ-Y^2\), \(f_0=X^4-8X^3Z-16XZ^3-4Z^4\), and
\[
C_{a,c}:q^2=a^2(f_0+cX^2Z^2),\qquad a=u/v,\quad c=r/s.
\]
Take reduced fractions, s positive, and impose coprime supports outside 2 and 3 for u,v against s and B. Define
\[
B=r^2-432s^2,\qquad
P=(sv^2-ru^2)^2-432s^2u^4.
\]
The displayed integral equation and its plane discriminant are
\[
F=sv^2q^2-su^2f_0-ru^2X^2Z^2,
\qquad
\operatorname{Disc}F=-2^{34}s^{15}v^{18}u^{28}B^4P^2.
\]
This is an algebraic design identity in the repository normalization
\(\operatorname{Disc}F=4^{-7}\operatorname{Res}(F_X,F_Y,F_Z)\); it is not a stable-discriminant identity. One derivation writes F as \(AY^4+Q_2Y^2+Q_4\) and uses
\[
\operatorname{Disc}F=2^{-8}A^{-3}
\operatorname{Disc}(Q_4)\operatorname{Disc}(Q_2^2-4AQ_4)^2.
\]
The two binary discriminants are \(-64s^2u^4P^2\) and \(-2^{18}s^8u^{12}v^{12}B^2\). Thus there is no unspecified nodal cofactor in this ansatz.

Under the stated support gate, F is primitive away from 2 and 3. If its exceptional content is divided out, divide this discriminant by the twenty-seventh power of that content. The generator's stronger coprimality gate makes its displayed equation primitive at every prime.

The local producer has the following specific tasks, away from 2 and 3 and from unhandled support intersections.

| Support | Stable model and normalized ledger |
| --- | --- |
| u | smooth double-conic cover; \(H_p=v_p(u)\), no nodes or ramification |
| v | smooth cyclic-four infinity limit; quadratic inertia only at odd valuation |
| B | genus-one main component and two elliptic tails; \(D_{1,p}=v_p(B)/3\), \(H_p=D_{0,p}=0\) |
| P | genus-two main component and one elliptic tail; \(D_{1,p}=v_p(P)/6\), \(H_p=D_{0,p}=0\) |
| s | two elliptic components joined by two nonseparating nodes; \(D_{0,p}=v_p(s)\), \(H_p=v_p(s)/2\), quadratic inertia at odd valuation |

In particular, the c-denominator is expensive. For its explicit weighted chart, set \(\epsilon=\sqrt s\) and use
\[
XZ=\epsilon W,\qquad
rW^2=(v/u)^2(XZ-Y^2)^2-f_0.
\]
At epsilon zero, XZ=0 gives the two smooth elliptic components. At their two attaching points W is a unit étale-locally, so XZ=epsilon W gives thickness \(v_p(s)/2\) at each node. The canonical-ring multiplication supplies the proposed primitive Petri parameter epsilon. Realize these generators on the actual stable canonical lattices before admitting its H-entry. Unit twists may remain in the model; nonsplit nodes do not require gratuitous global splitting fields.

At B=P=0 the replacement has a rational main component with three elliptic tails. Use its actual three-cusp chart or exclude the intersection. The minimal tame index is \(6/\gcd(6,v_p(B),v_p(P))\); adding two independent different costs would overcount.

The quotient elliptic invariant is \(j=1728-4c^2\), so c varies genuine geometry. This remains a bielliptic, two-dimensional structured cohort. It is not six-dimensional moduli coverage, and no Ciani consumer applies without its extra hypotheses.

## Make both cusp factors sixth powers

Choose positive coprime integers A,b and let
\[
\alpha=A+b\sqrt3,\quad
r_0=A^6+45A^4b^2+135A^2b^4+27b^6,\quad
s_0=\frac{Ab}{2}(A^2+b^2)(A^2+9b^2).
\]
Then \(\alpha^6=r_0+12s_0\sqrt3\) and
\[
r_0^2-432s_0^2=(A^2-3b^2)^6.
\]
The expression for s0 is always integral. Primitive A,b have \(g=\gcd(r_0,s_0)\) dividing 54. Set \(r=r_0/g,s=s_0/g\); this changes only fixed 2/3 factors.

Use the square parameter \(a=(U/V)^2\). Seek integers C,D and \(\kappa\in\{-1,1\}\) satisfying
\[
\kappa(C+D\sqrt3)^6
=s_0V^4-(r_0+12s_0\sqrt3)U^4.
\]
Both cusp norms then have valuation divisible by six at every prime at least 5:
\[
B=\frac{(A^2-3b^2)^6}{g^2},\qquad
P=\frac{(C^2-3D^2)^6}{g^2}.
\]
The numerator contact survives only after checking \(\gcd(U,V)=1\) and \(\gcd(UV,sB)=1\) outside the exceptional set. A norm identity that cancels that contact is rejected.

Choose \(1/10\le A/b\le1/9\) and \(1\le(U/V)^2\le2\). This puts c safely above 22 and both cusp factors away from zero at the complex place. A closed subbox has bounded \(A_T\). All embeddings of a curve defined over Q give the same complex fiber. In this box both real values on the right-hand side of the norm equation are negative, so kappa=-1 is the relevant real profile.

### The finite factor-allocation solver

Write \(T_0=Ab(A^2+b^2)(A^2+9b^2)=2s_0\). Supply four pairwise coprime chunks
\[
U=U_CU_DU_EU_F,\qquad \gcd(U,6T_0)=1.
\]
For every allocation \(C_0D_0E_0F_0=T_0\) of positive integer factors, impose
\[
C=C_0U_C^4,\quad D=-\kappa D_0U_D^4,
\quad E=E_0U_E^4,\quad F_1=F_0U_F^4,
\]
\[
C^2+D^2=E,\qquad C^2+9D^2=F_1.
\]
These equations give the required anti-invariant part of the sixth-power equation exactly. Finish with the exact fourth-power filter
\[
V^4=\frac{r_0U^4+\kappa\,\operatorname{Re}(C+D\sqrt3)^6}{s_0}.
\]
Check the full norm equation again after the filter and primitive normalization.

This is a finite system of two explicit generalized-Fermat equations and one fourth-power filter. Factor T0 once; no huge unstructured P factorization is required. Enumerate candidate divisors C0,D0 with \(C_0D_0\mid T_0\), then determine E0,F0 by the two equations. Modular power-residue filters can precede expensive allocation work. Do not discard nonprimitive C,D: their factors at T0 are valid allocations.

Completeness is conditional on exhaustive certified divisor data and unexhausted budgets. Composite factor blocks give valid individual seeds but only a partial allocation search. A supplied reference to a certificate is not its verification.

For future construction, the input JSON has integer fields A,b; an array U_chunks in the order C,D,E,F; and T0_factor_blocks, an array of [base, exponent] pairs whose product is T0. Bases must be pairwise coprime, at least two; exponents must be positive. The generator checks their product within the divisor budget, but does not certify primality. Optional coefficient_bit_cap selects a manifest scale; its default is the largest cap. It bounds input integers and primitive output coefficients. The command with only the manifest validates design configuration. Explicit construction additionally requires the --construct flag and --seed-file path.

Divisor materialization is capped before enumeration. Every inspected C0,D0 pair, including a rejected pair, consumes the allocation budget. The generator interleaves small and large divisors and visits pairs by diagonal order to avoid spending the whole budget on C0=1. Budget exhaustion reports a partial search; zero emitted seeds is not an exhaustive infeasibility result.

### Prime allocation is part of feasibility

Ordinary balanced source coordinates call for logarithmic chunk sizes in the ratio **1:1:2:2** for C,D,E,F1. A single prime tower cannot replace those four channels.

Before factor allocation, impose necessary prime filters on certified chunk factors. Primes in the E and F chunks must be 1 modulo 4. In chunk order C,D,E,F, the quadratic characters of \(-3s_0,-s_0,s_0,-3s_0\) must respectively be +1. These follow by reducing the fourth-power denominator equation at a prime in that chunk. They are necessary filters, not solutions; the coefficient-dependent fourth-power residue and integer equations remain. The shipped generator accepts prescribed chunks and does not factor or certify these prime filters.

There is an exact exclusion: for \(U=p^n\), \(p\ge5\), \(p\nmid T_0\), and the primitive denominator gate, p divides only one of C,D,E,F1. If C or D contains \(U^4\), then \(U^{16}\le T_0\). If E or F1 contains it, the identities \(E<F_1<9E\) and \(|CD|^2\ge E-1\) give \(U^6<40T_0\). Reaching the first conservative 5/4 scale requires \(U\ge s=T_0/(2g)\), which would imply \(T_0^5<40(2g)^6\le40\cdot108^6\), hence \(T_0<600\). But the declared source box has \(T_0\ge1\cdot9\cdot82\cdot730=538740\). Thus a prime tower cannot reach that scale even after primitive normalization. This exclusion justifies a mandatory moving-chunk constructor, not a larger prime scan.

Some coefficient allocations reduce to Fermat's obstruction \(x^4+y^4=z^2\). Remove such branches by a proven local or Diophantine exclusion. Vary the twist factors T0 across source-height bins; infinite integral solutions for one fixed high-genus twist are not assumed.

## The denominator budget determines the height target

After the local atlas and fixed exceptional neighborhoods are certified, the moving tame ledger is
\[
H=2\log U+\tfrac12\log s+O(1),\quad
D_0=\log s+O(1).
\]
Let \(I(s)=\tfrac12\sum_{v_p(s)\ {\rm odd}}\log p\). An economical field is \(L=K_0(\sqrt s)\), with fixed K0 containing the bounded normalization radicals and certified exceptional stabilization. Its whole discriminant obeys
\[
d_L\le d_{K_0}+I(s)+\log2.
\]
The two sixth-power cusp channels and the square a-denominator require no moving different beyond this field. Prove proper stable descent; auxiliary roots used solely in an étale chart do not silently enlarge L.

For a fixed compact complex box and fixed certified wild neighborhoods, the leading sufficient ratio bound is
\[
\rho_3\ \le\
\frac{(25/8)\log s+C_1}
     {2\log U+\tfrac12\log s-C_2}.
\]
It uses \(I(s)\le(\log s)/2\). Actual factorization of the degree-six product s can improve this bound. C1,C2 are computed producer bounds for the field, stable lattices and metrics; finite admission requires them. A leading inequality alone is not a stress receipt.

Ignoring those fixed constants only to plan input sizes, a target ratio r requires
\[
\frac{\log U}{\log s}\ge \frac{25}{16r}-\frac14.
\]

| Planned complete-ratio ceiling r | Conservative required log U / log s |
| --- | --- |
| 4 | 9/64 |
| 2 | 17/32 |
| 5/4 | 1 |
| 11/10 | 103/88 |
| 51/50 | 523/408 |
| 1 | 21/16 |

Because s has degree six in A,b, the critical input scale is roughly \(U\gtrsim\max(A,b)^{63/8}\), before a margin for constants. This difficulty is now visible in the exact equations, rather than hidden in a cofactor wish. A nonempty near-critical cohort is an arithmetic outcome to establish.

The same compact-box identities give the planning comparisons
\[
\log B=2\log s+O(1),\quad
\log P=2\log s+8\log U+O(1),
\]
\[
D_1=\log s+\tfrac43\log U+O(1),\quad
h_F=\tfrac12\log s+\tfrac23\log U+O(1).
\]
At the critical input rate, \(J/h_F\) tends to \(25/11\), so the positive-height gate does not disappear as the source grows. Primitive coefficient height is \(\log s+4\log U+O(1)\), corresponding to exponent \(75/2\) in \(\max(A,b)\). Use this comparison to choose compatible source and chunk sizes within each manifest bit cap. All these O(1) terms require the same fixed wild, stable-lattice and metric certificates before finite admission.

## Capacity controls and general moduli

A structural control uses multiplication by n on \(y^2=x^3+1\), quotient coordinate z=x^3. Its rational map has degree d=n^2 and branch signature 3,2,6. Send those branch values to a cusp, the quadratic a-infinity limit, and another cusp of the old pencil. Precompose so integer-parameter infinity maps to an ordinary smooth fiber at every embedding.

For n coprime to six, the remaining weighted inertia degree is
\[
r_{\rm orb}=\tfrac{11}{6}d+2,\qquad
\rho_{3,\rm generic}=\tfrac{33}{8}+\frac9{2d}.
\]
These are degree benchmarks, not observed scores. For n=5,7,11, they provide successively improved structural controls. The lower limit is 4.125, so this route alone cannot produce near-critical stress. Its two untouched cusp factors and its exceptional source factors still need arithmetic pricing; the extra degree two is not an O(1) arithmetic error. The quotient/branch construction is described in [Milnor, sections 4 and 5](https://www.math.stonybrook.edu/preprints/ims04-01.pdf).

Riemann–Hurwitz bounds the saving from any rational degree-d pullback by \(2d-2\), yielding the same lower bound \((11/6)d+2\) for this five-value signature. Making all four cusp channels unramified instead needs a higher-genus source and transfers cost to its points and fields.

A general-moduli family must compete with these actual constructions. Before a new six-direction deformation or complete curve receives a point budget, determine its stable H, D0, full pole/inertia divisor, coefficient-height map, and remaining global factor. For a certified stable cover \(B'\to\mathbb P^1\) of degree N and total ramification R, geometric BMY under its surface hypotheses gives
\[
\frac{\kappa-3\delta}{N}\le4(R/N-2).
\]
Local minimum inertia indices alone do not produce that global cover. Etale base changes do not create intensity.

Continue the [previous refinement's complex H/node cancellation streams](STRESS_TEST_REFINEMENT_2026-10-11.md), including logarithmic remainders, as a second route. General-moduli perturbations of a norm seed must recompute every new factor and the complete score. Losing the sixth-power identities or increasing D0 defeats any presumed transfer of stress.

## Execution contract

First certify the displayed local atlas, the exceptional neighborhood radii, K0, and compact metric bounds. The algebraic generator can produce pending seeds while these tasks proceed; none is admitted prematurely. The design validator checks configuration and pressure-scale algebra only.

Use the manifest's finite seed and allocation budgets at each compatible coefficient scale. Rank algebraic solves by their full predicted denominator tax and exact power profiles. Complete the stable, field and metric ledger only for frontier seeds. Increase a budget after a complete ratio improvement; otherwise change the equations or record failure.

The execution dossier must distinguish no feasible allocation, no fourth-power denominator, lost primitive contact, unpriced stable model, and failure of the pressure band. Report the best certified full ratio even when no strong-stress rows exist. Deliver strong rows across the intrinsic-height ladder or explicitly report that the constructor did not achieve adequate stress.

This design ships an exact generator, a complete support budget and falsifiable capacity targets. It does not claim that its generalized-Fermat system has produced near-critical curves, and it does not convert a certificate inventory into a completed stress campaign.
