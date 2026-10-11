# Genus three arithmetic stress test design

**Superseded execution priorities:** use the [stronger retained-field full-thickness protocol](STRESS_TEST_REFINEMENT_2026-10-11.md). The cusp execution is now documented separately, and reduced-node field-extension gains are not stress against the full-thickness target. This file preserves the earlier design and its distinctions for reference.

**11 October 2026. Revised design for future execution.** The principal adversary is arbitrarily deep hyperelliptic contact at places with zero or fixed finite budget, combined with unusually small payment at every other place. A test qualifies as serious stress only after accounting for the whole corrected discrepancy. Increasing local contact, finding one square factor, or enlarging a random census does not meet that requirement.

The programme has three distinct objectives: certify a structural obstruction to field-free thickness (T); attack the fixed reduced-node coefficients \((3,3/4)\); and test whether any uniform coefficients can survive. The cusp pencil is the first structural candidate and a calibration family. The main general-genus-three search uses six moduli directions, joint control of contact and residual cofactors, and an independent adversary based on field extension. Success on one objective is not success on the others.

This protocol specifies inputs, computations, certificates, scores, and stopping rules. It contains no new stress-test run, numerical receipt, or established counterexample. Numerical claims in the supplied Claude handoff, including the range through 20,000 and the reported margin 5.29, are unverified historical claims and are not acceptance evidence.

## Targets and normalizations

Use the stable genus-three curve over a specified semistabilizing number field \(L\), and divide every arithmetic degree by \([L:\mathbb Q]\). Write

\[
h=h_F(C),\quad W=\overline\omega_{\rm Ar}^{\,2},\quad
D=D_0+D_1,\quad \delta=\delta_F,\quad
\mathcal L=\frac1{[L:\mathbb Q]}\sum_{\sigma:L\hookrightarrow\mathbb C}
\log\|j_\nu\|_\sigma.
\]

Here \(D_i\) counts **stable node thickness**, not plane-discriminant multiplicity or the reduced number of nodes. If the node over \(\mathcal O_{L,w}\) has equation \(uv=\pi_w^n\epsilon\), its contribution is \(n\log Nw/[L:\mathbb Q]\). The primitive hyperelliptic contact is

\[
H=\frac1{[L:\mathbb Q]}\sum_w
\bigl(\operatorname{length}\operatorname{coker}\nu_w-2n_w(D_1)\bigr)\log Nw.
\]

The comparison with actual stable canonical lattices is required before a matrix length can be used as \(H\). Curves generically inside the hyperelliptic locus need a separate section and ledger; their Petri determinant is identically zero.

With the repository's metric conventions, absorb fixed constants into \(c\):

\[
12h=W+D+\delta-c,\qquad
9h=H+D_0+3D_1+\delta-\mathcal L+c',
\]
\[
W-3(D+\delta)=\frac43\bigl(H-2D_0-2\delta-\mathcal L\bigr)+c''.
\]

The three targets have different scores:

| Target | Score whose uniform upper boundedness is required |
| --- | --- |
| (T), \(W\le3(D+\delta)+C\) | \(F_T=H-2D_0-2\delta-\mathcal L\) |
| (B), \(W\le3D+C\) | \(F_B=H-2D_0+\delta/4-\mathcal L\) |
| Original reduced-node Parshin form | \(P_{c_1,c_2}=W-c_1(R_{\rm red}+\delta)-4c_2d_L\) |

Define \(d_L=\log|\operatorname{Disc}(L/\mathbb Q)|/[L:\mathbb Q]\). The balanced reduced-node coefficients \((c_1,c_2)=(3,3/4)\) give **\(3d_L\)** in the W-form. If instead a field term \(\beta d_L\) is added to (T), its H-form score is \(F_T-3\beta d_L/4\). These are different formulations; a radical score for the reduced-node target is not a score for the thickness target with a field term.

The original target and its unspecified coefficients are in [Parshin, printed pages 251–252, equations (9)–(10)](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&option_lang=rus&paperid=1608&what=fullteng). The pair \((3,3/4)\) is this programme's balanced test case, not the full unspecified-coefficient conjecture.

The conventions and conditional geometric bridges are recorded in [the fourth scan](DISCUSSION_RECORD_2026-10-10_FOURTH_SCAN.md), [the Petri support audit](PETRI_SUPPORT_CERTIFICATE_2026-10-10.md), and [the ramification complement](PARSHIN_VERSION_RAMIFICATION_COMPLEMENT_2026-10-09.md). For the standard arithmetic degree and Noether conventions, see [de Jong, sections 4 and 9](https://arxiv.org/html/1711.02990); Proposition 9.6 states the contact/index relation with a proof sketch. That reference does not certify the models of the candidate pencil below.

## What the geometric screen establishes

For a fixed family, compute degrees after constructing a stable cover \(B'\to B\), then divide by its degree. The parameter, its degree, and all ramification indices belong in the certificate. In particular, \(a\), \(a^2\), and the image curve in coarse moduli do not have interchangeable degree tables.

\[
9\lambda_B=H_B+D_{0,B}+3D_{1,B},\qquad
s_B:=3\lambda_B-D_B=\frac{H_B-2D_{0,B}}3.
\]

This is a geometric screen. To conclude that a sequence of arithmetic fibers has positive unbounded defect, also produce the sequence, bounded exceptional-prime terms, and control of its complex fibers. A slope inequality alone is not an equivalence with (T) on every sequence of rational points: boundary proximity changes the archimedean terms. Degree zero also requires control of lower-order terms.

For sequences with all required bounded errors and parameter height \(h_B\to\infty\), the predicted leading W-defect is \(4s_Bh_B\). A positive \(s_B\) calls for certification of that sequence, rather than a larger census. It addresses the specified coefficient-three target; it does not refute Parshin's statement with unspecified coefficients or an allowed field term.

Rank families by \(H_B-2D_{0,B}\), normalized by parameter degree. The ratio \(H_B/(2D_{0,B})\) is secondary and is undefined when \(D_{0,B}=0\).

### Required stress and exclusion rules

Use intrinsic scale \(T=1+\max(0,h_F)\), and require \(h_F\to\infty\) for an asymptotic attack. Parameter or coefficient height is a construction cost, recorded separately, and is not a substitute for intrinsic moduli height. Monitor

\[
\mu_T=\frac{W-3(D+\delta)}T,\qquad
\mu_{\rm red}=\frac{P_{3,3/4}}T,\qquad
Q_{\rm red}=\frac{\max(W,0)}{1+R_{\rm red}+|\delta|+4d_L}.
\]

A positive lower limit of either \(\mu\) is a robust linear-growth obstruction to its fixed target. A zero normalized limit does not prove boundedness: a slower unbounded defect remains possible. A certified \(Q_{\rm red}\to\infty\) is a sufficient obstruction to every choice of fixed nonnegative coefficients in the reduced-node target. Finite ratios only constrain the constants.

For contact-driven thickness stress, additionally report
\(H/T\) and \((2D_0+2\delta+\mathcal L)/H\) when \(H>0\). The construction aims to keep \(H/T\) bounded below and the latter ratio below one with a fixed positive margin. Include each other-prime payment and the signed archimedean term before computing that ratio. For the reduced target, the exact H-ledger instead gives

\[
P_{3,3/4}=\frac43F_T+3(D-R_{\rm red}-d_L)+c''.
\]

This explicitly exposes both difficulties: unbudgeted contact and loss from replacing thickness by reduced nodes. For example, large H can lose to D0 elsewhere; small reduced support can lose to the different or the complex degeneration. Neither partial success is an adverse full score.

The following mechanisms are excluded from the attack budget:

| Mechanism | Role in this design |
| --- | --- |
| Picard H=0 pencil | near-equality and radical-ledger calibration; it does not test hyperelliptic contact |
| Supplied rational two-parameter Ciani family | control for the conditional bound \(W+D_1<2D_0+192\), including quotient switching; leaving the old compact band does not escape that bound |
| Original double-conic line | exact other-prime compensation control, with its dyadic and complex corrections retained |
| Endpoint jets, plumbing, and torsion-incidence equations that are unit multiples of the same residual Petri parameter | independent checks of the contact coordinate; no extra inequality restricting depth |
| Fixed-prime Hensel towers or CRT without a cofactor cap | local calibration or construction proposal; no serious global stress yet |
| Polynomial two-square Ciani pullbacks | excluded once the existing degree-rigidity theorem applies; increasing polynomial degree does not create a new ansatz |

The Ciani exclusion uses [the full-parameter consumer and its realization boundary](CIANI_FULL_THICKNESS_2026-10-10.txt). The two-square and semistable-base feasibility gates are in [iteration XXXV](sources/iteration-thirty-five/parshin_genus3_iteration_xxxv.tex). For a genuinely semistable genus-three surface over a rational base, geometric BMY already rules out a positive thickness slope; a ramified stable cover requires its genus and ramification costs. Formal divisor tuples without a realizable family do not qualify.

Gross–Schoen, theta-null, torsion-incidence, and GIT descriptions may certify an independent identity or computation. Reexpressing H or the same height deficit does not produce a new upper bound. In particular, no remembered GIT contraction statement or unproved metric comparison is an input to this protocol.

## T1 Certify and compare pencils through the double conic

Fix \(q=XZ-Y^2\), and use the weighted model

\[
q=aU,\qquad U^2=f(X,Y,Z),\qquad C_a:q^2=a^2f.
\]

Start with three inputs: the repository's control \(f=X^4+Z^4\); the cusp candidate

\[
f_0=(X^2+2Z^2)(X^2-8XZ-2Z^2);
\]

and deformations of \(f_0\) chosen in T3. General ternary quartics can be added after these cases. Identify scalar and coordinate equivalences preserving the conic, and record repeated moduli images rather than treating them as independent families.

For each input the future exact computation must:

1. Check that \(f|_{q=0}\) has eight distinct branch points, or route a collision to a separate stable-reduction problem. Determine the actual canonical and bicanonical lattices at \(a=0\); the weighted matrix determinant \(-a\) is only usable after this identification.
2. Determine the projective singular locus in every chart, saturating away irrelevant components. Account for \(a=0\), all finite singular fibers, and \(a=\infty\).
3. Classify each singularity using local expansions, not only the exponent of a resultant. For a node determine the completed smoothing equation and whether its stable edge is separating. For a cusp or tacnode construct the stable replacement and its node thicknesses.
4. Determine primitive H-contact on every stable fiber, including the boundary. Record integral Hodge-frame transitions independently of the class identity.
5. Verify both \(9\lambda_B=H_B+D_{0,B}+3D_{1,B}\) and \(12\lambda_B=\kappa_B+D_B\), with the same base-cover normalization. Deriving \(\lambda_B\) from the first identity and substituting back is not an independent check.

The Milnor-number count may detect missing plane singularities. It cannot assign stable boundary degrees: a cusp has Milnor number two but an elliptic-tail thickness governed by its smoothing, and a concurrent-lines fiber can have a smooth stable replacement.

### Certificates required for the cusp candidate

In the chart \(Z=1\), put \(s=a^2\) and

\[
f_0(x,1)=x^4-8x^3-16x-4,\qquad
h_s(x)=x^2-sf_0(x,1).
\]

The proposed singular parameters are \(a=0\) and \(432a^4=1\). The exact package should include the factorization of \(h_s\) at each proposed triple root \(\beta=1\pm\sqrt3\), exclusion of other projective singularities, and the local A2 expansion with a transverse smoothing parameter. For this family, \(Y\mapsto-Y\) supplies a useful independent normalization check.

This is a deliberately special family. Its quotient by \(Y\mapsto-Y\) is \(w^2=s f_0(x,1)\), with constant complex elliptic j-invariant 1728: in the binary-quartic convention \(I=12ae-3bd+c^2\), \(J=72ace+9bcd-27ad^2-27b^2e-2c^3\), its coefficients give \(I=-432,J=0\). Also \((X,Y,Z)\mapsto(-2Z,\sqrt{-2}Y,X)\) sends q to \(-2q\) and f0 to \(-4f_0\), giving \(C_a\simeq C_{ia}\) over \(\mathbb C\). These paper-level algebraic deductions belong in the future exact certificate. Thus four a-values may describe one coarse moduli point; they are not four independent tests. Constant quotient j does not make the genus-three family isotrivial, but it prevents this pencil alone from covering general genus-three behavior.

At each cusp the certificate must show: irreducibility of the quartic; a smooth genus-two normalization; a single elliptic tail; the normalized thickness \(1/6\) per simple cusp parameter; and no primitive H-contact. In particular, determine whether the attachment point on the genus-two component is Weierstrass. The generic rule “cusp becomes an elliptic tail” does not answer this last question. One possible method is to identify the induced involution on the normalization, calculate its quotient genus and fixed points, and compare with the hyperelliptic involution.

There is a concrete proof route: the normalization should retain its genus-one quotient, so the attaching point is fixed by a bielliptic involution distinct from the central hyperelliptic involution of the genus-two component. If it were Weierstrass, two distinct commuting involutions would fix the same smooth point. In characteristic zero a finite stabilizer at a smooth point acts faithfully on its one-dimensional tangent and is cyclic, excluding this Klein-four stabilizer. This resolves the attachment question once the normalization and quotient statements are established on this actual fiber.

The factor \(1/6\) requires a local stable chart. The degree-six change for the model cusp \(y^2=x^3+t\) is described in [Casalaina-Martin, sections 1.1 and 4.1.2](https://arxiv.org/html/1207.1048). Applying that model to this pencil additionally requires proving transversality and tracking the attaching node.

At infinity put \(b=1/a\) and, after the necessary quadratic change, \(Y=a^{1/2}V\). The proposed limiting equation is

\[
(bXZ-V^2)^2=f_0(X,Z),\qquad b=0:\ V^4=f_0(X,Z).
\]

Check that this projective quartic is smooth. Its explicit cyclic-four equation suffices; an identification with the Fermat quartic is unnecessary. Smoothness gives a nonhyperelliptic limit and hence bounded \(\delta\) and \(\mathcal L\) along the integral sequence at infinity. The four concurrent plane lines themselves are not the stable fiber.

If all these certificates hold, the expected degrees **per unit degree of the a-parameter**, not of s, are:

| \(\lambda_B\) | \(H_B\) | \(D_{0,B}\) | \(D_{1,B}\) | \(\kappa_B\) | \(s_B\) |
| --- | --- | --- | --- | --- | --- |
| \(1/3\) | \(1\) | \(0\) | \(2/3\) | \(10/3\) | \(1/3\) |

These are conditional predictions, not accepted inputs. The table \((1,1,0,8/3)\) in the earlier handoff is inconsistent with this proposed stable reduction.

An independent Hodge-degree route is to calculate the residue-frame transitions at zero and infinity, giving the provisional degree one before cusp corrections, and show that each of the four stable cusp lattices subtracts \(1/6\). Merely recovering \(1/3\) from the divisor relation is not a second verification.

### Arithmetic sequence and exceptional primes

Set \(a=M\in\mathbb Z_{>0}\) and \(P(M)=432M^4-1\). Away from a certified exceptional set, the proposed local ledger is:

| Prime condition | Proposed normalized local invariant |
| --- | --- |
| \(p\mid M\) | smooth hyperelliptic reduction, \(H_p=v_p(M)\log p\), \(D_p=0\) |
| \(p\mid P(M)\), \(k=v_p(P(M))\) | one elliptic-tail node, \(D_{1,p}=(k/6)\log p\), \(D_{0,p}=0\), \(H_p=0\) |
| other nonexceptional primes | all finite contributions zero |

Prove the claimed exception set \(\{2,3\}\) from integral branch, singular-locus, and stable-chart certificates. The support of a characteristic-zero polynomial discriminant alone is insufficient. Although \(P(M)\) is prime to 6 and \(\gcd(M,P(M))=1\), the stable lattices at 2 and 3 still require analysis.

The economical first sequence should lie in fixed residue classes modulo \(2^r3^t\). Choose those classes only after proving uniform bounds for the local contributions on the resulting p-adic neighborhoods. Merely requiring \(M\equiv1\pmod6\) is not a certificate of bounded error. A single such arithmetic progression has arbitrarily large M, so testing all residue classes is unnecessary for this purpose.

Conditional on these gates, the predictions are

\[
H=\log M+O(1),\quad D_0=O(1),\quad
D_1=\frac16\log|P(M)|+O(1),\quad
h=\frac13\log M+O(1),\quad \delta,\mathcal L=O(1).
\]
\[
F_T=\log M+O(1),\qquad
3h-D-\delta=\frac13\log M+O(1),\qquad
W-3(D+\delta)=\frac43\log M+O(1).
\]

This is the proposed structural failure of field-free (T). Certification of uniform errors, rather than positive scores on finitely many M, is the acceptance condition.

### Reduced-node and field-discriminant branch

For the same candidate, certify a semistabilizing field with bounded degree, ramification only at the exceptional primes and primes dividing P(M), and bounded normalized different outside P(M). A field of the form \(K_0(P(M)^{1/6})\), for a suitable fixed \(K_0\), is a proposal to audit, not an established semistabilizing field. Unit-root constructions should descend étale-locally; adjoining arbitrary global unit expressions can introduce new ramified primes.

For one rational geometric stable node at each bad place, the repository's complement gives

\[
R_{\rm red}=\log\operatorname{rad}|P(M)|-d_L^{\rm bad}+S_L^{\rm wild}+O(1).
\]

Thus the predicted balanced defect is

\[
P_{3,3/4}=
\frac43\log M+\frac12\log|P(M)|
-3\log\operatorname{rad}|P(M)|
-3S_L^{\rm wild}-3d_L^{\rm other}+O(1).
\]

For tame bad places and uniformly bounded other terms this is, equivalently,

\[
P_{3,3/4}=\frac56\log|P(M)|-3\log\operatorname{rad}|P(M)|+O(1).
\]

The conditional radical threshold is therefore \(5/18\):
\(|P(M)|^{5/6}\ll\operatorname{rad}|P(M)|^3\). The Picard threshold \(1/6\) does not transfer to this pencil. At minimal tame local ramification, \(e=6/\gcd(6,k)\), the reduced node cost is \((1/e)\log p\), whereas the thick cost is \((k/6)\log p\). Record both; a valuation divisible by six can have arbitrarily large thickness with no required ramification.

### Sixth powers that would reach the adverse regime

For this pencil define repeated-prime excess
\(E(P)=\log|P|-\log\operatorname{rad}|P|\). To obtain a positive linear balanced defect, require

\[
E(P)>\left(\frac{13}{18}+\epsilon\right)\log|P|
\]

for a fixed \(\epsilon>0\), together with the certified bounded error terms. This is a threshold on the **whole value**, not on one prime factor. A serious construction stream should aim at

\[
432M^4-1=A Z^6,\qquad
\log|A|\le\left(\frac{2}{15}-\eta\right)\log|P(M)|,
\qquad \eta>0.
\]

Indeed \(\log\operatorname{rad}|AZ^6|\le\log|A|+\log|Z|\) gives
\(\log\operatorname{rad}|P|/\log|P|\le1/6+(5/6)\log|A|/\log|P|<5/18\).
The remaining factor A is therefore the essential constraint. Alternatively certify its radical directly when its size is not small. A high valuation at one prime with an uncontrolled A does not pass.

Search methods may include integral points on superelliptic twists, a sieve for simultaneous prescribed sixth-power divisibility, and lattice minimization with a remaining-cofactor objective. They must report how the residual constraint is obtained. For each fixed nonzero A the smooth projective curve \(AZ^6=432M^4-1\) has genus seven: its degree-six map has four totally ramified finite zeros and two points above infinity. Hence a fixed A, or a finite fixed-S set of twists after extracting sixth powers, cannot supply an infinite rational sequence by Faltings finiteness. Varying A, the field, or tangential moduli is part of the design; its added cost must be included. No infinite perfect-power sequence is presumed.

## T3 Attack contact in six moduli directions

Use the concrete ambient family

\[
C_{a,\mathbf b}:q^2=a^2 f_{\mathbf b},\qquad
f_{\mathbf b}=f_0+b_1X^3Y+b_2YZ^3+b_3X^3Z+b_4X^2Z^2+b_5XZ^3.
\]

On the conic \((X,Y,Z)=(u^2,uv,v^2)\), these five perturbations give
\(u^7v,uv^7,u^6v^2,u^4v^4,u^2v^6\). They are candidate tangential directions complementary to scalar and PGL2 changes of the branch octic at f0. Together with a, the sole transverse H-coordinate, they give a candidate six-dimensional moduli chart. Require an actual Kodaira–Spencer rank-six certificate, stable canonical-lattice comparison, and identification of the automorphism locus before admitting a general-genus-three stream. Parameter count alone is not a dimension certificate.

Certify a fixed closed complex box, initially sought inside \([1,2]\times[-\eta,\eta]^5\), where every fiber is smooth, the moduli differential has full rank on the chosen search subregion, and the relevant section norm is bounded away from zero. Choose a positive rational eta only after the projective singular-locus and chart checks. Smooth plane quartics are nonhyperelliptic, so the compact image avoids both the boundary and H and bounds \(2\delta+\mathcal L\). If this initial box fails the rank certificate, choose a smaller box around a certified full-rank rational point. Its dimensions and analytic bounds must be fixed independently of the future height range. Generic streams must leave the supplied Klein-four subfamilies; automorphisms or a degree-eight product-of-elliptics decomposition send a row to the structured-family stream until their scope is established.

### Simultaneous local conditions and the global payment

At selected primes \(p_i\ge5\), prescribe a branch-simple weighted reduction and deep normal contact
\(v_{p_i}(a)=N_i\), giving target contact \(H_{\rm target}=\sum_iN_i\log p_i\) and zero stable-node budget there. In separate streams prescribe the actual local charts at H intersect D0 with thickness one, and at H intersect D1 with \(\det\nu=s^2h\), fixed or proportional separating thickness, and arbitrarily deep h. Tangential parameters are available to alter other-prime boundary behavior; they are not five additional independent H-contacts.

Use one prime and then two, four, and eight distinct primes from \(\{5,7,11,13,17,19,23,29\}\), with depths \(N_i\in\{4,8,16,32,64,128,256\}\). Include an unbalanced vector with one depth at least four times the others. These are requested local profiles, not assumed globally realizable arithmetic points. Construct points using rational approximation or lattice reduction compatible with the fixed complex box, then optimize the five tangential parameters for the **entire other-prime stable D0 cost**. Price denominators, contents, and coordinate transitions. Keep a Pareto frontier in H-contact, D0, field different, analytic allowance, and coefficient height instead of minimizing a raw resultant alone.

The generic perturbed f is linear in Y. Its plane fiber at infinity has a singularity at \([0:1:0]\), generically an ordinary triple point from \(b_1X^3+b_2Z^3\). Thus denominator primes cannot inherit the special cusp pencil's smooth infinity ledger. Certify their stable replacements and optimize the tangential valuations there as part of the D0 objective. The fixed complex box controls complex fibers at finite a, not these finite-place denominator fibers.

The strong-contact admission threshold is a complete certificate with

\[
2D_0\le\frac34H,
\]

and an archimedean allowance bounded uniformly for the stream. The linear-growth cohort also requires \(H\to\infty\) and \(H/T\ge c>0\) with a fixed c. This operational margin is chosen to force \(F_T\ge H/4-O(1)\) as H grows. Points approaching the critical ratio one from either side should be retained as a separate near-equality stream, with their full scores; they do not meet this strong admission threshold. Local profiles that cannot be globalized under the cofactor budget must be reported as construction failures, not as curves that pass BMY.

CRT alone supplies congruences. It does not bound the remaining discriminant factor and supplies no adverse-score certificate. For each nonzero discriminant factor F with \(|F|>1\) and a known divisor \(Q=\prod p_i^{k_i}\), record \(F=QR\) and

\[
\theta=\frac{\log Q}{\log|F|},\qquad
\phi=\frac{\log\operatorname{rad}Q}{\log|F|},\qquad
\frac{\log\operatorname{rad}|F|}{\log|F|}\le\phi+1-\theta.
\]

This last inequality is a sufficient worst-case cofactor certificate. Treat \(F=\pm1\) directly as an empty prime support, and reject singular generic fibers with F=0. For a linear adverse cusp stream require \(\theta-\phi\ge13/18+\epsilon\) with fixed \(\epsilon>0\); the corresponding Picard gate is \(\theta-\phi\ge5/6+\epsilon\). A positive gap shrinking to zero is not a certificate of linear growth. Smaller residual radicals may improve it and must be certified directly. Rank the remaining cofactor R in the optimization objective. Merely listing impressive k_i without theta and R is excluded from the attack report.

### Number field contact with all complex embeddings controlled

A concrete additional stream uses \(K=\mathbb Q(\sqrt2)\), \(\epsilon=3+2\sqrt2\), \(u_N=\epsilon^N\), and

\[
a_N=\frac{2u_N+1}{u_N+1}.
\]

Both real embeddings have \(1<a_N<2\), approaching 2 and 1, while \(h(a_N)=Nh(\epsilon)+O(1)\). The growing height is in the denominators, not in large complex parameter values. With \(A_N=2u_N+1\), \(B_N=u_N+1\), the identity \(A_N-2B_N=-1\) gives coprime numerator and denominator ideals. The cusp boundary candidate is the homogeneous value

\[
G(u_N)=432(2u_N+1)^4-(u_N+1)^4.
\]

The elementary norm growth is

\[
\tfrac12\log|N_{K/\mathbb Q}A_N|=Nh(\epsilon)+O(1),\qquad
\tfrac12\log|N_{K/\mathbb Q}G(u_N)|=4Nh(\epsilon)+O(1).
\]

Certify H from the ideals of A_N, stable behavior at the ideals of B_N, and the whole ideal factorization of G, including splitting and norms. Conditional on these stable producers, the first rate is the predicted H-rate. Exceptional-prime contributions must be \(o(N)\), proved by applicable fixed-prime bounds or a certified residue subsequence; the unit sequence itself is not a fixed p-adic neighborhood.

Use normalized logarithmic ideal norms and ideal radicals in the full score. The base-field discriminant is fixed; the semistabilizing field's different is still priced. In particular, denominator primes of B_N can require the quadratic change at infinity even though the stable fiber is smooth. Their different has no reduced-node cancellation. The cusp threshold 5/18 transfers only if all such extra costs are \(o(N)\); otherwise retain them and tighten the radical threshold accordingly. Tangential parameters of the form \(r_j+\eta_j(u_{n_j}-1)/(u_{n_j}+1)\) stay in fixed real intervals at every embedding and provide variations within the certified six-dimensional chart. They must be optimized jointly, not declared to improve the cofactor by definition.

For the unperturbed pencil, write \(\ell_G=\tfrac12\log|N_{K/\mathbb Q}G|\) and let \(\rho_G\) be its normalized ideal-radical logarithm divided by \(\ell_G\). With the other model errors sublinear, the balanced gate is
\(\rho_G+d_L^{\rm other}/\ell_G\le5/18-\epsilon\).
For example, if denominator stabilization costs asymptotically \(H/2\), then \(\ell_G\sim4H\) lowers the radical threshold to \(11/72\), below \(1/6\). Sixth-power G alone is then insufficient. Include a joint stream imposing nearly square denominator ideals and powerful G, or stronger powers of G, with both remaining cofactors priced. Perturbed families need their own full boundary ledger rather than this special-pencil formula.

An algebraic unit whose conjugates are all in a fixed bounded coordinate region has bounded normalized height. At fixed degree Northcott finiteness then prevents an infinite growing-height stream. Growing degree does not make that normalized height grow. Unit constructions must therefore certify growing intrinsic height after denominator-producing maps or coordinate rescalings, control **every** embedding, and include the full discriminant of each field. Increasing degree or inspecting only a preferred complex embedding is not stress.

### Future search budget and refinement decisions

Use five construction cohorts: whole-value powers; interior H contact; H intersect D0; H intersect D1; and all-embedding number-field contact. Each cohort has an initial cap of 4,096 construction attempts. Choose profile-compatible coefficient bit budgets from 64, 256, 1,024, 4,096, and 16,384; these are caps on construction cost, not stress scores. For a rational a in the compact interval with \(v_{p_i}(a)=N_i>0\), its reduced numerator already needs at least \(\sum_iN_i\log_2p_i\) bits, up to rounding. One prime at depth 256 needs roughly 595 bits even for p=5; all eight at that depth need roughly 7,681 bits before other constraints. Verify the full primitive equation's feasibility after clearing denominators, with an analogous normalized ideal-height bound over number fields. Never charge a mathematically impossible profile to the generator-failure count.

Fix seed 20261011 for any tie-breaking or stochastic optimization. Up to 64 generic points per cohort are calibration controls, charged to the same cap. Solving a power equation, reducing a congruence lattice, or optimizing tangential moduli is one recorded construction attempt; iterations within an attempt have a declared finite cap in its implementation manifest. Allocate at least 80 percent of generation effort to the constrained adversarial streams; ordinary points and known compensation controls do not fill that allocation.

Allow at most 60 seconds of screening factorization per point, preserving partial results. Maintain at most 20 non-equivalent Pareto candidates per cohort for full certification. A screening failure stays incomplete; it cannot receive an adverse score. Spend the next stage on completing these certificates before increasing the height range. All cost-model changes, heuristic objectives, and rejection reasons are logged. Computational limits are limits of the future search, not mathematical impossibility claims.

Admission counts, fractions of whole-value repeated-prime mass, unforced cofactor sizes, and full corrected margins are the outcome measures. If a cohort produces no strongly admitted points after its declared budget, conclude **this construction did not generate adequate stress**. Increasing ordinary sample counts is not the prescribed next step: change the Diophantine constraints, chart, or geometric mechanism. Conversely, an admitted asymptotic sequence with uniform errors can settle the fixed target without a large numerical census.

Rank complete points by their exact target, not a single universal proxy. For the reduced-node target compute \(P_{c_1,c_2}\) in a specified field. A small plane-discriminant cofactor is only a search heuristic: primes in denominators, contents, resultants, and the exceptional set belong in the local audit.

At every relevant prime:

1. Reduce a primitive integral model and detect its singularities projectively.
2. Identify smooth hyperelliptic contact on the actual weighted stable model, when applicable; extract its local parameter instead of reading a coefficient's valuation in an arbitrary plane frame.
3. Construct each nodal smoothing and its stable dual graph. An edge is of type zero precisely when deletion leaves the graph connected; plane reducibility alone does not decide its type.
4. Route cusps, tacnodes, and wild cases through dedicated stable reduction. Do not convert raw discriminant exponents directly into \(D_i\).
5. Transport the stable Hodge and bicanonical lattices, then compute the Petri Smith lengths and \(H=\mathrm{Ind}-2D_1\).

An unresolved prime gives an **incomplete** row. For an adverse-score lower bound, omitted D0 is unsafe: it can turn a false positive into a large positive score. Partial factorization also requires rigorous bounds in the appropriate direction; an unresolved composite cofactor is not a single prime in a radical calculation.

If T1 certifies the proposed field-free failure, T3's purpose becomes testing corrected targets and measuring arithmetic compensation under perturbation. Repeatedly rediscovering the same known positive slope is not new evidence.

## Field extensions and fibers with several nodes

The coefficient \(c_2=3/4\) balances the different at a one-node place. It is not a general several-node cancellation. If a place over a rational prime has m rational geometric stable nodes and is tame, the complement reads
\(R_p+m d_p=m\log p\). For the cost \(c_1R_p+4c_2d_p\), extra ramification can lower the cost when \(c_1m>4c_2\). This adversary belongs in the full reduced-node campaign even if the corresponding family is harmless for thickness (T).

There is an explicit bounded-degree proposal. Start with a certified semistable \(C/\mathbb Q\) whose stable nodes are rational at every bad prime, select a nonempty set S of odd bad primes with node counts m_p, set \(A=\prod_{p\in S}p\), and choose \(e\ge2\) with \(\gcd(e,A)=1\). The global rationality condition is needed for the no-increase assertion outside S; otherwise audit those places separately. Then

\[
L_e=\mathbb Q(A^{1/e})
\]

has degree e by Eisenstein at every p in S and is totally tamely ramified there. The polynomial discriminant of \(x^e-A\) gives the rigorous field-discriminant bound

\[
d_{L_e}\le(1-1/e)\log A+\log e,
\qquad d_{L_e}^{S}=(1-1/e)\log A,
\qquad 0\le d_{L_e}^{\rm other}\le\log e.
\]

After normalized stable base change, W, D, h and delta are unchanged, while each selected reduced-node term becomes \((m_p/e)\log p\). Other reduced-node terms cannot increase when all nodes are already rational. Therefore, for nonnegative coefficients,

\[
P_{c_1,c_2}(C,L_e)-P_{c_1,c_2}(C,\mathbb Q)
\ge (1-1/e)\sum_{p\in S}(c_1m_p-4c_2)\log p-4c_2\log e.
\]

This is a paper-level number-field construction, not a stress-test result. Use e=5 or 7 first, omitting primes dividing e from S. For a varying curve sequence also consider e growing with \(\log e=o(T)\). Over a semistabilizing base \(L_0\) use only primes unramified in \(L_0\), certify relative Eisenstein and the compositum degree, and retain \(d_{L_0}\); the rational-base formula cannot erase the initial stabilizing cost.

The admission condition is that the gain survives the **old full negative margin** and grows on the intrinsic-height scale. Merely finding m at least two, or extending one fixed curve to ever larger fields, cannot refute an unspecified additive constant. Record the normalized gain and all new different. No-loss under every further tame base change is guaranteed by \(4c_2\ge c_1m\). The genus-three bound \(m\le6\) gives the sufficient monotonicity condition \(c_2\ge(3/2)c_1\). This is not a necessary coefficient region for global BMY without an adverse curve sequence.

A concrete maximum-node producer for this campaign is

\[
XYZ(X+Y+Z)+t(X^4+Y^4+Z^4)=0.
\]

At an odd prime with \(v_p(t)=n>0\), the four general-position rational lines have six rational transverse intersections. The smoothing quartic has values 1 or 2 there, so the ordinary-node chart should give six thickness-n nodes and the stable K4 graph. This local certificate, the full residual discriminant, and the complex Fermat limit at \(t\to\infty\) must all be supplied. Locally H is zero; it is a test of reduced-node and field compensation, not of independent H-depth.

If the actual pencil has the generic quartic degree table \((\lambda,D_0,H,\kappa)=(3,27,0,9)\), its finite discriminant has form \(t^6Q(t)\) with residual degree 21. Predicting \(W=9\log t+O(1)\) additionally requires uniform exceptional-prime and model errors and the bounded archimedean allowance at the smooth Fermat limit. This degree table is a proposed gate: classify every singular fiber before using it. An economical field that asymptotically suppresses all reduced nodes would then require \(\log\operatorname{rad}|tQ(t)|<(3-\epsilon)\log t\) for positive balanced stress. For \(t=p^N\), the residual radical must therefore be below that scale despite degree 21. Unknown-coefficient stress requires sublinear total radical and other corrected complexity relative to W. Ordinary values of Q are not admitted as strong stress.

Each admitted asymptotic stream produces a coefficient constraint
\(w\le c_1r+4c_2d\), where \(w=W/T\), \(r=(R_{\rm red}+\delta)/T\), and \(d=d_L/T\) are its certified leading rates. Preserve the signed delta. Report these constraints together as a region of coefficients, rather than calling a single fixed-pair failure a failure of every genus-three BMY formulation.

## Coverage of stable graphs and exceptional residue characteristics

The three H-witness strata are necessary local controls but do not cover all genus-three stable reduction. The certification atlas must include connected stable dual graphs with total genus three and up to six edges, recording vertex genera, loops, bridges, split or nonsplit nodes, and primitive H-contact where its closure meets the stratum. Prioritize trees with one or two elliptic tails; a one-loop graph; two components joined by two edges; mixed bridge-and-cycle graphs; and the rational K4 graph. Enumerating graph types is only the index of needed producers, not a certificate that arithmetic curves realize them.

Use edge-length ratios 1:1, 1:8, and 1:64 as initial future multiscale profiles. Degenerating complex examples use graph-specific delta and section-norm asymptotics; do not add the one-node allowance coefficients at higher-codimension strata. At singular intersections of the hyperelliptic closure, compute the actual primitive ideal and its valuation instead of assuming a smooth one-coordinate normal form.

Reserve a dedicated local producer audit at residue characteristics 2 and 3 for every admitted global family. It must either construct the stable charts and lattices, or supply uniform model-metric bounds with their identification to the actual stable invariants. Fixed exceptional sets or p-adic compactness without that identification do not suffice. Include splitting degrees, wild excess, and every denominator prime in the global score. The local atlas also includes generically hyperelliptic curves using the hyperelliptic discriminant/Kausz ledger; the identically zero Petri determinant cannot be assigned a finite contact H. This is a normalization and coverage control, not a contact-depth adversary.

## T2 Complete the separating witness ledger

Use the full curve, rather than the quartic factor alone:

\[
(XZ-Y^2)^2=p^{2N}(YZ-p^{6j}X^2)(X^2+Z^2),
\qquad p\ge5,\quad N>3j.
\]

The proposed local values are \(H_p=N\log p\), \(D_{1,p}=j\log p\), and \(D_{0,p}=0\). The repository explicitly labels the geometric stable-model and lattice identifications as pending. Use [the support audit, section 2.3](PETRI_SUPPORT_CERTIFICATE_2026-10-10.md) and its archived source, without treating previous script agreement as a stable-model proof.

The initial future grid uses \(p\in\{5,7\}\). First fix \(j=1\) and let \(4\le N\le40\). Then take \(N\in\{12,24,36,48,60\}\) and \(j\in\{N/6,N/4\}\), deleting duplicate triples. These finite grids sample the two regimes of fixed tail thickness and tail thickness proportional to N, always with \(N>3j\). The asymptotic design also requires arguments for unbounded N in each regime. For each, determine other-prime stable nodes, all exceptional terms, an economical stabilizing field if reduced-node scores are used, and a rescaled complex stable limit. No bounded archimedean term is assumed. Report the full F_T or P-score only after these producers are certified; otherwise report which missing contribution could pay the local contact. A local N-growing witness alone is not a global counterexample.

## T4 Design the archimedean calculation and its controls

A period tool is not required to prove boundedness along a certified compact family or a smooth nonhyperelliptic limit. Numerical periods are useful for actual margins and for degenerating families such as T2. Sage or Magma is an implementation option, not a mathematical prerequisite for this design.

The numerical module should take a smooth quartic, construct a symplectic homology basis, compute both period blocks, form the normalized genus-three period matrix, and evaluate the actual \(\delta_F\) and the actual Petri or Deligne norm in the ledger's convention. A theta or modular form can substitute only after its metric comparison with \(j_\nu\) is supplied.

Require symmetry of the period matrix, positive definiteness of its imaginary part, Riemann bilinear consistency, increasing-precision agreement, and an independent algebraic or analytic calibration. Use 64, 128, and 256 decimal digits for the first precision ladder, and an initial score-interval width goal of \(10^{-8}\); refine whenever a decision threshold lies inside the interval. Agreement of floating-point outputs is a diagnostic, not a rigorous error bound. Retain logarithms of norms to prevent underflow. Changing the symplectic basis and projective frame must preserve the final arithmetic score after all frame factors are included.

For the repository's conditional identity \(\log\|\Xi\|=\mathcal L-\delta+c\), the allowance is

\[
A_T=2\delta+\mathcal L=3\delta+\log\|\Xi\|+c,
\qquad
A_B=\mathcal L-\delta/4=\tfrac34\delta+\log\|\Xi\|+c.
\]

The single-node leading predictions, conditional on the metric comparison and edge-length normalization, are:

| Complex regime, \(\ell=-\log|t|\) | \(\delta_F\) | \(\mathcal L\) | \(A_T\) | \(A_B\) |
| --- | --- | --- | --- | --- |
| generic nonseparating node | \(11\ell/9\) | \(2\ell/9\) | \(8\ell/3\) | \(-\ell/12\) |
| generic separating node, genera 1 and 2 | \(8\ell/3\) | \(-\ell/3\) | \(5\ell\) | \(-\ell\) |
| compact smooth region avoiding H | \(O(1)\) | \(O(1)\) | \(O(1)\) | \(O(1)\) |

The nonseparating row has \(O(\log\ell)\) remainders and the generic separating row has bounded remainders. Intersections with H have an additional section-zero term; multiple nodes require their actual polarized graph and relative degeneration rates. Do not extrapolate the one-node rows by adding arbitrary edge coefficients. The sign of the log-determinant remainder is a separate convention check, already flagged in the fourth scan.

Use the double-conic integer sequence and its Pell points as different controls. The integers have a smooth limit at infinity; Pell points approach a finite discriminant root and test the growing archimedean allowance. The handoff's Pell numbers are not new receipts. Add a separating degeneration and a smooth H-approach control to test the sign of the Petri-norm term.

## Records and criteria for accepting future results

Every sample record must identify its target, primitive equation, exact parameters, parameter height, geometric equivalence identifier, chosen field, and normalization. Its per-prime records should contain:

```text
prime and residue degrees
stable chart or certificate identifier
component genera and stable edges
node types and thicknesses
Hodge and bicanonical lattice transitions
Petri Smith lengths and primitive H-contact
ramification indices and different exponents
status: certified, conditional, or unresolved
```

The global record retains H, D0, D1, reduced count, full normalized field discriminant, archimedean bounds or intervals, score intervals, and all unresolved contributions. Separate exact quantities from floating-point estimates. A sample can be classified as complete only if its prime support is complete and all local and archimedean inputs have compatible certificates.

Also retain the target's field quantifiers; intrinsic and coefficient heights; normal-contact depths and tangential parameters; forced-power mass and remaining cofactor; moduli repetitions and quotient decompositions; generation time and attempt count; the admission threshold; and the compensation responsible for rejection. Attribute each invariant to an actual producer. A certificate that assumes the target H-bound or a numeric height asymptotic as an input cannot certify an adversarial result against that bound.

The future execution report must use these interpretations:

| Outcome | Permitted conclusion |
| --- | --- |
| positive unbounded sequence with uniform error control | failure of the explicitly specified uniform target |
| positive score at finitely many complete points | lower requirement on the additive constant; no refutation when C is unspecified |
| certified score beyond a previously specified C | a counterexample to that specified numerical bound |
| negative scores over a finite declared search range | no adverse point in that range; no proof of the target |
| positive geometric deficit with missing arithmetic gates | conditional family obstruction |
| unresolved stable reduction, field, or metric | incomplete ledger; no global score claim |
| no candidate meeting the strong admission gate in a constrained cohort | inadequate stress generation by that construction; no favorable BMY verdict |
| a proved rigidity or finiteness obstruction for a whole ansatz | retire that ansatz; it does not establish BMY on other families |

Keep failure to verify a candidate distinct from verification that it compensates. Compare growth against intrinsic height, recording parameter height as construction cost, rather than declaring a numerical margin to be a theorem. For fields, state whether the claim concerns one chosen economical field, every semistabilizing field, or a field of definition; changing the field changes the reduced ledger.

The initial execution priorities are **T1 structural certification and the six-dimensional contact atlas**, followed by **whole-value powers and the several-node field adversary**. T2 supplies separating-stratum producers for the contact campaign; T4 and the wild/graph atlas certify the scores. These are target-specific dependencies, not a requirement to finish an easy numerical census before attacking the hard target. If T1 certifies a positive asymptotic thickness defect, stop only that pencil's thickness census and continue the reduced-node, field, and coefficient-region attacks. If a generator produces no serious stress, change its constraints or retire it; an ever larger generic scan is not an acceptance criterion.

The reviewable deliverables of a future execution are: an actual stable and metrized certificate for the cusp family; at least one explicitly admitted contact or radical construction, or a documented failure to generate one; complete finalist ledgers with all compensation; and the resulting asymptotic coefficient constraints or proved obstruction to an entire ansatz. No number of Lean identities, period evaluations, or locally deep arcs substitutes for these deliverables.
