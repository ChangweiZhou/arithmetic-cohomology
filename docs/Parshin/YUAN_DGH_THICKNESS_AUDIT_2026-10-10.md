# Yuan–DGH and the full-thickness target: a geometric and arithmetic audit

Project date: 10 October 2026. Status: research note and paper-level deductions;
not a Lean build, not a repository modification, and not an independent
verification of all geometric inputs in the preceding Ciani manuscript.

## Executive conclusion

The proposed universal adelic-positivity shortcut does not pass its first tests.
There are two distinct issues: the uncorrected Arakelov/delta expression is not
the object globalized by Yuan, and the target-sign class has negative degree on
complete smooth genus-three families. These tests do not refute the prescribed
fixed-field full-thickness target. They rule out replacing its missing
arithmetic estimate by an unrestricted geometric nefness or bigness assertion.

The computations below provide (i) the corrected exact residual, (ii) a
complete-family obstruction and a boundary-rich comparison family, (iii) an
identification of the algebraic residual with the old hyperelliptic/Petri class,
(iv) the precise extra input a DGH height inequality would require, and (v) an
explicit cubic-unit test showing why rational-parameter denominator absorption
is not automatically a field-independent adelic principle.

## 1. Frozen scope and conventions

For a genus-three curve C over the prescribed number field, let D_0 and D_1 be
normalized **full** stable node thicknesses, including multiplicities at every
finite place. After stable reduction, all finite sums are divided by the degree
of the field of definition; this normalization is unchanged by further finite
base change. Write

\[
 D=D_0+D_1,\qquad h=h_F(C),\qquad W=W_{\mathrm{Ar}}(C),\qquad
 \delta=\frac1{[K:\mathbb Q]}\sum_{\sigma:K\hookrightarrow\mathbb C}
       \delta_{\mathrm{Fal}}(C_\sigma).
\]

Use the project convention

\[
 12h=W+D+\delta-c_3,\qquad c_3=12\log(2\pi). \tag{1.1}
\]

The height-form residual is

\[
 R(C)=3h-D-\delta. \tag{1.2}
\]

An upper bound for R is equivalent to the corresponding coefficient-three
self-intersection inequality, since

\[
 W-3(D+\delta)=4R+c_3. \tag{1.3}
\]

The supplied Ciani note concerns smooth pairs s,a in Q in the specified family

\[
 (XZ-Y^2)^2=s^2(X^4+aX^2Z^2+Z^4).
\]

It states, from its retained geometric inputs,

\[
 12h\le3D_0+C_H,\qquad W+D_1\le2D_0+192.
\]

It does not assert these inequalities for arbitrary algebraic parameters or all
genus-three curves. Its actual-geometry and Lean boundaries remain unchanged.
The supplied scalar analytic input is already

\[
 \delta\ge L_3=\frac{13}{8}-82\log2-18\log\pi.
\]

No stronger analytic estimate is sought here.

## 2. Source findings, kept separate from new deductions

[S1, §4.5.2 and Remark 4.13] uses the admissible canonical bundle rather than the
ordinary Arakelov model bundle. The correction is W_Ar = W_a + E, where E is the
normalized sum of finite graph epsilon invariants. The globalized Noether
divisor combines finite delta+epsilon with archimedean delta. The separate
delta object is not globalized in that adelic category. The same source proves
nefness/bigness for the admissible pairing (Theorem 3.2), and Theorem 4.14
compares its fiber self-intersections with Faltings height.

[S2, v9, Theorem 5.3.7] gives lower height comparisons from bigness, on a nonempty
open subset. This is the version-number successor of the theorem cited as
5.3.5 in [S1]. [S3, Theorem 1.6] gives a relative Neron–Tate height lower bound
on a dense open subset of a nondegenerate subvariety of an abelian scheme.

[S4, Proposition 2.1 and Remark 2.3] supplies complete nonisotrivial smooth
families of genus-three curves through the complete-intersection construction.
[S5, §2.5, equation (1)] records the rational Picard identity for the
hyperelliptic divisor. [S6, §6] fixes the graph Green-function and epsilon
normalizations used below.

These are literature inputs, not newly reconstructed moduli/Neron theorems or
new Lean instances. The derivations that follow expose exactly what is used.

## 3. Corrected adelic residual

Let

\[
 E(C)=\frac1{[K:\mathbb Q]}\sum_{v\nmid\infty}
       \epsilon(\Gamma_v)\log Nv,\qquad W=W_a+E.
\]

Thus (1.1) becomes

\[
 12h=W_a+D+\delta+E-c_3. \tag{3.1}
\]

For the smooth universal family after a suitable level cover, put

\[
 \bar N=\langle\bar\omega_a,\bar\omega_a\rangle,\qquad
 \bar\Xi=12\bar\lambda-\bar N.
\]

Normalize the fixed constant line so that the project convention is respected.
Evaluation then gives

\[
 h_{\bar N}(C)=W_a(C),\qquad
 h_{\bar\Xi}(C)=D(C)+\delta(C)+E(C)-c_3. \tag{3.2}
\]

Consequently, for

\[
 \bar L_a=3\bar\lambda-\bar\Xi=\bar N-9\bar\lambda,
\]

one has the exact equality

\[
 \boxed{R(C)=h_{\bar L_a}(C)+E(C)-c_3.} \tag{3.3}
\]

Equivalently, for the lower-bound sign A = Xi - 3 lambda,

\[
 R(C)\le C_*\quad\Longleftrightarrow\quad
 h_{\bar A}(C)\ge E(C)-c_3-C_*. \tag{3.4}
\]

This is not the assertion h_A >= -O(1). Nor may E be discarded because E >= 0:
it occurs with the unfavorable sign in (3.3). Adding E to the permitted
thickness budget would change the target. E is recorded here only to maintain
exact equality with the existing target.

The underlying line of Xi is trivial on smooth moduli, through the Noether
isomorphism. On a compactification its geometric adelic divisor records
Delta+epsilon, not just the Cartier divisor Delta. In multiparameter
situations this must not be collapsed to its codimension-one trace without
checking the higher-stratum graph corrections.

### 3.1 Two explicit epsilon checks

Let r(x,y) be effective resistance, mu the admissible probability measure, and

\[
 r_\mu(x)=\int r(x,y)d\mu(y),\qquad
 R_\mu=\iint r(x,y)d\mu(x)d\mu(y).
\]

The resistance identity and Green-function normalization imply

\[
 g_\mu(x,x)=r_\mu(x)-\tfrac12R_\mu,
\qquad
 \epsilon=\int g_\mu(x,x)((2g-2)\mu+\delta_K). \tag{3.5}
\]

For a loop of length l with one vertex of weight g-1,
mu = ((g-1)/g) delta_v + (1/g)u, where u is uniform measure on the circle.
The mean resistance to a fixed point is l/6, since r(s)=s(l-s)/l. Hence

\[
 R_\mu=\frac{2g-1}{6g^2}l,\qquad
 g_\mu(v,v)=\frac{l}{12g^2},\qquad
 \int g_\mu(x,x)d\mu(x)=\frac{2g-1}{12g^2}l.
\]

As K=(2g-2)v, substitution gives

\[
 \epsilon_{\mathrm{loop}}=\frac{g-1}{3g}l.
\]

For a bridge of length l with endpoint genera i and j, i+j=g,
mu=(i/g)delta_A+(j/g)delta_B and K=(2i-1)A+(2j-1)B.
Resistance between endpoints is l. Thus

\[
 R_\mu=\frac{2ij}{g^2}l,\qquad
 g_\mu(A,A)=\frac{j^2}{g^2}l,\qquad
 g_\mu(B,B)=\frac{i^2}{g^2}l.
\]

Substitution in (3.5) gives

\[
 \epsilon_{\mathrm{bridge}}=\left(\frac{4ij}{g}-1\right)l.
\]

At genus three these become

| Graph | ordinary thickness | epsilon | delta + epsilon |
|---|---:|---:|---:|
| One nonseparating loop; vertex genus 2 | l | 2l/9 | 11l/9 |
| One separating bridge; genera 1 and 2 | l | 5l/3 | 8l/3 |

Thus E is a genuine linear thickness cost, not a normalization constant. These
calculations check the admissible correction; they do not replace or improve
the supplied scalar analytic theorem.

## 4. A complete smooth-family test

### Proposition 4.1 (obstruction to universal boundary positivity)

There is a nonconstant complete curve B in a suitable finite-level cover of
smooth genus-three moduli, carrying a smooth nonisotrivial family f:X->B, with

\[
 \ell=\deg_B\lambda>0,\qquad
 \deg_B\Delta_0=\deg_B\Delta_1=0.
\]

Consequently

\[
 \deg_B(3\lambda-\Delta_0-\Delta_1)=3\ell>0,
\]

and

\[
 \deg_B(\Delta_0+\Delta_1-3\lambda)=-3\ell<0. \tag{4.1}
\]

The genuine admissible class has the same obstruction:

\[
 \deg_B(\Xi-3\lambda)=-3\ell,
\qquad \deg_B(N-9\lambda)=3\ell. \tag{4.2}
\]

**Construction and computation.** In dimension three the indecomposable
principally polarized abelian varieties are Jacobians. In the six-dimensional
Satake compactification the closure of the decomposable locus has dimension
four and the boundary has dimension three. A general intersection of five
sufficiently ample hypersurfaces is a complete curve avoiding both. The lifting
step in [S4] passes to a finite cover, allowing ramification at its
hyperelliptic intersections, to obtain an actual smooth family of curves.
The Hodge line is pulled back from an ample rational line on the Satake
compactification. Its degree on this nonconstant curve is therefore positive.
There is no stable nodal boundary along B. The usual smooth-family Noether
isomorphism gives N=12 lambda at the level of algebraic classes. This proves
(4.1) and (4.2).

The moduli, Torelli and lifting facts in this construction are the stated
geometric input [S4]; the degree calculation is elementary once that input is
provided. It is not a construction already checked by the accompanying script.

### 4.2 Consequences with the correct quantifiers

The lower-bound target class cannot be geometrically nef. Any divisor or
birational correction supported only over the stable nodal boundary restricts
to zero on B, so it does not repair (4.1). Finite covers multiply these degrees
and do not change their signs.

In particular, a small Hodge perturbation also fails: if
Delta_0+Delta_1-3 lambda + t lambda is nef, restriction to B forces t>=3.
Adding that entire Hodge term would no longer be the desired estimate.

On a projective curve over a number field, an adelic line bundle of positive
algebraic degree has unbounded height on algebraic points. One way to see the
relevant case is to note that (N-9 lambda)|B and 3 lambda|B have the same
algebraic class. Their difference is the pullback of Xi, with its specified algebraic
trivialization; on projective B its continuous adelic metrics contribute O(1).
No assertion that an arbitrary degree-zero line has bounded height is used.
The ample height of lambda is unbounded. Thus no all-algebraic-points uniform
upper bound for h_(N-9 lambda) can hold on B. Since E>=0, equation (3.3) also
precludes a field-independent upper bound for R on all these algebraic points.

This is not a sequence over one prescribed number field. It does not refute
a fixed-field thickness conjecture or the rational Ciani-family statement.
Its implication for this project is that a field-independent geometric
positivity theorem cannot be substituted for the missing restricted arithmetic
estimate. No new field term is added to the target in this note.

These complete-intersection curves can be chosen not to lie in a preassigned
proper closed subset of moduli. Hence merely deleting one fixed exceptional
locus does not repair a proposed universal height upper bound of this form.
A negative degree on a single exceptional curve would not by itself disprove
bigness; the moving complete-family construction is important for that stronger
observation.

### 4.3 A boundary-rich family that passes

For comparison, take a general Lefschetz pencil of plane quartics. Blow up its
16 distinct base points to obtain X->P^1. If F is a fiber, then

\[
 K_X^2=9-16=-7,\quad K_X\cdot F=4,\quad F^2=0,
\quad \kappa=(K_X+2F)^2=9.
\]

The Euler characteristic of X is 3+16=19. A smooth genus-three fiber has Euler
characteristic -4, so the number of ordinary nodes is

\[
 D_0^{\mathrm{geom}}=19-2(-4)=27,\qquad D_1^{\mathrm{geom}}=0.
\]

The generic pencil has only irreducible one-node singular fibers. Relative
Noether yields deg lambda=(9+27)/12=3. Consequently

\[
 \deg(3\lambda-\Delta_0-\Delta_1)=-18.
\]

This contrasts with (4.1): the relevant distinction is whether finite boundary
can pay for variation, not whether the bookkeeping formalism is sufficiently
general.

## 5. The algebraic shadow is the existing Petri/hyperelliptic residual

On the stable genus-three stack, or after a fine-level pullback, [S5] gives

\[
 H=9\lambda-\Delta_0-3\Delta_1,
\]

where H is the closure of the smooth hyperelliptic divisor. Therefore

\[
 \boxed{3\lambda-\Delta_0-\Delta_1=\frac13(H-2\Delta_0).} \tag{5.1}
\]

This is a Picard-class identity, not an already proved metrized identity for
R. The exact metric correction is still (3.3).

On B in Proposition 4.1, H has degree 9 ell>0. These are smooth hyperelliptic
fibers, not nodal fibers. Thus interior hyperelliptic contact records variation
which the stable nodal boundary does not see.

The same interior fact is visible in the determinant infrastructure: on a
smooth genus-three family, let F=f_*omega (rank 3) and G=f_*omega^2 (rank 6).
The multiplication map Sym^2 F -> G has determinant line

\[
 \det G\otimes(\det\operatorname{Sym}^2F)^{-1}
 =\lambda^{13}\otimes\lambda^{-4}=\lambda^9.
\]

Here the exponent 4 follows by diagonalizing a rank-three transition matrix
and multiplying its six quadratic eigenvalues. The exponent 13 is the
smooth-family Mumford relation. Thus the positive horizontal determinant
cost is already visible without introducing a new universal positivity claim.

Removing H from a coordinate chart does not authorize counting its contact as
nodal thickness. The natural Hodge and delta objects extend across a smooth
hyperelliptic fiber. Introducing a pole along H would add a new cost, not solve
the original estimate.

## 6. What the Yuan–DGH inequalities can and cannot supply

Theorem 4.14 of [S1], after fixed normalization constants are absorbed, gives

\[
 \frac1{12}h_F+c_g\le W_a\le W_{\mathrm{Ar}}\le12h_F+C_g.
\]

This is a substantial comparison of curve invariants, not only a result about
counting points. But the desired residual would require, by (3.3),

\[
 W_a+E\le9h_F+O(1).
\]

The comparison above does not produce this coefficient or its boundary
budget. In a smooth complete geometric family the equality of underlying
classes is N=12 lambda, so a universal N<=9 lambda comparison would have
exactly the positive-degree obstruction already calculated.

In [S3] the base height is a fixed ample Weil height, not automatically the
project Faltings height. To isolate the missing step, grant the convenient
Hodge-height form below. It requires either a separately justified base-height
comparison for [S3], or the choice M=the Hodge adelic line in [S2] after the
required bigness of the source line has been established:

\[
 H(P_\bullet)\ge c_1 h_F(C)-c_2
\]

on a specified dense open of a nondegenerate fiber-power/difference-map
construction. Here H is a sum of relative Neron–Tate heights. To obtain
3h_F <= T + O(1), T=D+delta, this route needs a genuinely additional theorem:
for every allowed C, produce a tuple in that open such that

\[
 H(P_\bullet)\le aT+b,\qquad a/c_1\le1/3. \tag{6.1}
\]

Indeed, combination gives h_F <= (a/c_1)T+(b+c_2)/c_1. If a/c_1<1/3,
use the existing lower bound T>=L_3 to absorb the negative slack into a
constant. This also shows why qualitative positivity alone is insufficient:
the ratio a/c_1 matters.

Neither the quoted bigness theorem nor the DGH lower height inequality produces
(6.1). Taking all points equal gives H=0 but puts the tuple on a degenerate
locus; it is not a valid producer for the dense-open lower bound. Producing
points with height controlled by W_a merely feeds the existing self-intersection
comparison back into itself unless a new thickness estimate is proved.

## 7. Correcting the interpretation of quotient switching

For an actual quotient diagram Q with product E_Q and a degree-eight polarized
isogeny, the retained isogeny-height comparison in both directions gives

\[
 \left|\sum_{E\in Q}h_F(E)-h_F(C)\right|\le\tfrac12\log8.
\]

Thus its total cost

\[
 \mathcal C(Q)=\sum_{E\in Q}(\Delta_E^{st}+A_\infty(E))
              =12\sum_{E\in Q}h_F(E)
\]

satisfies

\[
 |\mathcal C(Q)-12h_F(C)|\le6\log8.
\]

Any two allowed diagrams have total costs differing by at most 12 log 8.
The switching operation is therefore not an arbitrarily powerful minimization
of intrinsic height. Its value is to redistribute finite and archimedean
terms into a presentation for which the rational denominator estimate and the
simultaneous skeletal budget apply together.

This conclusion uses the same isogeny geometry as the existing argument; no
new isogeny theorem is claimed. It corrects the previous interpretation of
inf_Q C(Q) as a fundamentally freer invariant.

## 8. An explicit arithmetic-domain stress test

The rational domain in the denominator estimates cannot silently be changed
to all algebraic parameters. Here is a direct counterexample to that stronger
absorption principle, without invoking any Diophantine conjecture.

For n>=4 let

\[
 f_n(t)=t^3-nt^2+(n-1)t+1,
\]

and let alpha be any root. The polynomial is irreducible over Q: a rational
root of this monic cubic would be 1 or -1, whereas f_n(1)=1 and
f_n(-1)=1-2n. Its root alpha and 1-alpha are algebraic-integer units, since

\[
 N(\alpha)=-1,\qquad N(1-\alpha)=f_n(1)=1.
\]

Therefore both

\[
 J(\alpha)=\frac{64(1+3\alpha)^3}{\alpha(1-\alpha)^2},\qquad
 J_*(\alpha)=\frac{64(4-3\alpha)^3}{(1-\alpha)\alpha^2}
\]

are algebraic integers. Their finite denominator contributions vanish.

Nevertheless, f_n has a real root r_n in

\[
 1<r_n<1+\frac2{n-2}.
\]

Indeed, f_n(1)=1 and

\[
 f_n\left(1+\frac2{n-2}\right)
 =-\frac{n^3-2n^2-8n+8}{(n-2)^3}<0;
\]

the numerator at n=m+4 is m^3+10m^2+24m+8>0.
Since r_n<2,

\[
 |J(r_n)|\ge512(n-2)^2.
\]

For n>=14, one also has 4-3r_n>1/2 and

\[
 |J_*(r_n)|\ge n-2.
\]

It follows, using one of the three embeddings of Q(alpha), that

\[
 h(J(\alpha))\ge\frac13\log(512(n-2)^2),\qquad
 h(J_*(\alpha))\ge\frac13\log(n-2).
\]

Both heights tend to infinity while both finite denominator budgets are zero.
Thus neither fixed choice nor the two-diagram switch supplies the rational
absorption estimate uniformly over these varying cubic fields. This is not a
counterexample to the rational-parameter Ciani theorem, and no fixed-field
counterexample is asserted.

## 9. Research and formalization consequences

The correct next consumer is the exact identity (3.3), with the graph correction
retained, rather than a hypothetical standalone delta adelic line. Any new
positive-comparison proposal should first pass Proposition 4.1 and the
arithmetic-domain test in Section 8. The pure algebra and two graph calculations
are small formalization tasks, not a reason to build a new positivity framework.

The Ciani proof's reusable mathematical content is the combination of actual
geometric comparison with a proved arithmetic absorption bound on a specified
rational locus. Yuan's theory supplies canonical admissible bookkeeping and
powerful lower comparisons; it does not supply the missing upper comparison
with nodal thickness. Formula (5.1) identifies the remaining interior issue
with the already studied hyperelliptic/Petri direction instead of inventing a
new unnamed positivity gap.

No general genus-three full-thickness inequality is proved in this note.
No supplied analytic bound is withdrawn or replaced. No new term is added to
the permitted thickness budget.

## Sources and exact locations

[P1] Project, CIANI_FULL_PARAMETER_THICKNESS.md, 10 October 2026, sections 0–1,
3–6; retained source commits 1e8b773 and PR #57 head 26af41d.

[P2] Changwei Zhou, analytic_torsion_arakelov_twisted_2026_polished(1).tex,
Theorem thm:Lg, source lines 360–378 approximately (the theorem label controls).

[S1] Xinyi Yuan, Arithmetic bigness and a uniform Bogomolov-type result,
arXiv:2108.05625v4; Annals of Mathematics 203 (2026), 15–119.
Use Theorem 3.2, §4.5.2, Remark 4.13, Theorem 4.14. Fixed normalization
translations are made in Section 3 above.

[S2] Xinyi Yuan and Shou-Wu Zhang, Adelic line bundles on quasi-projective
varieties, arXiv:2105.13587v9, Theorem 5.3.7 (height inequality).
The earlier number 5.3.5 cited by [S1] does not identify the same theorem in v9.

[S3] Vesselin Dimitrov, Ziyang Gao and Philipp Habegger, Uniformity in
Mordell–Lang for curves, arXiv:2001.10276v3; Annals of Mathematics 194 (2021),
Theorem 1.6 and equation (1.3).

[S4] Laure Flapan, Monodromy of Kodaira fibrations of genus 3,
arXiv:1709.03164v2, Proposition 2.1 and Remark 2.3.

[S5] Dawei Chen and Martin Moeller, Non-varying sums of Lyapunov exponents of
Abelian differentials in low genus, arXiv:1104.3932, §2.5, equation (1).
This source records the standard hyperelliptic-divisor class; no new
calculation of that class is claimed here.

[S6] Robin de Jong, Faltings delta-invariant and semistable degeneration,
arXiv:1511.06567; Journal of Differential Geometry 111 (2019), 241–301,
§6, equations (6.1), (6.3), (6.4). Section 3.1 independently computes the two
one-edge epsilon values from those definitions.

## Verification boundary

The companion script checks the displayed algebraic identities, graph
coefficients, pencil arithmetic and cubic-unit endpoint formulas exactly.
It does not verify existence of Kodaira fibrations, the moduli-stack/Picard
input, global adelic constructions, the original skeletal theorem, or Lean.


## Repository formalization appendix

The original audit above is retained as source material. Its literature statements
are not axioms or instructions to the Lean implementation. The package is
`RequestProject.Parshin.YuanDGHThickness`, with an exhaustive declaration and
recursive axiom audit in `YuanDGHThickness/Audit.lean`.

- `Residual.lean` proves the exact Noether residual identities, the epsilon sign,
  the equivalent lower-sign target, the rational Picard-module reduction from
  the supplied hyperelliptic relation, and the six quadratic diagonal factors.
- `GraphCorrection.lean` proves the point/uniform and two-point resistance
  substitutions, both epsilon formulas, and all genus-three coefficients.
  It does not construct a metrized graph, a Green function or its measure;
  the circle mean-resistance integral and geometric normalization remain inputs.
- `DegreeObstruction.lean` proves the smooth-family degree obstruction,
  preservation under positive finite-cover degree, failure of boundary-only
  corrections, the Hodge perturbation threshold, hyperelliptic-contact degree,
  pencil arithmetic and transfer of unbounded height through a bounded metric
  difference. It does not construct the complete family or prove its existence.
- `HeightConsumer.lean` proves the quantitative DGH consumer, including the lower
  wall for strict coefficient slack, and requires an actual tuple producer in
  the lower-bound locus for each allowed curve. It also proves the insufficiency
  of the stated scalar comparison and the two quotient-switch cost bounds.
- `CubicUnits.lean` constructs explicit inverses for the root and its complement
  in any commutative root algebra. It proves the endpoint identity, actual real
  root existence by the intermediate value theorem and both quotient bounds.
- `ArithmeticStress.lean` constructs the monic integer polynomial, proves
  algebraic integrality of both quotient values, absence of integer/rational
  roots and irreducibility over Q. It proves simultaneous unbounded quotient
  sizes and log contributions with natural-number parameters. The conversion
  to normalized number-field Weil heights is an explicit embedding-height
  hypothesis in `cubic_embedding_height_bounds`, not a new height construction.
- `CianiBridge.lean` consumes the existing Ciani scalar height budget and analytic
  lower wall to bound the corrected residual. It retains E exactly and does not
  extend the rational family to arbitrary algebraic parameters.

No global adelic line, moduli-stack construction, DGH theorem, nefness predicate,
Noether isomorphism or universal genus-three inequality is constructed here.
The degree conclusions are conditional on their stated geometric inputs. The
integral cubic counterexample has no newly defined finite-place denominator sum;
its integral values are proved using Mathlib's actual `IsIntegral` predicate.
No arbitrary degree-zero height is asserted to be bounded.

Focused validation command:

```text
lake build RequestProject.Parshin.YuanDGHThickness.Audit
```

The audit checks every declaration from the seven new proof modules and rejects
any recursive axiom outside `propext`, `Classical.choice` and `Quot.sound`.

Validation completed: **3,124 Lake jobs succeeded**. The exhaustive audit visited
**109 declarations, including generated declarations, in seven proof modules**,
and found only `propext`, `Quot.sound` and `Classical.choice`. The focused build
log is retained at `docs/Integration/YUAN_DGH_THICKNESS_2026-10-10.focused-check.txt`.
This is a focused package build, not a full-repository build.
