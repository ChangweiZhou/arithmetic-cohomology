# Double-conic rational compensation and a Hodge-height bound

Date: 10 October 2026.

## Status, source boundary, and novelty

This is a paper-level continuation, not a Lean delivery or an independently
adversarially checked proof. The user reports that the preceding binary-quartic
geometric results have been formalized. The live Parshin fetch in this turn still
resolved to `c557f3c3607671341fc19ed2ed6c173e4d203b7a`; I did not independently
locate the newer formalization receipt. The main-branch snapshot inspected was
`462f75111ba792d675251a6812550bbc8fd739a6`.

Inputs are the previous `BINARY_QUARTIC_PETRI_GEOMETRY.md`, and the repository
records `docs/Parshin/PETRI_SUPPORT_CERTIFICATE_2026-10-10.md`,
`PETRI_SUPPORT_CERTIFICATE_FORMALIZATION_2026-10-10.txt`, and
`DISCUSSION_RECORD_2026-10-10_FIFTH_SCAN.md` at the Parshin snapshot.

The monic tower, its global-section comparison, its dualizing identification,
and the two previously constructed local witnesses are reused, not counted as
new results. Their relevant mathematical content is recalled below.

New work in this note:

1. An exact inequality, with optimal asymptotic coefficient, for every primitive
   rational parameter: H_num + J <= D_odd/4. It includes the power of 2 in the
   numerator; it does not identify the actual dyadic stable Petri lattice.
2. A complete odd-place interpretation, including denominators and binodal fibres.
3. A lower bound on the actual Hodge determinant norm throughout this fixed complex
   parameter family, proved by integration on nondegenerating discs. This yields
   h_F <= D_odd/4 + kappa_2 + C, with an explicitly defined dyadic Hodge defect.
4. The precise retained signed residual and, separately, a two-node Hodge collar
   estimate. Neither uses an unproved delta asymptotic as an input.

Not proved: the actual dyadic stable model and a uniform bound for its Hodge
defect; a lower bound for the actual Faltings delta function; a metrized Mumford
isometry; the full thickness inequality; or a theorem for all genus-three curves.

The accompanying script checks finite identities and 29,302 primitive integer
pairs. It does not certify the geometric or analytic arguments.

## 1. Fixed family and conventions

Consider

\[
 C_a:\quad (XZ-Y^2)^2=a^2(X^4+Z^4),\qquad a=u/v\in\mathbf Q^\times,
 \quad v>0,\quad \gcd(u,v)=1.
\]

Its weighted model is

\[
 XZ-Y^2=aU,\qquad U^2=X^4+Z^4.
\]

The known monic tower is free with basis 1,Y,U,YU over R[X,Z]. Its two charts
X != 0 and Z != 0 cover the actual Proj. Comparing their Laurent section modules
identifies H^0(O(d)) with the graded pieces. The Koszul residue transition is
eta_Z = z eta_X, identifying the actual relative dualizing sheaf with O(1).
In the resulting integral bases the actual Petri cokernel is R/(a).

Let

\[
 Q=4u^4-v^4,\qquad Q_{\rm odd}=|Q|/2^{v_2(Q)},\qquad
 B=\max(|u|,v/2),
\]

and put

\[
 H_{\rm num}=\log|u|,\quad
 J=\log\max(1,v/(2|u|)),\quad
 D_{\rm odd}=2\log Q_{\rm odd}.
\]

Thus H_num+J=log B. This is a change of notation for quantities already present
in the rational compensation identity, not an additional height allowed in the
target. All logarithms are natural.

For stable arithmetic invariants take a finite extension over which the curve
has a stable model and normalize by the field degree. At a local extension,
orders are normalized by the ramification index. Odd-place contributions below
are independent of the necessary splitting or quadratic extension. No claim
that the curve already has an everywhere-stable model over Z is made.

## 2. Exact rational arithmetic bound

### Proposition 2.1

For every u != 0, v > 0 with gcd(u,v)=1,

\[
 \boxed{Q_{\rm odd}\ge B^2},\qquad
 \boxed{H_{\rm num}+J\le \tfrac14D_{\rm odd}}.
 \tag{2.1}
\]

In particular the entire numerator, not only its odd part, is controlled.

**Proof.** Factor

\[
 Q=(2u^2-v^2)(2u^2+v^2).
\]

If v is odd, Q is odd, and the first factor is a nonzero integer. It is nonzero
already by parity if 2u^2=v^2 is supposed. Consequently

\[
 Q_{\rm odd}\ge2u^2+v^2\ge\max(u^2,v^2/4)=B^2.
\]

If v=2w is even, u is odd. Then

\[
 Q=4(u^2-2w^2)(u^2+2w^2).
\]

Both factors are odd, the first is nonzero, and v_2(Q)=2. Hence

\[
 Q_{\rm odd}=|u^2-2w^2|(u^2+2w^2)
 \ge u^2+2w^2\ge\max(u^2,w^2)=B^2.
\]

Taking logarithms proves (2.1). No approximation theorem or product-formula
estimate is being imported. In particular,

\[
 v_2(Q)=\begin{cases}0&v\text{ odd},\\2&v\text{ even}.\end{cases}
 \tag{2.2}
\]

### Why the coefficient 1/4 is optimal for this arithmetic estimate

Define integers U_n,W_n by

\[
 (U_0,W_0)=(1,0),\qquad
 U_{n+1}=3U_n+4W_n,\quad W_{n+1}=2U_n+3W_n.
\]

Expansion proves U_n^2-2W_n^2=1. For n>=1, U_n is odd,
U_n>W_n>0, gcd(U_n,2W_n)=1, and U_n>=3^n. Set u=U_n and v=2W_n.
Then J=0 and

\[
 Q_{\rm odd}=U_n^2+2W_n^2=2U_n^2-1.
\]

Thus

\[
 \frac{H_{\rm num}+J}{D_{\rm odd}}
 =\frac{\log U_n}{2\log(2U_n^2-1)}\longrightarrow\frac14.
\]

No coefficient smaller than 1/4 works uniformly even after adding a fixed
constant. This is sharpness of (2.1), not a claim about an optimal BMY coefficient
or about the dyadic Hodge defect. The parameters approach a=1/sqrt(2).

The new mechanism is global: near a root of the indefinite factor, the definite
factor is forced to be large. It does not restore a same-prime Petri bound.

## 3. Actual geometric meaning of all odd-place terms

For every odd prime p, the following are normalized stable orders:

| Condition | Primitive Petri contact | Delta0 thickness | Delta1 thickness |
|---|---:|---:|---:|
| p divides u | v_p(u) | 0 | 0 |
| p divides v | 0 | 0 | 0 |
| p divides Q | 0 | 2v_p(Q) | 0 |
| none of these | 0 | 0 | 0 |

Here the three divisibility conditions are mutually exclusive. Consequently

\[
 H_{\rm odd}=\log|u|-v_2(u)\log2,
 \qquad D_{0,\rm odd}=D_{\rm odd},\qquad D_{1,\rm odd}=0.
 \tag{3.1}
\]

These identities use thickness, not reduced support.

### Numerator places

If v_p(a)>0, the special weighted fibre is the smooth hyperelliptic curve
u^2=1+y^8 on the X-chart. Its two derivatives cannot vanish simultaneously
in odd characteristic. The Z-chart handles infinity. The integral global-section
comparison therefore gives Petri length v_p(a), with no node. The proof works
also at p=3.

### Denominator places and the infinity chart

Adjoin nu satisfying nu^2=1/a, and set Y=W/nu. The generic curve becomes

\[
 (\nu^2XZ-W^2)^2=X^4+Z^4.
 \tag{3.2}
\]

At a denominator place nu is integral with positive valuation; its special fibre
W^4=X^4+Z^4 is smooth in every odd characteristic. Thus there is potentially
good nonhyperelliptic reduction, and both stable node and Petri orders are zero.

The Hodge frame transition is also needed later. If eta is the original weighted
residue generator and eta_infty the residue generator for
q'=nu^2 z-w^2-u, g=u^2-1-z^4, then

\[
 q=\nu^{-2}q',\quad dy\wedge dz\wedge du=\nu^{-1}dw\wedge dz\wedge du,
 \quad \eta=\nu\eta_\infty.
\]

Thus the three original canonical sections become (nu X,W,nu Z), and

\[
 \boxed{e:=X\wedge Y\wedge Z=\nu^2 e_\infty}.
 \tag{3.3}
\]

This is order TWO in the quadratic-cover parameter nu, or order ONE in 1/a.
For the quadratic-differential frame the determinant transition is nu^10:
its last section is nu^2 U=nu^4 XZ-nu^2 W^2. Since det(Sym^2 E)=(det E)^4,
the Petri-line frame changes by nu^2 and j=-a becomes -1 at infinity.

### Unit places and the two nodes

On X=1 put

\[
 F=(z-y^2)^2-a^2(1+z^4).
\]

For a != 0 in odd characteristic, its singular equations force y=0 and
4a^4=1. To see this, F_y=-4y(z-y^2); the alternative z-y^2=0 is incompatible
with the other derivatives and the projective equation. The remaining
equations give z^2=2a^2 and z^4=1. There are exactly two points, z=zeta,-zeta.
The other projective charts contain no additional singular point.

At either point, in coordinates y,z-zeta, the Hessian is

\[
 \begin{pmatrix}-4\zeta&0\\0&-4\end{pmatrix}.
\]

It is nondegenerate at every odd prime. The derivative with respect to a is
-4a, also a unit there. After an unramified extension splitting the points
and the tangent directions, each completed local equation is rs=q times a
unit, with q=4a^4-1. One can construct this equation by solving for the critical
point using the invertible Hessian and removing the higher terms successively;
only units are divided by. Since q'(a)=16a^3 is a unit, the critical value is
q times a unit. Each node has thickness v_p(q)=v_p(Q).

The fibre is irreducible: otherwise split its reduced defining polynomial
into coprime factors of degrees d and 4-d. Their intersection has length
d(4-d)>=3. This length follows directly from the Hilbert series of their
length-two Koszul resolution, (1-t^d)(1-t^(4-d))/(1-t)^3. All intersections
would be transverse and among the two nodes, giving length at most two,
a contradiction. The fibre is reduced because it is generically smooth.
Therefore both nodes are nonseparating.

A nodal plane quartic has relative dualizing O(1), which is ample, so this is
already the stable model. Since a is a unit, the integral Petri map is an
isomorphism. This completes the odd-place table.

## 4. A lower bound for the ACTUAL Hodge determinant norm

Use the Hodge inner product

\[
 \langle\alpha,\beta\rangle=\frac i2\int_{C_a}\alpha\wedge\overline\beta,
 \qquad \|e(a)\|_H^2=\det(\langle\alpha_i,\alpha_j\rangle),
\]

where alpha_i are the canonical forms corresponding to X,Y,Z via the fixed
weighted residue construction. A different fixed genus-three normalization
only changes the constants below.

### Proposition 4.1

There is a constant c_H>0 depending on this fixed family and normalization,
but not on a, such that on every smooth complex fibre with a != 0,

\[
 \boxed{\|e(a)\|_H\ge\frac{c_H}{\max(1,|a|)}}.
 \tag{4.1}
\]

**Proof away from infinity.** At a smooth fibre the three forms are independent.
At a binodal fibre their restrictions to the normalization, away from the
nodes, are also independent: a stable differential vanishing on that open set
vanishes identically. Choose finitely many closed coordinate discs in the
smooth locus of the limiting fibre. The Gram form obtained by integration only
on those discs is positive definite. Indeed a combination with zero integral
vanishes on open discs, hence vanishes identically by analytic continuation.

The discs deform holomorphically in the nearby smooth locus. Their Gram
matrices depend continuously on a and retain a uniform positive lower bound.
The full Hodge Gram matrix is greater in the Hermitian positive-semidefinite
order than this core Gram matrix, so its determinant is uniformly bounded
below. To justify the determinant comparison, conjugate by the positive square
root of the core matrix: all resulting eigenvalues are at least one.

This argument applies near every finite limiting parameter, including a=0
(the smooth weighted hyperelliptic limit) and all four roots of 4a^4=1
(the binodal limits). On the compact remainder continuity gives a positive
minimum. No delta-invariant or spectral estimate has been used.

**At infinity.** On the quadratic cover (3.2) the family has a smooth Fermat
limit and e_infty is a nonvanishing Hodge frame, whose norm is bounded below.
Equation (3.3) gives ||e||_H=|nu|^2||e_infty||_H=|a|^-1||e_infty||_H.
Combining the finitely many regions proves (4.1).

## 5. A genuine height inequality with one explicit dyadic defect

Let mu_2(e) be the normalized logarithmic order of the rational Hodge section e
in the ACTUAL stable Hodge lattice above 2. Define

\[
 \boxed{\kappa_2(a)=\mu_2(e)-v_2(v)\log2.}
 \tag{5.1}
\]

No boundedness, sign, or explicit formula for kappa_2 is assumed.

At odd primes the preceding models show

\[
 \operatorname{ord}_{p,\mathrm{st}}(e)=v_p(v).
\]

For integral a, the weighted canonical basis is a stable integral basis. At
denominator places (3.3) contributes precisely -v_p(a)=v_p(v), after normalizing
the quadratic extension. Therefore the definition of arithmetic degree gives

\[
 \boxed{h_F(C_a)=\log v+\kappa_2(a)-\log\|e(a)\|_H.}
 \tag{5.2}
\]

This uses the Hodge norm directly. It does NOT require a metrized Mumford
isomorphism, a Petri norm, or a delta asymptotic. Fixed conventions may add a
constant depending only on genus; absorb it in C_H below.

By (4.1),

\[
 h_F(C_a)\le\log\max(|u|,v)+\kappa_2(a)+C_H.
\]

Since max(|u|,v)<=2B and log B<=D_odd/4,

\[
 \boxed{h_F(C_a)\le\tfrac14D_{\rm odd}(a)+\kappa_2(a)+C_0,}
 \tag{5.3}
\]

with C_0 independent of the rational parameter. Equivalently,

\[
 \boxed{3h_F(C_a)\le\tfrac34D_{\rm odd}(a)+3\kappa_2(a)+3C_0.}
 \tag{5.4}
\]

This is the principal quantitative advance of the round. It is a bound for
an actual Hodge height, with an explicitly retained missing local calculation,
not just a formal rearrangement of the desired inequality.

Let D_2 be the entire dyadic stable thickness, including both node types.
All odd nodes are nonseparating, so D=D_odd+D_2. Consequently

\[
 \boxed{3h_F-(D+\delta_F)
 \le-\tfrac14D_{\rm odd}+3\kappa_2-D_2-\delta_F+3C_0.}
 \tag{5.5}
\]

The remaining bound for this fixed family is thus a signed dyadic/scalar-delta
estimate. It is sufficient to bound

\[
 3\kappa_2(a)-D_2(a)-\delta_F(C_a)-\tfrac14D_{\rm odd}(a)
\]

above uniformly. We do NOT require its summands to be bounded separately.
A uniform upper bound for kappa_2 and lower bound for delta_F would suffice,
but neither is asserted here. In particular, the fact that only one prime
remains is not a proof that its correction is O(1).

The original W-form, when the actual Noether identity is supplied, is unchanged:
12h=W+D+delta-c makes W<=3(D+delta)+C equivalent to
3h<=D+delta+(C-c)/4. No new field or height term is added to that final target.

## 6. Retained Petri signed residual: an independent accounting check

Keep the original conventions L=log||j_nu||, H=Ind-2D_1, and

\[
 \mathcal R=H-2D_0-2\delta_F-L.
\]

Let H_2 and D_{0,2} be the actual normalized dyadic terms and define

\[
 E_2=H_2-v_2(u)\log2-2D_{0,2},\qquad
 \Psi_\infty=J+2\delta_F+L,
\]

\[
 \mathcal S=\tfrac14D_{\rm odd}-H_{\rm num}-J
 =\tfrac12\log(Q_{\rm odd}/B^2)\ge0.
\]

Using (3.1) gives the EXACT equality

\[
 \boxed{\mathcal R=-\tfrac74D_{\rm odd}-\mathcal S+E_2-\Psi_\infty.}
 \tag{6.1}
\]

Thus the separate proximity term Lambda_infty is unnecessary for rational
parameters. The arithmetic factorization already supplies enough finite
thickness. Both J and the actual dyadic correction remain; the nonnegative
slack S may also be retained rather than discarded.

This is not a global height theorem. No value for E_2 or for Psi_infty has
been supplied by this identity. The height route (5.5) is preferable for the
next calculation because it avoids the still-separate realization of the
metrized Petri/Mumford comparison.

## 7. Additional analytic sublemma: two-node Hodge growth

This lemma is not needed for the coarse height bound (5.3), but gives an actual
norm estimate that can later be consumed by the determinant-metric work.

Near a_0 with 4a_0^4=1, put q=4a^4-1 and s=-log|q|. Then

\[
 \boxed{\log\|e(a)\|_H=\log s+O(1).}
 \tag{7.1}
\]

The norm is the unsquared Hodge determinant norm.

### Residue rank

The two nodes have z=zeta,-zeta with zeta^2=2a_0^2. Locally a plane dualizing
form is eta=dy/F_z. A tangent branch satisfies z-zeta=k y+O(y^2), k^2=-zeta,
and eta has residue r=-1/(4k). The residues of eta,y eta,z eta are therefore
r(1,0,zeta) at one node and r'(1,0,-zeta) at the other. The two-row residue
matrix has rank two, since its X,Z minor is -2 zeta r r' != 0. Its kernel is
the nonzero differential y eta on the genus-one normalization.

Choose a constant residue-adapted basis beta_0,beta_1,beta_2: beta_0 has zero
limiting residues and beta_1,beta_2 have the two unit residue vectors. This is
an invertible constant change from the canonical frame up to a holomorphic unit.

### Collar integration, not a quoted period asymptotic

For a node xy=t, the dualizing frame is dx/x=-dy/y. A holomorphic family of
stable differentials on a fixed smaller bidisc has on its plumbing annulus a
convergent expansion

\[
 \left(r(t)+\sum_{n\ge1}c_n(t)x^n+\sum_{n\ge1}d_n(t)y^n\right)\frac{dx}{x}.
\]

The coefficients have geometric bounds uniform on the smaller disc. On the
round annulus |t|/r_0<|x|<r_0, angular orthogonality separates the constant,
positive, and negative Fourier modes. The constant mode contributes

\[
 2\pi|r(t)|^2\log(r_0^2/|t|).
\]

The positive modes contribute at most
pi sum |c_n(t)|^2 r_0^(2n)/n, and the negative modes satisfy the analogous
bound because y=t/x. Both sums are uniformly bounded. Cross terms between
forms have the same bounded remainders by Cauchy-Schwarz after the residue
mode has been removed. Thus the collar Gram contribution is

\[
 2\pi\log(1/|t|)\,r_i(t)\overline{r_j(t)}+O(1).
\]

The two actual node parameters t_1,t_2 are q times holomorphic units, so
-log|t_i|=s+O(1). Residues vary analytically; their differences from the limiting
unit vectors are O(q), whose products with s remain bounded. Integration on
the nondegenerating core is bounded, and its restriction to beta_0 is bounded
below by a positive constant, exactly as in Proposition 4.1.

Accordingly the Gram matrix in this basis has the form

\[
 G(a)=\begin{pmatrix}
 A(a)&O(1)&O(1)\\
 O(1)&2\pi s+O(1)&O(1)\\
 O(1)&O(1)&2\pi s+O(1)
 \end{pmatrix},\qquad 0<c\le A(a)\le C.
\]

Expanding the determinant, or taking a Schur complement, yields
c_1 s^2<=det G<=c_2 s^2. Since ||e||_H^2=det G up to a bounded nonzero
frame factor, (7.1) follows.

### Scope of the possible metric consumer

If the ACTUAL metrized Mumford comparison later supplies the pointwise
relation L=delta_F+log||Xi||_H+constant, with Xi=q^2 times a unit times e^9
near this binodal point, then (7.1) would give

\[
 L=\delta_F-2s+9\log s+O(1),\qquad
 2\delta_F+L=3\delta_F-2s+9\log s+O(1).
\]

These two implications are conditional on that pointwise metric comparison.
They are NOT inferred merely from equality of arithmetic degrees. In this
conditional consumer, the much weaker local lower bound
delta_F >= (2/3)s-3log s-C would suffice for a lower bound on 2delta_F+L.
The present note proves neither that scalar-delta bound nor the pointwise
metric comparison. The preferred height route (5.5) does not need the latter.

## 8. Next exact calculation

Do not repeat the monic tower or the boundary-only ideal obstruction. Do not
formalize the arithmetic inequality as merely a wrapper assuming Qodd>=B^2:
prove the two parity cases in Proposition 2.1.

For the mathematical continuation, calculate the stable Hodge lattice above 2
relative to the explicitly fixed frame e, so that kappa_2 in (5.1) is known.
The required object is rank three; the rank-six Petri comparison and its
Faltings metric need not be solved first for the height route. Retain the
negative dyadic thickness and the finite margin in (5.5).

For the analytic continuation, establish a lower bound for the actual
Faltings delta function on this fixed family, or directly for the signed
combination in (5.5). The known Hodge collar norm is not itself such a delta
estimate. Results about a surrogate heat multiplier are not substituted for
the actual spectral invariant.

This round supplies a strict 1/4 finite-thickness margin in the h-form of the
fixed-family target, subject only to the displayed dyadic and delta terms.
The constants are uniform in a on this fixed family, not uniform over arbitrary
curves in M_3 or over arbitrarily chosen parameter pencils.
