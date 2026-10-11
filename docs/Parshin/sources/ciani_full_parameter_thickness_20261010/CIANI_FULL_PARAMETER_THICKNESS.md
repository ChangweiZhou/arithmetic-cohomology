# Ciani full-parameter thickness by switching the actual elliptic quotients

Project date: 10 October 2026.

## Status and precise advance

This is a new paper-level deduction from the geometric inputs already retained in
`Parshin/Absorption` and the skeletal audit, together with Changwei Zhou's supplied
scalar delta bound. It is not a new Lean build or an independent formal verification
of those geometric inputs. No repository source was changed in this iteration.

The new result removes **both** real-parameter restrictions from the coefficient-two
bound for the existing two-parameter family. It does not replace the stronger
coefficient-one bounds already available on their restricted parameter regions.
The proof does not assume that elliptic quotient moduli stay in a compact set.
It chooses between two actual quotient diagrams of the same curve and pays the
remaining modular-norm growth with the chosen quotients' full stable discriminants.

### Theorem

Let

\[
 C_{s,a}:(XZ-Y^2)^2=s^2(X^4+aX^2Z^2+Z^4),\qquad s,a\in\mathbf Q,
\]

be smooth. Thus, in the notation below, \(s(a^2-4)LR\ne0\).
Let \(D_0,D_1\) be the normalized full stable thicknesses of nonseparating and
separating nodes at **all** finite places. Set
\(W=\overline\omega_{C_{s,a}}^{\,2}\). Use the source normalization

\[
 12h_F(C)=W+D_0+D_1+\delta_{\mathrm{Fal}}(C)-12\log(2\pi).
 \tag{N}
\]

Then

\[
 \boxed{12h_F(C_{s,a})\le 3D_0(C_{s,a})+C_H,\qquad C_H<94,}
 \tag{T1}
\]

and, using Zhou's supplied genus-three lower bound,

\[
 \boxed{W(C_{s,a})+D_1(C_{s,a})\le 2D_0(C_{s,a})+192.}
 \tag{T2}
\]

The numerical constant is tied to (N) and the elliptic modular norm displayed in
Section 6. Before rounding it is

\[
 C_W=3\log(512001)+112\log2+30\log\pi+\frac{323}{8}
     \approx191.78762637.
 \tag{T3}
\]

A change of fixed normalization changes this additive constant, not the coefficients
or parameter domain. The parameter domain is every smooth rational pair in this
specified two-parameter family, not every Ciani quartic or every genus-three curve.
No bound on numerator or denominator heights is imposed.

## 1. Frozen inputs and source boundary

Inspected sources:

* `1e8b77317afec5ee9b6ef2039ffb5c2bc10d4dc0`,
  `docs/Parshin/ELLIPTIC_QUOTIENT_ABSORPTION.md` and the Absorption modules.
* Draft PR #57, head `26af41d6dd432a4b5a3189601eaf2c881a9d6272`,
  `docs/Parshin/CIANI_SKELETAL_AUDIT_2026-10-10.md`.
* `analytic_torsion_arakelov_twisted_2026_polished(1).tex`, theorem `thm:Lg`.

The source-derived geometric inputs are:

1. Three degree-two genus-one quotients with a Klein-four action and genus-zero
   full quotient yield a polarized degree-eight isogeny to the Jacobian. For
   normalized stable heights,
   \[
    h_F(C)\le h_F(E_0)+h_F(E_1)+h_F(E_2)+\tfrac12\log8.
    \tag{I}
   \]
2. The simultaneously compatible skeletal argument gives, for those **actual**
   three quotients,
   \[
    d_0+d_1+d_2\le2D_0(C),\qquad d_i=\Delta^{\mathrm{st}}_{E_i}.
    \tag{S}
   \]
   All finite places, including residue characteristic two, are retained.
3. An elliptic quotient with rational geometric j-invariant has
   \[
    d_i=\log\operatorname{den}(j_i),\qquad
    12h_F(E_i)=d_i+A_\infty(E_i),
    \tag{E}
   \]
   where \(A_\infty=-\log\|\Delta_{\mathrm{mod}}\|_{\mathrm{Hdg}}\).
4. Numerical Noether is (N). The supplied analytic theorem specializes to
   \[
    \delta_{\mathrm{Fal}}(C)\ge L_3
    :=\frac{13}{8}-82\log2-18\log\pi.
    \tag{Z}
   \]

Their realization by quotient schemes, Picard/Neron models, compatible skeleta and
actual metrics is not newly formalized here. The existing Lean report explicitly
retains such realizations as inputs. The new work starts with the actual alternative
quotient construction and arithmetic estimates in Sections 3--5. Section 6 makes
an already-used elliptic modular-norm estimate quantitatively explicit. It is not
another proof of the supplied scalar delta theorem.

## 2. The original diagram and the exact remaining cost

Write

\[
 L=1-(a+2)s^2,\qquad R=1-(a-2)s^2,
 \qquad x=\frac{(a+2)R}{4}.
 \tag{2.1}
\]

The exact complementary identity is

\[
 1-x=\frac{(2-a)L}{4}.
 \tag{2.2}
\]

Smoothness implies \(x\notin\{0,1\}\) and \(a\ne\pm2\).
The original quotient invariants are

\[
 j_0(a)=16\frac{(a^2+12)^3}{(a^2-4)^2},
 \qquad j_1=j_2=J(x),
 \qquad J(x)=64\frac{(1+3x)^3}{x(1-x)^2}.
 \tag{2.3}
\]

The existing all-parameter estimate kept the unbounded terms
\(A_\infty(E_i)\). Unboundedness is not denied: the new argument pays them
rather than declaring them to be \(O(1)\).

## 3. Another actual Klein-four diagram on the same curve

Let \(\zeta\) be a primitive eighth root of unity and \(\zeta^2=i\).
The coordinate change

\[
 T:(X:Y:Z)\longmapsto(\zeta X:Y:\zeta^{-1}Z)
 \tag{3.1}
\]

gives the literal polynomial identity

\[
 F_{s,a}(\zeta X,Y,\zeta^{-1}Z)=F_{is,-a}(X,Y,Z).
 \tag{3.2}
\]

Indeed \(XZ-Y^2\) is unchanged, the two pure fourth powers change sign,
and \(X^2Z^2\) does not. Thus \(C_{is,-a}\) and \(C_{s,a}\) are isomorphic
over \(\mathbf Q(\zeta)\). Applying the existing quotient construction to
\(C_{is,-a}\) and transporting it through (3.1) gives three actual degree-two
quotients of \(C_{s,a}\).

In original coordinates, the second Klein-four group is generated by

\[
 \tau:(X:Y:Z)\mapsto(X:-Y:Z),\qquad
 \sigma':(X:Y:Z)\mapsto(iZ:Y:-iX).
 \tag{3.3}
\]

Both preserve the equation, square to the identity, and commute. The full quotient
has genus zero because this diagram is conjugate to the original one on the rotated
curve; the intermediate quotients have genus one by that same transport. This is
not a formal change of a j-formula without a curve map.

The fixed quotient invariant is still \(j_0(-a)=j_0(a)\). The two other quotient
models, in the transported Ciani coordinates, have binary quartic equations

\[
 w^2=16L z_1^4+16z_1^2z_2^2+(2-a)z_2^4,
 \qquad
 w^2=16L z_1^4-16z_1^2z_2^2+(2-a)z_2^4.
 \tag{3.4}
\]

Their j-invariant is

\[
 J_*(x)=64\frac{(4-3x)^3}{(1-x)x^2}.
 \tag{3.5}
\]

For verification using the existing even-quartic formula, set
\(A=16L,B=\pm16,C=2-a\). Then
\(AC=64(1-x)\), \(B^2-4AC=256x\), and direct substitution gives (3.5).
All branch factors are nonzero on the stated smooth locus.

The identity

\[
 J(x)=J_*(1-x)
 \tag{3.6}
\]

now allows an actual choice of diagram:

* for \(x\ge1/2\), take the rotated diagram and put \(y=x\);
* for \(x<1/2\), take the original diagram and put \(y=1-x\).

In either case

\[
 y\in\mathbf Q,\qquad y\ge\tfrac12,\qquad y\ne1,
 \qquad (j_0,j_1,j_2)=(j_0(a),J_*(y),J_*(y)).
 \tag{3.7}
\]

The selected diagram still satisfies (I) and (S), with the same degrees and the same
intrinsic \(D_0(C)\). No estimate for a sum of all six quotients is used.

### Normalized descent and finite-place weights

Some quotient maps are defined over a fixed cyclotomic extension rather than over
\(\mathbf Q\). This does not create a new parameter cost. Their j-invariants are
rational. At a rational prime p, after any common stable extension K,

\[
 \frac1{[K:\mathbf Q]}\sum_{w\mid p}
 \max(0,-\operatorname{ord}_w(j))\log Nw
 =\max(0,-v_p(j))\log p,
\]

using \(\operatorname{ord}_w(j)=e_wv_p(j)\) and
\(\sum_{w\mid p}e_wf_w=[K:\mathbf Q]\). At the complex places, rational j gives
the same elliptic isomorphism class under every embedding, so the normalized
archimedean sum is the same single modular norm. Stable height, stable node thickness
and normalized W are unchanged by the common extension and the curve isomorphism.
The finite identity (S) can also simply be proved locally over K and summed with
these weights, exactly as in its original proof.

## 4. The moving quotient: a uniform square-root denominator bound

Put \(y=P/Q\) in lowest terms. Then

\[
 P,Q\in\mathbf Z_{>0},\quad \gcd(P,Q)=1,
 \quad Q\le2P,\quad P\ne Q,
\]

and

\[
 J_*(y)=\frac{64(4Q-3P)^3}{(Q-P)P^2}.
 \tag{4.1}
\]

### Exact cancellation lemma

Let

\[
 G=\gcd\bigl(64(4Q-3P)^3,\ |Q-P|P^2\bigr).
\]

Then

\[
 \boxed{G=2^c,\quad0\le c\le12,\quad
 \operatorname{den}(J_*)=\frac{|Q-P|P^2}{G}.}
 \tag{4.2}
\]

For an odd prime dividing P, the numerator core is \(4Q\) modulo that prime
and is a unit. For an odd prime dividing Q-P, it is P modulo that prime and
is again a unit. Thus all cancellation is at two.

The complete two-adic cases are:

| Primitive parity case | Cancellation exponent c |
|---|---:|
| P odd, Q even | 0 |
| P,Q odd | \(\min(6,v_2(Q-P))\) |
| Q odd, \(v_2(P)=1\) | 2 |
| Q odd, \(v_2(P)=2\) | 4 |
| Q odd, \(v_2(P)\ge3\) | \(\min(12,2v_2(P))\) |

In the last case, \(v_2(4Q-3P)=2\). The case with zero numerator is
\((P,Q)=(4,3)\), and belongs to the fourth row: G=16 and the reduced denominator
of zero is one. No valuation of zero is needed anywhere.

Since \(0<Q\le2P\),

\[
 |4Q-3P|\le5P.
\]

Writing \(d=\operatorname{den}(J_*)\), we obtain

\[
 \frac{|J_*|^2}{d}
 =\frac{2^{12}(4Q-3P)^6G}{|Q-P|^3P^6}
 \le2^{24}5^6,
\]

because \(|Q-P|\ge1\). Define

\[
 K=2^{12}5^3=512000.
\]

Then

\[
 \boxed{|J_*|\le K\sqrt d,
 \qquad \log(1+|J_*|)\le\tfrac12\log d+\log(K+1).}
 \tag{4.3}
\]

For the second inequality use \(d\ge1\), not a floating-point approximation.
This is a uniform arithmetic estimate for the *reduced* denominator.

## 5. The fixed quotient: remove the old real restriction on a

Write \(a=m/n\), where \(n>0\), \(\gcd(m,n)=1\), and \(m\ne\pm2n\).
Set

\[
 T=m^2+12n^2,\qquad D=n|m^2-4n^2|>0.
\]

The actual reduced fraction for j is obtained from

\[
 j_0(a)=\frac{16T^3}{D^2}.
 \tag{5.1}
\]

The already-proved cancellation lemma says

\[
 G_0=\gcd(16T^3,D^2)=2^{c_0},\qquad0\le c_0\le16.
 \tag{5.2}
\]

For completeness, an odd prime dividing n cannot divide T; an odd prime dividing
\(m^2-4n^2\) sees \(T\equiv16n^2\), again a unit. At two, primitivity gives
\(v_2(T)=0,2,\text{ or }4\): if n is even or m is odd then T is odd; for n odd
and \(4\mid m\), it is 2; for \(m=2k\) with n,k odd,
\(T=4(k^2+3n^2)\) and \(k^2+3n^2\equiv4\pmod8\), so it is 4.
Thus \(v_2(16T^3)\le16\), proving the stated cap.

The new elementary size estimate is

\[
 \boxed{T\le5D.}
 \tag{5.3}
\]

Put M=|m|. Since M is an integer and M differs from 2n, there are two cases.

If \(M\ge2n+1\), then

\[
 5D-T=(5n-1)M^2-20n^3-12n^2
 \ge4n^2+n-1>0.
\]

If \(M\le2n-1\), then

\[
 5D-T=20n^3-12n^2-(5n+1)M^2
 \ge4n^2-n-1>0.
\]

These lower bounds use n>=1. No real bound on a is present.
Writing \(d_0=\operatorname{den}(j_0)=D^2/G_0\), equations (5.1)--(5.3) give

\[
 j_0\le16\cdot5^3D\le16\cdot5^3\cdot2^8\sqrt{d_0}=K\sqrt{d_0}.
\]

Consequently the *same* constant as in (4.3) gives

\[
 \boxed{\log(1+|j_0|)\le\tfrac12\log d_0+\log(K+1).}
 \tag{5.4}
\]

This closes the second real-parameter restriction, independently of the selection
of moving quotients.

## 6. The elliptic modular cost, with one explicit coarse constant

Use the elliptic modular convention already displayed in the source:

\[
 \|\Delta_{\mathrm{mod}}(E)\|_{\mathrm{Hdg}}
 =(2\pi)^{12}|\Delta(\tau)|(\operatorname{Im}\tau)^6,
 \qquad
 \Delta(\tau)=q\prod_{n\ge1}(1-q^n)^{24},\quad q=e^{2\pi i\tau}.
 \tag{6.1}
\]

Here \(j=E_4^3/\Delta\) with
\(E_4=1+240\sum_{n\ge1}\sigma_3(n)q^n\); the normalization is the usual j,
not j/1728. A choice of tau in the standard fundamental domain has
\(Y=\operatorname{Im}\tau\ge\sqrt3/2\). We prove the coarse estimate

\[
 \boxed{A_\infty(E)\le\log(1+|j(E)|)+14.}
 \tag{6.2}
\]

This is an explicit version of the modular-norm bound already used in PR #57.
Only the standard elliptic Fourier/product identities in (6.1) and for E4 are
used in this step; no new estimate for scalar analytic torsion is needed.

For \(\sqrt3/2\le Y\le2\), set \(r=|q|\le\rho=e^{-\pi\sqrt3}<1/100\).
Absolute convergence and \(-\log(1-u)\le u/(1-u)\) give

\[
 -\log|\Delta(\tau)|\le-\log r+
 24\sum_{n\ge1}\frac{r^n}{1-r^n}
 \le4\pi+\frac{24\rho}{(1-\rho)^2}.
\]

Also \(-6\log Y\le3\log(4/3)\le1\), and \(-12\log(2\pi)<0\).
Thus

\[
 A_\infty(E)<\frac{88}{7}+\frac{2400}{9801}+1<14.
\]

We used \(\pi<22/7\) and \(\rho<1/100\). The latter follows from
\(\pi>3\), \(\sqrt3>5/3\), and \(e^5>100\), whose positive Taylor
partial sum through degree six already exceeds 100.

For \(Y\ge2\), \(r\le e^{-4\pi}<1/10000\); for example \(\pi>3\)
and \(e^3>10\) suffice. Since
\(\sigma_3(n)\le n^4\le16^{n-1}\),

\[
 |E_4-1|\le\frac{240r}{1-16r}\le\frac{240}{9984}<\frac12.
\]

Hence \(|E_4|\ge1/2\) and
\(|\Delta|=|E_4|^3/|j|\ge1/(8|j|)\). Equation (6.1) implies

\[
 A_\infty(E)\le\log|j|+\log8-6\log Y-12\log(2\pi)
 \le\log(1+|j|)+14.
\]

Here j is nonzero because E4 is bounded away from zero in this region. The other
region includes the elliptic points and j=0. This proves (6.2) globally.

For each of the three *selected* quotient Jacobians, Sections 4--5 and (E) now give

\[
 A_\infty(E_i)\le\tfrac12\Delta^{\mathrm{st}}_{E_i}+B,
 \qquad B=\log(512001)+14.
 \tag{6.3}
\]

The modular cost need not be bounded by a constant by itself. It is bounded by
half of the same stable discriminant appearing in the finite skeletal budget.

## 7. Close the full-parameter thickness estimate

Write \(d_i=\Delta^{\mathrm{st}}_{E_i}\) for the selected diagram. Combining
(I), (E), (6.3), and (S) gives

\[
 \begin{aligned}
 12h_F(C)
 &\le\sum_{i=0}^2\bigl(d_i+A_\infty(E_i)\bigr)+6\log8\\
 &\le\tfrac32\sum_{i=0}^2d_i+3B+6\log8\\
 &\le3D_0(C)+C_H,
 \end{aligned}
\]

where

\[
 C_H=3\log(512001)+42+6\log8
     \approx93.91489482<94.
\]

Noether (N) therefore gives the still-signed estimate

\[
 \boxed{W+D_1+\delta_{\mathrm{Fal}}
 \le2D_0+C_H+12\log(2\pi).}
 \tag{7.1}
\]

Finally consume the supplied lower bound (Z):

\[
 W+D_1\le2D_0+C_H+12\log(2\pi)-L_3=2D_0+C_W.
\]

Simplification gives (T3). A rigorous ceiling C_W<192 follows, for example, from

\[
 \log512001<13.147,\quad\log2<0.6932,\quad\log\pi<1.146.
\]

The accompanying script certifies the first two by positive rational Taylor lower
bounds for the exponential; for the third it certifies
\(\exp(1.146)>22/7>\pi\). These imply

\[
 C_W<3(13.147)+112(0.6932)+30(1.146)+323/8
     =191.8344<192.
\]

Thus (T2) has a concrete nonoptimal constant in the fixed conventions. In a different
constant normalization of height, delta, or the modular norm, retain the symbolic
formula (7.1) with the corresponding constant shift instead of copying 192.

### Direct consumption by the existing thickness target

Write \(D=D_0+D_1\). Since \(D_0,D_1\ge0\), \(C_H<94\), and
\(-L_3<76\), the same estimates give

\[
 3h_F-(D+\delta_{\mathrm{Fal}})
 \le-\tfrac14D_0-D_1+\tfrac14C_H-L_3<100.
\]

Thus the existing height-form target holds with constant 100. Likewise,

\[
 W-3(D+\delta_{\mathrm{Fal}})
 \le-D_0-4D_1+192-3L_3<420.
\]

The new finite-thickness inequality (T2) therefore also closes the original
coefficient-three form on the full smooth rational two-parameter domain.
These are consequences of the stated inputs, not additional hypotheses.

## 8. Why the earlier Pell sequence is no longer an obstruction to this bound

Take \(U^2-2V^2=1\), \(s=V/U\), and \(a=0\). Then

\[
 x=1-\frac1{2U^2},\qquad
 J_*(x)=\frac{64(2U^2+3)^3}{(2U^2-1)^2}.
\]

The denominator is exactly \((2U^2-1)^2\): the numerator has no common odd prime,
and the denominator is odd. Thus

\[
 \log|J_*|=2\log U+O(1),\qquad
 \Delta^{\mathrm{st}}_{E_*}=4\log U+O(1).
\]

The chosen j still tends to infinity. Nothing contradicts PR #57's observation that
uniform compactness fails. What changes is that its growth is now paid with the
one-half discriminant estimate, under an actual alternative quotient diagram.
This also tests that a smaller uniform coefficient than one half cannot replace
(4.3) with an additive constant along this sequence. It is not a sharpness claim
for the global self-intersection coefficient two.

## 9. Formalization handoff and what has not been claimed

Reuse the existing quotient polynomial identities, actual-rational-denominator
lemmas, simultaneous skeletal budget, normalized elliptic height identity, and
fixed-degree isogeny comparison. The new mathematical tasks are finite and explicit:

1. Formalize (3.2), (3.5), (3.6), and the two-way choice producing y>=1/2. Transport
   the existing actual quotient diagram across the curve isomorphism. A bare
   substitution into a numerical j-formula is not its geometric replacement.
2. Reuse the fixed-quotient gcd bound; add T<=5D and the actual Rat.den inequality
   (5.4). Add the moving-quotient gcd cap 2^12 and inequality (4.3), including j=0.
3. Add the one-sided modular bound (6.2), with the stated modular Fourier/product
   inputs, and the one-sided elliptic bound 12h_E<=3d_E/2+B.
4. Compose with the already-proved finite budget and the supplied Zhou delta bound.
   This is a one-sided consumer, not the old compact absolute-error interface.

The geometric realization boundary of the source remains: this iteration is not
an end-to-end Lean construction of quotient schemes, Picard/Neron models,
Berkovich skeleta or Arakelov metrics. Nor is it a theorem on all genus-three curves.
The proof is a new parameter-uniform consequence for the precise two-parameter
family, using the source's retained geometric theorems.

## 10. Exact checks

`verify_quotient_switch.py` passed 26 groups, including:

* Exact curve rotation, alternate involution and quotient j identities;
* Complete parity-case formulas for the moving quotient's two-adic cancellation;
* 78,971 primitive fixed-quotient integer pairs;
* 61,375 primitive moving-quotient pairs;
* 22,092 smooth rational two-parameter samples, of which 16,066 have |a|>1;
* Both actual quotient choices, and 16 exact Pell regressions;
* Rational certificates for the coarse modular constant and the final ceiling 192.

These are exact symbolic/arithmetic checks. They supplement the universal proofs
above; they do not certify the geometric inputs, analytic identities, or Lean.
