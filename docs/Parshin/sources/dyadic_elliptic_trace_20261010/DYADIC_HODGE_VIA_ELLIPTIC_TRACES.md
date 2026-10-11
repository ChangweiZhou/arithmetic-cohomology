# An explicit dyadic Hodge bound from three elliptic quotient maps

Date: 10 October 2026.

## Status and scope

This is a new paper-level argument and a reproducible exact-algebra check package.
It is not a Lean build, an independent adversarial audit, or an exact computation
of a stable basis. The user reports that the preceding rational-compensation and
Hodge-height round has been formalized in Lean. That reported completion is the
starting point here. The live shared Parshin ref fetched for this round remained
`c557f3c3607671341fc19ed2ed6c173e4d203b7a`; the fetched main head was
`e7d490d8a313a59166080b15a308dcda1e91d5b7`. These fetches did not independently
identify a newer receipt for the reported completed round.

The preceding input is `DOUBLE_CONIC_RATIONAL_COMPENSATION.md`, supplied in the
conversation. Its normalized height inequality is

\[
 h_F(C_a)\le \tfrac14D_{0,\mathrm{odd}}(a)+\kappa_2(a)+C_0.
 \tag{0.1}
\]

This note does not re-prove that result or count it as new. It bounds the actual
remaining dyadic correction in the precise residue frame used there. No
compactness assertion about a moduli-stack metric is substituted for that bound.

The conclusion is

\[
 \boxed{-6\log2\le\kappa_2(a)\le-\tfrac52\log2
 \quad\text{for }a\in\mathbf Q^\times.}
 \tag{0.2}
\]

The numerical interval is frame-dependent. The induced height statement is not:

\[
 \boxed{h_F(C_a)\le\tfrac14D_{0,\mathrm{odd}}(a)+C_0-\tfrac52\log2.}
 \tag{0.3}
\]

The new geometric step is an integral pullback/trace lemma. Section 5 gives its
proof, including extension to actual models and identification of the generic
trace. Its input is proper-flat Gorenstein integral curve duality, stated there
with the exact modules and pairings. This is the integral-duality infrastructure
required by the proof, not an extra estimate for the desired Hodge correction.
A Lean port must produce the maps on the actual models; formalizing the scalar
index bounds without those maps would not establish (0.2).

Not proved here: an explicit stable basis or dual graph at 2; an exact value of
the bounded index below; a lower bound for the actual Faltings delta invariant;
the full arithmetic thickness target; a result for all genus-three curves; or
the same bound for arbitrary algebraic, rather than rational, parameters.

## 1. Frozen family, differential frame, and valuation conventions

Let

\[
 C_a:\ (XZ-Y^2)^2=a^2(X^4+Z^4),\qquad a=u/v\in\mathbf Q^\times,
 \quad v>0,\quad \gcd(u,v)=1.
\]

Use the weighted model

\[
 XZ-Y^2=aU,\qquad U^2=X^4+Z^4.
\]

On the chart X=1 write z=Z/X, y=Y/X, w=U/X^2. To avoid confusing a local
coordinate with the rational numerator, w is used for the weighted coordinate
throughout this note. Thus

\[
 y^2=z-aw,\qquad w^2=1+z^4.
\]

For the ordered equations q=z-y^2-aw and g=w^2-1-z^4 and ambient volume form
dy wedge dz wedge dw, the fixed residue generator is

\[
 \eta=\frac{dy}{2w-4az^3}=\frac{dz}{4yw}.
 \tag{1.1}
\]

Indeed 2y dy=(1-2az^3/w)dz. The canonical basis and its determinant are

\[
 (\alpha_X,\alpha_Y,\alpha_Z)=(\eta,y\eta,z\eta),\qquad
 e=\alpha_X\wedge\alpha_Y\wedge\alpha_Z.
 \tag{1.2}
\]

The apparent denominators in (1.1) describe a rational differential; its regularity
on a smooth generic curve is supplied by the residue construction. No assertion
that this is an integral basis of the dyadic stable model is made.

Choose a finite extension L/Q_2 over which C_a is stable and the three genus-one
quotients below have good models. Enlarge it to split nodes and any required
points; this does not change normalized orders. Let R=O_L and normalize the
valuation v_L by v_L(2)=1. If ord_pi is the integer-valued uniformizer valuation
and e_L=ord_pi(2), then v_L=ord_pi/e_L.

For a free rank-one R-lattice H in its generic line and a nonzero rational
section s=c h, define

\[
 d_H(s)=v_L(c).
\]

Let d_C(e) be this order in det H^0(C_st,omega). Then the preceding note's
correction is

\[
 \boxed{\kappa_2(a)=\bigl(d_C(e)-v_2(v)\bigr)\log2.}
 \tag{1.3}
\]

The global normalized sum above 2 equals this local value: for the curve and
section defined over Q_2 the normalized stable order is unchanged by further
finite extension, and the local degree weights sum to the global degree.

## 2. Three actual degree-two quotient maps

There are commuting involutions

\[
 \tau:[X:Y:Z]\mapsto[X:-Y:Z],\qquad
 \sigma:[X:Y:Z]\mapsto[Z:Y:X].
\]

### 2.1 The quotient by tau

The map (z,y,w) -> (z,w) gives the smooth genus-one curve

\[
 Q_0:\ w^2=1+z^4,\qquad \beta_0=\frac{dz}{2w}.
\]

Its pullback is

\[
 \boxed{f_0^*\beta_0=2\alpha_Y.}
 \tag{2.1}
\]

### 2.2 The other two quotients

Set

\[
 t_-=(1+z)/y,\qquad
 r_-=-\frac{w+2a(1+z+z^2)}{y^2},
\]

and

\[
 t_+=(1-z)/y,\qquad
 r_+=\frac{w-2a(1-z+z^2)}{y^2}.
\]

Substitution in y^2=z-aw and w^2=1+z^4 gives

\[
 Q_-:\ r_-^2=(1+2a^2)t_-^4-4t_-^2+2,
\]
\[
 Q_+:\ r_+^2=(1+2a^2)t_+^4+4t_+^2+2.
 \tag{2.2}
\]

For completeness these maps are quotients of degree two, not just maps to
auxiliary equations. Put P=X+Z, M=X-Z. The transformed quartic is

\[
 A(P^4+M^4)+16Y^4+B P^2M^2-8P^2Y^2+8M^2Y^2=0,
\]

with A=1-2a^2 and B=-2-12a^2. On Y=1, quotienting by the sign of M is a
quadratic equation in M^2. Its discriminant is

\[
 (Bt^2+8)^2-4A(At^4-8t^2+16)
 =64a^2\bigl((1+2a^2)t^4-4t^2+2\bigr).
\]

One recovers M^2 from t and r using 2A M^2+Bt^2+8=8ar. Since a and A are
nonzero for a in Q_2^times, the invariant function field is exactly that of Q_-.
The plus quotient is analogous. Their projective smooth completions are the
quotients by sigma and tau sigma. All three quotient curves are smooth because
the discriminants computed in Section 3 are nonzero. Adjoining the constant
point r=+sqrt(2) at t=0 identifies Q_+ and Q_- with elliptic curves; translations
do not affect their differentials.

Define beta_-=dt_-/(2r_-) and beta_+=dt_+/(2r_+). Direct differentiation gives

\[
 \boxed{f_-^*\beta_-=\alpha_X-\alpha_Z,\qquad
        f_+^*\beta_+=-\alpha_X-\alpha_Z.}
 \tag{2.3}
\]

For example

\[
 \frac{dt_-}{dz}
 =\frac{(z-1)(w+2a(z^2+z+1))}{2y^3w},
\]

so division by 2r_- gives (1-z)eta. The plus calculation is the same with
z+1 and w-2a(z^2-z+1).

In the orders (beta_0,beta_-,beta_+) and (alpha_X,alpha_Y,alpha_Z), the matrix is

\[
 \begin{pmatrix}0&1&-1\\2&0&0\\0&-1&-1\end{pmatrix},
 \quad\det=4.
\]

Consequently

\[
 \boxed{f_0^*\beta_0\wedge f_-^*\beta_-\wedge f_+^*\beta_+=4e.}
 \tag{2.4}
\]

That factor 4 will not be absorbed into an unspecified dyadic constant.

### 2.3 The generic trace identity

The involutions act on (alpha_X,alpha_Y,alpha_Z) by

\[
 \tau=\operatorname{diag}(-1,1,-1),\qquad
 \sigma=\begin{pmatrix}0&0&-1\\0&-1&0\\-1&0&0\end{pmatrix}.
\]

Thus the three quotient differentials have the three distinct nontrivial
characters of the Klein four group. On H^0(C_a,omega),

\[
 (1+\tau)+(1+\sigma)+(1+\tau\sigma)=2\operatorname{id}.
 \tag{2.5}
\]

The extension of function fields for each quotient is separable quadratic in
characteristic zero. Hence pullback after the field trace is 1 plus its
involution. Once the integral traces are constructed in Section 5, (2.5) gives

\[
 \boxed{\sum_{i=0,-,+} f_i^*T_i=2\operatorname{id}}
 \tag{2.6}
\]

on the actual stable Hodge lattice. No division by 2 is made integrally.

## 3. Explicit cubic models and discriminants with the chosen differential

Consider an even quartic

\[
 r^2=A t^4+B t^2+C,\qquad C=c^2\ne0.
\]

After adjoining c, the following is a birational map:

\[
 x=\frac{2c(r+c)}{t^2}+B,\qquad y_E=\frac{2cx}{t},
\]

onto

\[
 y_E^2=x^3-2Bx^2+(B^2-4AC)x.
 \tag{3.1}
\]

The inverse on a dense open is t=2cx/y_E and
r=(x-B)t^2/(2c)-c. Direct differentiation gives

\[
 \frac{dx}{2y_E}=-\frac{dt}{2r}.
 \tag{3.2}
\]

Thus its discriminant is the discriminant for precisely the differential beta
used above, up to a harmless sign.

For y_E^2=x^3+a_2x^2+a_4x, put
b_2=4a_2, b_4=2a_4, b_6=0, b_8=-a_4^2. Expansion gives

\[
 c_4=b_2^2-24b_4=16(B^2+12AC),
\]
\[
 \Delta=-b_2^2b_8-8b_4^3=256AC(B^2-4AC)^2.
 \tag{3.3}
\]

For Q_0 this gives

\[
 E_0:y_E^2=x^3-4x,\quad \Delta_0^{\rm ell}=2^{12},\quad j_0=1728.
\]

For Q_+ and Q_- it gives

\[
 E_\pm:y_E^2=x^3\mp8x^2+8(1-2a^2)x,
\]
\[
 c_{4,\pm}=2^7(5+6a^2),\qquad
 \Delta_\pm^{\rm ell}=2^{15}(1+2a^2)(1-2a^2)^2,
\]
\[
 \boxed{j_\pm=2^6\frac{(5+6a^2)^3}{(1+2a^2)(1-2a^2)^2}.}
 \tag{3.4}
\]

The superscript ell distinguishes these elliptic equation discriminants from
stable boundary thickness. They are NOT being identified with D_2 of C_a.

If n=v_2(a)>=0, all of 1+2a^2, 1-2a^2, and 5+6a^2 are units. If n=-k<0,
k is a positive integer and all three have valuation 1-2k. Therefore

\[
 v_2(j_i)=6\quad(i=0,-,+),
\]
\[
 v_2(\Delta_\pm^{\rm ell})=
 \begin{cases}15&n\ge0,\\18-6k&n=-k<0.\end{cases}
 \tag{3.5}
\]

This uses that a is in Q_2. If a is allowed in an arbitrary ramified extension,
valuation -1/2 is possible and cancellation in 1 plus or minus 2a^2 is possible.
The same two-case argument would then be invalid.

## 4. Constructing good elliptic models, rather than assuming a reduction criterion

For t algebraic consider

\[
 D_t:\ Y^2+tXY+Y=X^3.
\]

Computing b_2=t^2, b_4=t, b_6=1, b_8=0 gives

\[
 c_4=t^4-24t,\quad \Delta=t^3-27,\quad
 j(D_t)=\frac{t^3(t^3-24)^3}{t^3-27}.
 \tag{4.1}
\]

Given any j in Q_2 with v_2(j)=6, choose a root r of

\[
 r(r-24)^3-j(r-27)=0
\]

and a cube root t of r. The polynomial is

\[
 r^4-72r^3+1728r^2-(13824+j)r+27j.
 \tag{4.2}
\]

Its coefficients, from constant through leading, have valuations
(6,6,6,3,0). If s=v(r)<3/2, the leading term has uniquely least valuation:
4s<6, 4s<6+s, 4s<6+2s, and 4s<3+3s. If s>3/2, the constant term has
uniquely least valuation. Both contradict a vanishing sum. Thus

\[
 v(r)=3/2,\quad v(t)=1/2,\quad v(t^3-27)=0.
 \tag{4.3}
\]

D_t is an integral smooth elliptic model: its reduction is Y^2+Y=X^3, whose
affine derivative in Y is 1 and whose unique point at infinity is smooth.
Equation (4.2) says exactly that j(D_t)=j.

Here is why this constructs a good model for each Q_i after a finite extension.
In characteristic zero, completing the square and translating x put an elliptic
equation in short Weierstrass form. For two such equations with the same j and
nonzero cubic coefficients, equality of j gives equality of the ratios of the
cube of the linear coefficient and square of the constant coefficient. Choose
a fourth root s of the ratio of linear coefficients; its sign up to a fourth
root of unity can be chosen so that the corresponding sixth power is the ratio
of constant coefficients. The change x=s^2x', y=s^3y' identifies the equations.
At j=1728 only the fourth root is needed, and at j=0 only a sixth root is needed.
All choices lie in a finite extension. This explicitly proves the required
isomorphism to D_t and hence good reduction, without importing the general
potentially-good-reduction criterion.

### 4.1 The differential-order sign

For a Weierstrass equation with invariant differential beta, the tensor
Delta beta^12 is unchanged by a change of Weierstrass coordinates. To check
this, translations and completing-square changes preserve both the tensor and
the differential, while x=s^2x', y=s^3y' gives

\[
 \Delta=s^{12}\Delta',\qquad \beta=s^{-1}\beta'.
\]

On a good model Delta' is a unit. Therefore the order of beta in its good
Hodge lattice is

\[
 \boxed{d(\beta)=-\frac{v(\Delta)}{12}.}
 \tag{4.4}
\]

The minus sign is indispensable. A positive equation-discriminant valuation
means that this equation differential has a pole relative to the good Hodge
lattice after stable reduction.

For the three beta_i above, let d_i=d(beta_i). Then

\[
 d_0=-1,\qquad
 d_-=d_+=
 \begin{cases}-5/4&v_2(a)\ge0,\\-3/2+k/2&v_2(a)=-k<0.\end{cases}
 \tag{4.5}
\]

## 5. Integral pullback and trace on the actual Hodge lattices

### Integral curve-duality input and hypotheses

For a proper flat Gorenstein connected curve X/R, with the relevant H^0 and H^1
free and base change compatible, the needed integral duality is the perfect
pairing

\[
 H^1(X,O_X)\times H^0(X,\omega_{X/R})\longrightarrow R.
 \tag{5.1}
\]

The stable curve C_st and the good elliptic models satisfy these hypotheses:
H^0(O)=R, H^1(O) is free of the genus rank, and omega is invertible. The trace is
normalized by residues, so after passing to L the pairing is the usual sum of
local residues in a Cech representation. This is the precise prior integral
curve-duality infrastructure used in this section. It is not replaced by an
assumption that a desired differential already lies in a stable lattice.

### Lemma 5.1: morphisms to good elliptic curves extend

Let C/L have a stable model X/R, and let E/R be a smooth proper elliptic curve.
A morphism f_L:C->E_L extends to X->E after a common finite extension if needed
to split nodes.

**Proof at the model level.** Resolve each stable surface node xy=pi^n by its
explicit chain of point blow-ups; each new exceptional component is rational.
This gives a regular proper semistable model X'. A rational map X'-->E is
already defined on the generic fibre and at codimension-one points, by
properness of E. Its indeterminacy lies at finitely many closed points.

For clarity, the elimination of these base points requires only the
surface calculation for a linear system, not an unspecified stable-moduli
extension. Embed E projectively and represent the map by a linear system on
X'; remove its common divisorial fixed part. Blow up its remaining base points.
The process terminates: take two sufficiently general members with no common
component (a finite unramified extension supplies coefficients if needed).
The local intersection calculation behind surface base-point elimination is
the following: for a moving pencil with orders r,s at a base point, put
m=min(r,s). Pull both members back and cancel their common exceptional factor
mE. Their remaining intersection budget drops by m^2, not merely by an
unspecified positive amount: (pi^*D_1-mE)(pi^*D_2-mE)=D_1D_2-m^2. For the
strict transforms alone the drop is rs; the residual exceptional factor must
be included when r and s differ. Applying this calculation in the usual
principalization of the base ideal on a regular surface gives finitely many
point blow-ups and an actual morphism. This is the surface elimination-of-
indeterminacy input used here; a formal development must either provide that
input or construct the extension for these quotient maps directly. It is not
being certified by the symbolic scripts.

Every exceptional fibre over X consists of a connected union of rational
curves. Every map from such a component to the smooth elliptic special fibre
is constant. Indeed a nonconstant map P^1->E, after removing its purely
inseparable Frobenius factors, would be generically separable. Pullback of a
nonzero regular differential on E would then give a nonzero section of
Omega^1_{P^1}=O(-2), impossible. The Frobenius factorization here can be seen
on k(t): functions with derivative zero are p-th powers, and iterating removes
the finite inseparability exponent. Constants agree at the intersections, so
the entire exceptional fibre has one image point.

The image of the resulting graph in X times E is therefore proper,
quasi-finite, and birational over X. It is finite over X; its coordinate
functions are integral over those of X and belong to the common rational
function field. Since X is normal, it is X itself. This descends the morphism
to X. Normality holds at the stable nodes xy=pi^n as well as on the smooth
locus. QED.

### Lemma 5.2: integral pullback and integral trace

For the extended morphism f:X->E, there are maps

\[
 P_f:H^0(E,\omega_{E/R})\longrightarrow H^0(X,\omega_{X/R}),
\]
\[
 T_f:H^0(X,\omega_{X/R})\longrightarrow H^0(E,\omega_{E/R}),
 \tag{5.2}
\]

whose generic fibres are respectively differential pullback and the field
trace of differentials.

**Proof.** Pullback is visibly integral on the smooth locus. At a node
xy=pi^n, a target regular differential h(z)dz pulls back to an integral
multiple of dx/x=-dy/y. If z=F(x,y), its coefficient is
h(F)(xF_x-yF_y), which is regular. This verifies the map into the actual
relative dualizing sheaf also at the nodes.

For the trace, f induces an integral cohomology pullback
H^1(E,O_E)->H^1(X,O_X). Dualize it using (5.1). The resulting map is T_f in
(5.2), with no division by the degree. To identify its generic fibre,
represent the pairing by residues. At a characteristic-zero branch, choose
local parameters with z=t^m (absorbing a unit after a finite extension).
An expansion in t shows

\[
 \operatorname{Res}_z\operatorname{Tr}(\xi)
 =\sum_{t\mid z}\operatorname{Res}_t\xi.
\]

Indeed for t^n dt, the trace coefficient contributing a z^{-1}dz term occurs
exactly for n=-1. Multiplication by a pulled-back meromorphic function commutes
with the trace, so summing residues gives

\[
 \langle f^*c,\xi\rangle_X=\langle c,\operatorname{Tr}\xi\rangle_E.
\]

Perfection identifies the dualized map with the field trace. This also fixes
its normalization. QED.

### The lattice sandwich

Put

\[
 \Lambda=H^0(X,\omega_{X/R}),\qquad H_i=H^0(E_i,\omega_{E_i/R}),
\]
\[
 B=\sum_{i=0,-,+}f_i^*H_i\subset\Lambda.
\]

The explicit determinant in (2.4) proves that this is a full rank-three lattice.
Lemma 5.2 proves its inclusion in Lambda on the actual model. Equation (2.6),
proved on generic fibres and hence on these torsion-free lattices, gives

\[
 \boxed{2\Lambda\subset B\subset\Lambda.}
 \tag{5.3}
\]

Define the normalized index

\[
 \theta(a)=\frac{\operatorname{length}_R(\Lambda/B)}{e_L}.
\]

Since Lambda/B is a quotient of Lambda/2Lambda, whose length is 3e_L,

\[
 \boxed{0\le\theta(a)\le3.}
 \tag{5.4}
\]

This does not assume that character projectors are integral at 2. They need not
be; (5.3) measures exactly the possible cost of their denominator. No abstract
isogeny-degree estimate is substituted for the actual integral maps.

### General form of the mechanism

The same proof works for an actual g-dimensional stable Hodge lattice and
integral producer/trace maps whose sum of compositions is m times the identity.
If their pullbacks span a full lattice B, then
mLambda subset B subset Lambda and the normalized determinant-index cost is at
most g v(m). The special geometry here supplies three elliptic targets with
explicit good differential orders, making that general bound numerically useful.
This is not a construction of such targets for general genus-three curves.

## 6. The actual dyadic determinant bound

Choose good lattice generators mu_i with beta_i=c_i mu_i. Let ell be a generator
of det Lambda. Since the pullbacks of mu_i generate B, write their wedge as
b ell with v(b)=theta. Writing e=c_e ell, equation (2.4) becomes

\[
 4c_e=c_0c_-c_+b.
\]

Therefore

\[
 \boxed{d_C(e)=d_0+d_-+d_++\theta-2.}
 \tag{6.1}
\]

Combining (4.5), (5.4), and (1.3) gives the more informative exact-index formula

\[
 \boxed{\frac{\kappa_2(a)}{\log2}=
 \begin{cases}
 -11/2+\theta(a),&v_2(a)\ge0,\\
 -6+\theta(a),&v_2(a)<0,
 \end{cases}\quad0\le\theta(a)\le3.}
 \tag{6.2}
\]

In the second case v_2(a)=-k and d_C(e)=k-6+theta; the k is cancelled by the
EXISTING denominator term v_2(v)=k. It is not dropped. In the first case v_2(v)=0.

Thus

\[
 \boxed{
 \begin{array}{c|c}
 v_2(a)\ge0&-\tfrac{11}{2}\log2\le\kappa_2\le-\tfrac52\log2\\
 v_2(a)<0&-6\log2\le\kappa_2\le-3\log2
 \end{array}}
\]

and in particular (0.2) holds.

The result is an interval for the actual determinant correction. It does not
assert an exact stable basis, theta=0, theta=3, a value for D_2, or good
reduction of the genus-three curve. Good reduction of the three genus-one
targets was all that was needed.

### An independent complex normalization check

The same three maps also check the unsquared determinant normalization. On a
smooth complex fibre, different quotient-character subspaces are orthogonal:
an involution preserving the Hodge integral and acting by opposite signs forces
the corresponding cross pairing to vanish. For each quotient,

\[
 \|f_i^*\beta_i\|^2=2\|\beta_i\|^2,
\]

by integration over the degree-two map; the finitely many branch points have
measure zero. Taking the determinant and using the factor 4 in (2.4) yields

\[
 \boxed{\|e\|_H=2^{-1/2}
 \|\beta_0\|_H\|\beta_-\|_H\|\beta_+\|_H.}
\]

This is not an assertion about the Faltings metric on quadratic differentials
or about delta_F. It is a separate consistency check on the actual Hodge norms.

## 7. Consequences without changing the thickness target

Insert (0.2) in the already completed inequality (0.1):

\[
 h_F(C_a)\le\tfrac14D_{0,\mathrm{odd}}+C_0-\tfrac52\log2.
 \tag{7.1}
\]

Let D_2 be the full normalized stable dyadic thickness, including both node
types. It is nonnegative and is retained. Since D=D_{0,odd}+D_2 on this family,

\[
 \boxed{3h_F-(D+\delta_F)
 \le-\tfrac14D_{0,\mathrm{odd}}-D_2-\delta_F
       +3C_0-\tfrac{15}{2}\log2.}
 \tag{7.2}
\]

Thus the dyadic Hodge term is no longer an uncontrolled positive cost in this
height route. A lower bound for the actual delta invariant on this fixed family
would suffice to complete its h-form thickness test. The weaker signed estimate
suggested by (7.2) also suffices; there is no need to bound negative thickness
terms separately. No lower bound for delta is imported here merely by citing
another author's theorem. The prior Hodge collar estimate is not itself a
proof about delta.

If the h-form is eventually closed, its transport to the desired W-form must
still use the actual Noether normalization already fixed in the project. This
note does not assert a new metrized Mumford theorem or a new field term.

## 8. Hostile-audit checklist and Lean handoff

1. **Frame:** keep eta=dz/(4yw), not an untracked multiple. Replacing e by 2^s e
   shifts kappa by s log2 while also shifting the archimedean term; the height
   is unchanged, but the displayed kappa interval is not.
2. **Quotient maps:** prove the actual generic maps and differential pullback
   equalities (2.1)-(2.4). A supplied 3 by 3 matrix is insufficient.
3. **Good targets:** the explicit D_t construction proves good elliptic models
   after a finite extension. The model discriminants in Section 3 are NOT
   stable discriminants of C_a.
4. **Discriminant sign:** d(beta)=-v(Delta)/12, not plus. Both the quartic-to-cubic
   differential and the Weierstrass scaling are checked explicitly.
5. **Actual integral maps:** Lemmas 5.1 and 5.2 are the substantive next Lean
   producer. Their proof uses the genuine integral duality pairing (5.1).
   A record that simply assumes pullback/trace preserve the wanted lattices
   would leave the crucial geometric obligation open.
6. **Index:** retain theta; prove 2Lambda subset B subset Lambda. The estimate
   does not require theta's exact value, but cannot assume it vanishes.
7. **Ramification:** lengths are divided by e_L and v_L(2)=1. The bound 3 is
   independent of the stable-reduction degree. No ramification cost is omitted
   from an unnormalized statement.
8. **Parameter scope:** a in Q^times, or locally Q_2^times. The excluded value
   group possibility v(a)=-1/2 prevents an automatic extension to algebraic
   parameters in ramified fields.
9. **Remaining analytic task:** prove a bound for the actual delta_F (or the
   signed residual in (7.2)), not for an unrelated Hodge-period quantity.
10. **Verification:** exact checks cover the displayed algebra and 27,430
    primitive rational parameters. They do not certify the model-extension
    proof, duality, the actual lattice inclusions, analytic facts, or Lean.

A focused formalization should expose the maps P_i,T_i on the actual stable and
good Hodge modules, prove sum P_i T_i=2, and apply the determinant-index formula
(6.1). It should consume the last round's height estimate rather than redoing
rational compensation, odd-place models, or the Hodge collar calculation.
