# Mechanism iteration: canonical tangent separation and quadratic response

## 0. What was checked and what is new here

The live read of `ChangweiZhou/arithmetic-cohomology`, branch
`codex/parshin-branch`, returned head
`76ff1679963c3b97984497aa0b65ee3beb070bd5`.
Its integration receipt reports 9 proof modules, 54 audited declarations,
3113 focused build jobs, and only `propext`, `Quot.sound`, and
`Classical.choice`. Its scope is conditional rational-class and bilinear-pairing
deductions, not a constructed metrized relative Jacobian. This note does not rerun
that build or change the repository.

This iteration studies actual Abel–Jacobi differentials on a compact complex
curve. It derives a quantitative noncollapse mechanism directly from its Hodge
orthonormal differentials. No theorem about adelic bigness or relative Betti rank
is used in the new argument. The algebra below is not claimed to be novel in the
literature. The contribution to the current investigation is its concrete use on
the actual difference map, its explicit good-region bound, and its separation
from the distinct quadratic-response calculation.

The main conclusions for every smooth compact genus-three curve are:

1. The average orthogonal projector onto the Abel–Jacobi tangent line is `I/3`.
2. Averaged pairwise infinitesimal differences retain at least `2/3` of their
   tangent-field energy, with equality possible. This is an exact best constant
   for that averaged operator.
3. For every fixed first point P0, a set of pairs (P1,P2) of canonical probability
   at least `1/3` has squared differential singular value at least
   `(3-sqrt(5))/2` for the three-point difference map. This is a good-region
   theorem, NOT a lower bound on the entire product.
4. The quadratic evaluation operator has kernel exactly the quadrics containing
   the canonical image. In the explicit smooth hyperelliptic crossing used by the
   project, its unique small eigenvalue is `c0 |t|^2 + O(|t|^3)`, with `c0>0`.
   Thus point-motion separation and quadratic response are different phenomena.
5. The previously proposed mixed-block calculation is actually completed in
   Section 7: for every smooth hyperelliptic genus-three central curve, a natural
   transverse canonical deformation has stationary Jacobian periods to first
   order, but its two-point Abel–Jacobi difference has mixed determinant
   `-(q-p)^2/(8 u(P) u(Q))`. This is nonzero on an explicit open set. Exact
   differential variations vanish on cycles but survive as endpoint differences.

All new conclusions in this note are paper proofs, not newly Lean-checked
statements. The accompanying script checks finite algebra only.

## 1. Actual curve, actual metric, actual projectors

Let C be a compact connected Riemann surface of genus g>=2. Let

  H = H^0(C,K_C),  V = H^*,

and put the Hodge Hermitian product on H:

  (omega,eta) = (i/2) integral_C omega wedge conjugate(eta).

Equip V with the dual product. Choose a Hodge-orthonormal basis
`omega_1,...,omega_g`. The canonical probability measure is

  mu = (i/(2g)) sum_j omega_j wedge conjugate(omega_j).

This is exactly the canonical measure in the user's analytic-torsion manuscript,
Section "Canonical and Arakelov metrics". It is not the area form of the residual
Arakelov metric.

In a coordinate z, write omega_j=f_j dz, set

  f=(f_1,...,f_g)^t,  rho=sum_j |f_j|^2,  u=f/sqrt(rho).

The canonical system has no basepoint, so rho>0. For completeness, Riemann–Roch
gives h^0(K-P)=g-2+h^0(O(P))=g-1. Here h^0(O(P))=1, since a nonconstant function
with at most one simple pole would define a degree-one map to the projective
line, impossible for positive genus.

The Abel–Jacobi derivative is

  d i_P(v) = f(P) dz(v) in V.

Thus its image is the line ell_P=C u(P). Although u depends on a phase when z is
changed, the orthogonal projector

  Pi(P)=u(P)u(P)^* = f(P)f(P)^*/rho(P)

is intrinsic. Changing the Hodge-orthonormal basis conjugates all projectors by
one unitary matrix.

We use the actual Abel–Jacobi pullback norm on the tangent line:

  ||v||_AJ^2 = rho(P)|dz(v)|^2.

This is not an arbitrary per-matrix renormalization. The ambient metric is fixed
by the Hodge product, and the source is its pullback by Abel–Jacobi. Passing from
the principal theta convention to the project's doubled-theta convention scales
both sides of the differential energy comparisons by the same constant.

### Proposition 1: canonical isotropy

\[
\boxed{\int_C\Pi(P)\,d\mu(P)=\frac1g I_V.}\tag{1}
\]

Proof: in the displayed coordinates the (j,k) entry is

  (1/g)(i/2) integral_C f_j conjugate(f_k) dz wedge dbar(z)
  = delta_jk/g.

In particular, for any unit vector w in V,

\[
\int_C |\langle w,u(P)\rangle|^2d\mu(P)=1/g.\tag{2}
\]

The choice of normalization matters. Uniform estimates below are in the actual
Hodge/Abel–Jacobi metric and canonical probability measure, not in a fixed plane
coordinate metric or the residual Arakelov tangent metric.

## 2. The cancellation mechanism and its exact averaged gap

Let v be any measurable square-integrable field with v(P) in ell_P. Translation
identifies all target tangent spaces of the Jacobian with V, so this is a genuine
field of infinitesimal Abel–Jacobi point motions. It is not required to be a
holomorphic vector field on C.

Set

  N(v)=integral ||v(P)||^2 dmu(P),
  m(v)=integral v(P) dmu(P),

and

\[
\mathcal E(v)=\frac12\int_{C\times C}
 \|v(Q)-v(P)\|^2\,d\mu(P)d\mu(Q).
\]

The variance identity gives

\[
\mathcal E(v)=N(v)-\|m(v)\|^2.\tag{3}
\]

The tangent constraint improves ordinary Jensen. Since v(P)=Pi(P)v(P),

  ||m||^2 = integral <Pi(P)m,v(P)> dmu(P).

Cauchy–Schwarz and (1) give

  ||m||^2 <= (||m||/sqrt(g)) sqrt(N(v)),

hence

\[
\boxed{\|m(v)\|^2\le\frac1gN(v),\qquad
 \mathcal E(v)\ge\left(1-\frac1g\right)N(v).}\tag{4}
\]

For genus three the retained fraction is exactly 2/3.

Sharpness is checked on v(P)=Pi(P)w with w nonzero:

  m=w/g,  N=||w||^2/g,  E=(g-1)||w||^2/g^2.

Equivalently, the mean operator M from L^2 tangent-line fields to V has
MM*=I/g. Therefore the energy operator I-M*M has eigenvalue 1-1/g on the
range of M* and eigenvalue 1 on ker(M).

**Mechanism.** Pairwise differences erase a common translation in an unrestricted
ambient vector field. But an allowed vector must lie in ell_P at every P.
The tangent lines cannot all align with one ambient direction: Hodge
orthonormality forces their average projector to be I/g. The allowed common
translation component is consequently at most a 1/g fraction of the energy.

This is not a spectral-gap theorem for the scalar Laplacian on C.

## 3. A uniform good region for the actual three-point difference map

Now take g=3 and

\[
D_2:C^3\longrightarrow J^2,\quad
(P_0,P_1,P_2)\longmapsto([P_1-P_0],[P_2-P_0]).
\]

Choose local phases of u_i=u(P_i), and write
`d i(v_i)=z_i u_i`, so `|z_i|^2=||v_i||_AJ^2`. Then

\[
dD_2(z_0,z_1,z_2)
 =(z_1u_1-z_0u_0,\ z_2u_2-z_0u_0).\tag{5}
\]

Its Hermitian Gram matrix is, up to the harmless conjugate placement convention,

\[
H=\begin{pmatrix}
2&-c_1&-c_2\\
-\overline c_1&1&0\\
-\overline c_2&0&1
\end{pmatrix},\qquad
c_i=\langle u_0,u_i\rangle.
\]

Put `s=|c_1|^2+|c_2|^2`. Its eigenvalues are

\[
1,\qquad \frac{3\pm\sqrt{1+4s}}2.\tag{6}
\]

For fixed P0, Proposition 1 gives

  integral_{C^2} s(P1,P2) dmu(P1)dmu(P2)=2/3.

Markov's inequality therefore gives

\[
(\mu\otimes\mu)\{s\le1\}\ge1/3.\tag{7}
\]

On this set,

\[
\boxed{
\frac{3-\sqrt5}{2}\sum_{i=0}^2\|v_i\|_{AJ}^2
\le\|dD_2(v_0,v_1,v_2)\|^2
\le\frac{3+\sqrt5}{2}\sum_{i=0}^2\|v_i\|_{AJ}^2.
}\tag{8}
\]

Thus at least one third of the pairs work for every chosen P0 and every smooth
compact genus-three C. No special automorphism, elliptic factor, compact moduli
region, or generic-rank hypothesis occurs in this proof.

The strict set s<1 is open and also has measure at least 1/3, by applying Markov
to s>=1. The global good set consequently intersects every Zariski-dense open
subset of the fixed fibre C^3: proper analytic subvarieties have canonical product
measure zero. This does not identify a relative good locus over moduli.

### Why this does not contradict the diagonal failure

At P0=P1=P2 all tangent lines agree. After adjusting phases, c1=c2=1, s=2, and
the eigenvalues are 0,1,3. The common displacement is killed. The theorem selects
well-separated tangent directions; it does not claim that every triple works.

### What this measures, and what it does not

Equation (8) measures moving points on a fixed curve. It does not estimate tangent
directions of the parameter space of curves, give a uniform radius for a good
coordinate chart, choose arithmetic points with bounded complexity, or define
endomorphisms of J. It is already a concrete quantitative replacement for one
role of the split elliptic directions, not a replacement for every part of their
algebraic structure.

## 4. Optional finite realization of the averaged mechanism

For completeness, (1) also gives an exact finite weighted realization.
The projectors Pi(P) form a compact subset of the real affine space of trace-one
Hermitian g-by-g matrices, of dimension g^2-1. Its convex hull is compact, and
I/g belongs to it by (1). There are consequently at most g^2 actual points Pi
and weights wi>=0, sum wi=1, such that

  sum_i wi Pi(Pi)=I/g.

The finite-support bound can be proved directly: if a convex combination has
more than g^2 entries, its entries are affinely dependent. Move its coefficients
along a nonzero affine dependence until one coefficient becomes zero, retaining
nonnegativity and the same matrix. Repeat. Compactness passes from approximating
finite combinations to an exact one of bounded length.

For vi in ell_Pi, the same proof as Section 2 gives

\[
\sum_{i<j}w_iw_j\|v_i-v_j\|^2
 \ge(1-1/g)\sum_iw_i\|v_i\|^2.\tag{9}
\]

For genus three this uses at most nine actual points and has exact constant 2/3.
The weights are real. This is a finite Hermitian-energy statement; they have not
been represented as integral polarizations or algebraic correspondences.
The three-point result (8) avoids introducing these weights and is the more
immediate formalization target.

## 5. Quadratic evaluation detects something the first moment cannot

A successful first-moment mechanism should not be confused with detection of
changes in the curve. Here is a concrete next diagnostic, using actual canonical
products rather than a new abstract height.

Give K_C the quotient metric induced by its canonical evaluation:
for omega=f dz, set |omega|_B^2=|f|^2/rho. Give K_C^2 the tensor square metric,
and use canonical probability measure mu. Define multiplication

  T_C: Sym^2 H -> L^2(C,K_C^2; |.|_B^2,mu).

Sym^2 H carries the Hilbert norm inherited from the symmetric tensor subspace.
Its adjoint square S_C=T_C^*T_C is a positive semidefinite operator. In orthonormal
coordinates its quadratic form is

\[
\langle S_C q,q\rangle
  =\int_C|q(u(P))|^2d\mu(P).\tag{10}
\]

The kernel is exactly

\[
\boxed{\ker S_C=\ker\bigl(\operatorname{Sym}^2H^0(K_C)
                      \longrightarrow H^0(2K_C)\bigr).}\tag{11}
\]

Proof: the integrand is nonnegative and continuous and mu has positive density.
Its integral vanishes precisely when the canonical product section vanishes
everywhere. The pointwise Bergman normalization never changes that vanishing.

For a canonical plane quartic, no nonzero quadratic polynomial vanishes on the
image, since its irreducible homogeneous ideal is generated in degree four.
Thus S_C has rank six.

For a hyperelliptic genus-three curve, the canonical image is the conic
[1:x:x^2]. The products span 1,x,x^2,x^3,x^4 and have precisely the relation
q0=XZ-Y^2. Thus S_C has rank five. This also follows by evaluating at any five
appropriate distinct canonical points.

This is an operator-level distinction: the first covariance is always I/3,
whereas the quadratic covariance has a one-dimensional kernel at the
hyperelliptic locus. More sampling of the same quadratic products cannot remove
an identically vanishing product relation.

## 6. A computed transverse response in the project's actual family

Use the weighted canonical family already studied in the project:

\[
U^2=X^4+Z^4,\qquad XZ-Y^2=tU,
\quad\deg X=\deg Y=\deg Z=1,\quad\deg U=2.\tag{12}
\]

Its central fibre is smooth hyperelliptic of genus three. On X=1, eliminating Z
at t=0 gives U^2=1+Y^8, which is smooth in characteristic zero, with the analogous
chart handling infinity. The monic-tower construction supplies a proper flat
family. Openness of smoothness and properness therefore give a smooth family
for all sufficiently small complex t.

Use the established identification K_C=O_C(1). In Sym^2 H_t let

  q_raw,t = sym(X tensor Z)-Y tensor Y,

where sym=(tensor+swapped tensor)/2, so multiplication sends q_raw,t to tU.
Normalize it in the actual Hodge-induced norm:

  q_t=q_raw,t/||q_raw,t||,  sigma_t=U/||q_raw,t||.

Then exactly

\[
T_t q_t=t\sigma_t.\tag{13}
\]

All these objects vary smoothly in a local smooth trivialization of this compact
smooth family. At t=0 the hyperelliptic involution acts by -1 on H^0(K), hence by
+1 on its quadratic products. It acts by -1 on the extra bicanonical section U.
The canonical metric and measure are involution-invariant. Therefore

\[
\sigma_0\perp\operatorname{im}T_0,\qquad
c_0:=\|\sigma_0\|_{L^2,B}^2>0.\tag{14}
\]

Choose a smooth orthonormal complement to q_t in Sym^2 H_t. In that basis,

\[
S_t=\begin{pmatrix}
 |t|^2(c_0+O(|t|)) & O(|t|^2)\\
 O(|t|^2) & D_0+O(|t|)
\end{pmatrix},\qquad D_0>0.\tag{15}
\]

The off-diagonal order uses (14): it is t times an inner product which vanishes
at zero and is O(|t|). The Schur-complement correction to the scalar block is
therefore O(|t|^4). Consequently the single small eigenvalue satisfies

\[
\boxed{\lambda_{\min}(S_t)=c_0|t|^2+O(|t|^3),\qquad c_0>0.}\tag{16}
\]

The other five eigenvalues remain bounded away from zero near t=0. The coefficient
c0 is explicitly a norm of the anti-invariant section U, not an unspecified sign.
It has not been numerically evaluated and is not claimed uniform over other
central hyperelliptic curves.

This calculation does not identify S_t with a full relative Betti derivative or
period-map curvature. It isolates the exact quadratic channel whose response
changes in this actual family.

## 7. The mixed block can be computed now: periods vanish, endpoints survive

The preceding diagnostics suggest a specific question: can a deformation be
invisible in periods while remaining visible in the curve's Abel–Jacobi image?
The answer is yes, with an explicit determinant. This calculation works at every
smooth hyperelliptic genus-three curve, not only the earlier symmetric family.

### 7.1 An actual transverse family at an arbitrary hyperelliptic central curve

Write a smooth hyperelliptic genus-three curve as

  w^2=f_8(r,s),

with f_8 a square-free homogeneous binary octic. Its canonical image is the conic
X=r^2, Y=rs, Z=s^2. Every binary monomial of degree eight is the restriction of a
quartic in X,Y,Z: use X^a Z^b for an even exponent and X^a Y Z^b for an odd one.
Choose such a quartic F_4, so F_4(r^2,rs,s^2)=f_8(r,s).

The actual family is

\[
C_t:\quad XZ-Y^2=tU,\qquad U^2=F_4(X,Y,Z)
       \quad\text{in }\mathbf P(1,1,1,2).\tag{17}
\]

It is smooth over a small complex disc around zero. Indeed the central
hyperelliptic curve is smooth, the weighted ambient singular point is not on the
complete intersection, and the Jacobian criterion gives smoothness along the
central fibre. Properness permits shrinking the base to obtain a smooth family.
The genus remains three.

The canonical sheaf is O(1). One may verify this without treating it as a
numerical Hilbert-function assertion: on X and Z charts the two equations have
transition determinants z^{-2} and z^{-4}, while the three-variable volume form
has transition z^{-5}; the residue generator therefore changes by z, exactly
as O(1). These charts cover after shrinking the disc. The degree-one canonical
sections are X,Y,Z.

### 7.2 First-order residue calculation

On X=1 use y=Y/X, z=Z/X, u=U/X^2, and F(y,z)=F_4(1,y,z). Then

  z-y^2-tu=0,  u^2-F(y,z)=0.

A canonical residue generator and its basis are

\[
\eta_t=\frac{dy}{2u-tF_z(y,z)},\qquad
\boldsymbol\omega_t=(\eta_t,y\eta_t,z\eta_t).\tag{18}
\]

Take a point away from the branch locus and infinity and transport it with y
fixed. At t=0, differentiating the two equations gives

\[
\dot z=u_0,\qquad \dot u=\frac12F_z(y,y^2).
\]

Therefore

\[
\frac{d}{dt}(2u-tF_z)\bigg|_0=0,
\quad
\boxed{\dot{\boldsymbol\omega}_0=(0,0,\tfrac12dy).}\tag{19}
\]

Crucially, F has disappeared from the first variation. The same computation
applies to every square-free central binary octic.

Represent a homology basis by cycles avoiding the finite branch set and
infinity, and transport it by the local y-preserving trivializations. On this
complement, the variation (19) is exact. Its integrals over closed cycles are
zero. Thus all periods of this moving canonical basis have zero first derivative.
The period lattice and normalized period matrix are consequently stationary to
first order. This does not assert that the Jacobian family is constant beyond
first order.

### 7.3 Endpoint differences detect the missing direction

For two points with central y-coordinates p and q, define locally the lifted
Abel–Jacobi difference

  A_t(P,Q)=integral_P^Q boldomega_t.

Because the first variation of the period lattice is zero, differentiation in
these coordinates agrees, to first order, with a marked flat/Betti trivialization.
There is no missing first-order period-lattice term. Equation (19) yields

\[
\partial_t A_t(P,Q)\big|_0
   =(0,0,\tfrac12(q-p)).\tag{20}
\]

The point-motion columns at t=0 are

\[
\partial_p A_0=-\frac{1}{2u(P)}(1,p,p^2),\qquad
\partial_q A_0= \frac{1}{2u(Q)}(1,q,q^2).
\]

Hence the actual mixed derivative, in columns (p,q,t), is

\[
M(P,Q)=
\begin{pmatrix}
 -1/(2u(P))&1/(2u(Q))&0\\
 -p/(2u(P))&q/(2u(Q))&0\\
 -p^2/(2u(P))&q^2/(2u(Q))&(q-p)/2
\end{pmatrix}.
\]

Direct expansion gives

\[
\boxed{\det M(P,Q)=-\frac{(q-p)^2}{8u(P)u(Q)}.}\tag{21}
\]

It is nonzero whenever p and q are distinct and both points are unramified and
finite in this chart. Such pairs form a nonempty open set on every central curve.
Changing to a Hodge-orthonormal frame multiplies M by an invertible matrix and
cannot alter the rank conclusion.

After first-order identification of the Jacobian with its marked real torus,
this complex nonzero determinant gives real rank six for the corresponding
mixed Betti differential. This is a calculation on this one-parameter family;
it does not claim the same rank count for the entire six-dimensional moduli
space with only two marked points.

### 7.4 The mechanism in one equation

\[
\boxed{
\int_\gamma dF=0\quad(\gamma\text{ closed}),\qquad
\int_P^Q dF=F(Q)-F(P).
}
\]

A period-invisible exact variation is not necessarily invisible in Abel–Jacobi
endpoint differences. In this family its endpoint signal points outside the
span of the two point-motion tangent columns, as certified by (21). Translation
ambiguity cancels in the difference, while reparametrizing P and Q only adds
combinations of the first two columns; neither removes the detected component.

This is the concrete mechanism replacing a blanket requirement to split the
Jacobian into elliptic factors. The calculation uses the Abel–Jacobi image itself,
not just the ambient Jacobian's periods. It is consistent with the quadratic
product operator having a kernel at t=0: that operator measures the period channel,
whereas (20) retains endpoint information.

## 8. What to do next

The next research test should compute the kernel of the full mixed differential
for a marked genus-three deformation, separating the point-motion columns from
the parameter columns. In particular, use the same residual after quotienting by
point motions as in (21). The outputs should be explicit deformation signals,
not a hypothesis named "nondegenerate". At a hyperelliptic central curve, the
one period-invisible direction has now been computed and detected on the slice
(17); it should not be reopened as an unspecified obstruction.

For the present formalization, two short chains are available:

  actual Hodge orthonormal forms
    -> canonical projector integral (1)
    -> fixed-anchor overlap expectation
    -> good-region statement (7)
    -> 3-by-3 spectrum (6)
    -> actual difference-map inequality (8),

and

  actual weighted canonical family (17)
    -> residue formula (18)
    -> exact first variation (19)
    -> stationary periods and endpoint signal (20)
    -> mixed determinant (21).

The latter requires differentiating actual relative Abel–Jacobi integrals in a
marked local trivialization; a conditional determinant theorem alone would not
realize that geometry. Neither chain needs the old bilinear-class expansion to
be reimplemented.

## 9. Verification and source boundary

Primary project sources inspected:

- Live commit 76ff1679963c3b97984497aa0b65ee3beb070bd5 and
  docs/Integration/ABEL_JACOBI_YUAN_DGH_2026-10-10.json.
- ABEL_JACOBI_YUAN_DGH_BRIDGE.md, especially the actual multipoint map and
  Poincare–Deligne normalization.
- analytic_torsion_arakelov_twisted_2026_polished(1).tex, lines 123–155:
  Hodge scalar product, canonical probability measure, and its explicit
  distinction from the residual Arakelov metric.
- The earlier weighted canonical presentation (12); this note repeats the
  central smoothness and product relation needed for the response calculation.

The new proofs are in Sections 1–7. No external bigness theorem is a load-bearing
step in them. The finite-moment and convex arguments are elementary consequences
of the displayed integrals; no claim of literature novelty is made.

The script check.py passed 39 exact tests: the three-point characteristic
polynomial, coincident/orthogonal tangent tests, an exact isotropic finite model,
variance and moment identities, six fixed-anchor tests, the canonical conic's
quadratic kernel, the soft-mode block order, and the actual mixed determinant (21). The finite model is not a
numerical computation of points or periods on a Riemann surface. These tests do
not verify the analytic integrals, the actual smooth-family norm variation, or
Lean. No repository modification was made.


## Lean implementation checkpoint (2026-10-10)

Package: `RequestProject.Parshin.TangentSeparation`. This checkpoint formalizes mathematical consequences of the supplied note; it does not certify the actual-curve conclusions in Sections 1–7 as an end-to-end geometric argument.

- `GoodRegion`: actual probability-measure Markov inequality and measurable complement prove probability at least 1/3 for the strict overlap region, and hence for the closed region, from an integrable nonnegative overlap function with expectation 2/3. The canonical product measure and its expectation are not constructed.
- `Gram`: the arrowhead determinant polynomial, its quadratic roots, positivity of (3-sqrt(5))/2, and good-region root bounds are kernel theorems. No eigenbasis is assumed or supplied.
- `GramEnergy`: exact completed-square identities prove the complex Hermitian quadratic-form bounds on normSq(c1)+normSq(c2) <= 1. The difference energy is identified with this form for actual unit vectors in a complex Hilbert space. Relating those vectors to evaluations of Hodge-orthonormal differentials remains open.
- `FiniteGap`: actual finite weighted vectors and self-adjoint tangent projectors yield the mean-energy bound from isotropy. The exact finite weighted variance identity is proved. The retained fraction 2/3 and its scalar equality check follow. This is the finite mechanism, not a constructed Bochner L2 tangent-field mean operator or the existence of nine actual curve points.
- `ConicKernel`: actual coefficient substitution on [1:x:x²] has precisely the one-parameter kernel XZ-Y². This is a polynomial calculation, not an identification of global canonical sections or a proof that a plane quartic has no quadratic relation.
- `QuadraticResponse`: for an actual bounded operator on complete Hilbert spaces, the adjoint square has exactly its kernel. The exact norm response to Tq=t sigma is proved, as are invariant/anti-invariant orthogonality and positivity of the nonzero-section norm coefficient. The geometric multiplication operator, its family variation and the eigenvalue asymptotic c0|t|²+O(|t|³) are not constructed.
- `MixedBlock`: the explicit three-column matrix has determinant -(q-p)²/(8uP uQ), nonzero under the named coordinate conditions; invertible frame changes preserve nonvanishing. The scalar first-order residue cancellation and endpoint coefficient 1/2 are proved. They are not differentiation theorems for actual relative Abel–Jacobi integrals, stationary periods or a geometric Betti-rank theorem.

Remaining geometric obligations are canonical measure/isotropy, canonical no-basepoint and evaluation interfaces, actual family canonical sheaf and smoothness, geometric multiplication and L2 integration, variation of periods and endpoint integrals, and the identification of the computed mixed block with a relative differential. No bigness, arithmetic tuple-height producer, thickness bound or elliptic-quotient replacement is asserted.

The exhaustive audit recursively checks every new proof-module declaration and permits only propext, Classical.choice and Quot.sound. Focused verification is recorded separately; no full repository build is claimed.

Validation: 3,116 focused Lake jobs passed. Seven proof modules and all 47 declarations (including generated declarations) passed the recursive standard-axiom audit. The source note's external script was not supplied or rerun; these results are Lean kernel checks.
