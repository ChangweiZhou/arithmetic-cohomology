# Abel–Jacobi, Poincare pairings, and the three-elliptic-quotient construction

Project date: 10 October 2026.

## Outcome and proof status

The requested geometric correspondence is an exact metrized identity, not merely a similarity of strategy. The principal references are Yuan, Theorems 2.8–2.10 and 4.5, and Dimitrov–Gao–Habegger (DGH), Section 6.1. The three-elliptic-quotient polarization identity is a special factorization of a quadratic pairing available on every relative Jacobian.

This note reconstructs the coefficient-level deductions, the zero-sum multipoint formula, the Ciani specialization, and the basepoint-change calculation. It does not claim novelty for these classical consequences, reconstruct the foundations of admissible metrics, or constitute a Lean verification. Its foundational geometric inputs are explicitly stated below. No repository files were changed.

The previous note `YUAN_DGH_THICKNESS_AUDIT.md` examined a different proposed implication. Its Picard tests are not used here and are not an obstruction to the identities established here.

## 1. Conventions and foundational inputs

Let k be a field or Z. Let S be quasi-projective, flat, normal and integral over k, and let pi:X -> S be a smooth projective family of geometrically connected curves of genus g >= 2. Set J=Pic^0(X/S).

Use additive notation for tensor product in the group of integrable adelic Q-line bundles. Write

- W = the canonically admissibly metrized relative dualizing line bundle;
- Delta = O(diagonal)_a on X x_S X;
- N = <W,W>_pi on S.

The symbol W in this note denotes a line bundle, not a numerical self-intersection.

Use Yuan's symmetric, rigidified line bundle Theta on J: its restriction to a geometric fibre is algebraically equivalent to **twice** a principal theta divisor. Its canonical adelic metric satisfies [n]^*Theta = n^2 Theta. Consequently h_Theta is twice the conventional principal-polarization Neron–Tate height. All coefficients below use this convention.

The actual construction of the canonical admissible extensions and their compatibility with base change is [Y, Theorem 2.3]. The two foundational identities used in the deductions are:

1. Admissible adjunction for a section sigma of a smooth relative curve q:Y -> T:

   <O(sigma)_a,L>_q = sigma^*L,
   <O(sigma)_a,O(sigma)_a>_q = -sigma^*omega_a.

2. If D is a relatively degree-zero admissible line bundle and u_D:T -> Pic^0(Y/T) its classifying section, then

   -<D,D>_q = u_D^*Theta.

These are [Y, Proposition 2.7 and Theorem 2.8(2)]. The second is the metrized Poincare–Deligne/autoduality comparison. It is an equality of adelic Q-line-bundle classes, not an equality only of generic-fibre degrees or one obtained by discarding a base term.

For clarity about the foundational boundary: representing the universal degree-zero class, identifying its self-pairing with the rigidified Poincare line, and matching canonical metrics are geometric results used here. The polynomial checks do not prove those constructions.

## 2. The general Abel–Jacobi pullback, derived from the universal divisor

Let alpha be a relative line bundle of degree d with an admissible extension. The morphism

  i_alpha:X -> J,  x |-> [d x - alpha]

exists without a degree-one basepoint.

Regard p1:X x_S X -> X as a relative curve, with its diagonal section. The line bundle

  D = d Delta - p2^*alpha

has relative degree zero and classifying section i_alpha. Bilinearity and adjunction give

  <D,D>_{p1}
    = -d^2 W - 2d alpha + pi^*<alpha,alpha>_pi.

The Poincare–Deligne identity therefore gives

\[
\boxed{i_\alpha^*\bar\Theta
=d^2\bar\omega_a+2d\bar\alpha
-\pi^*\langle\bar\alpha,\bar\alpha\rangle_\pi.}
\tag{2.1}
\]

This reconstructs [Y, Theorem 2.9(1)] from the two stated inputs.

The formula is independent of shifting the chosen extension alpha by pi^*B: the change 2d pi^*B in the middle term is canceled by the change pi^*(2dB) in the pairing term.

Put A=i_alpha^*Theta, B=<alpha,alpha>, C=<W,alpha>, and N=<W,W>. Since deg(A)=2g d^2, the projection formula yields

\[
\langle A,A\rangle_\pi
=d^4N+4d^3C-4(g-1)d^2B.\tag{2.2}
\]

Let eta=(2g-2)alpha-d omega, of degree zero, and let r_alpha:S -> J be its section. Applying the degree-zero identity to eta gives

  (2g-2)^2 B - 2(2g-2)d C + d^2 N = -r_alpha^*Theta.

Consequently

\[
\boxed{(g-1)\langle A,A\rangle_\pi
=g d^4N+d^2r_\alpha^*\Theta.}\tag{2.3}
\]

This is an exact decomposition with a nonnegative canonical-height term upon evaluation; it is not an unspecified error term. For g=3 and d=1:

\[
\langle i_\alpha^*\Theta,i_\alpha^*\Theta\rangle_\pi
=\frac32N+\frac12r_\alpha^*\Theta,
\qquad r_\alpha=[4\alpha-\omega].\tag{2.4}
\]

## 3. A basepoint-free quadratic pairing on arbitrary fibre powers

Let T=X_S^r with projections p_i, and let q:X x_S T -> T. Write sigma_i for its tautological sections. Put

  W_i=p_i^*W,
  Delta_ij=(p_i,p_j)^*Delta  (i<j).

For an integer vector n=(n_1,...,n_r) with sum n_i=0, the divisor class

  D_n=sum_i n_i O(sigma_i)_a

has relative degree zero. Its classifying morphism is

  Phi_n:T -> J,  (P_1,...,P_r) |-> [sum_i n_i P_i].

Expanding its Deligne square gives

\[
\boxed{\Phi_n^*\Theta
=\sum_i n_i^2W_i-2\sum_{i<j}n_i n_j\Delta_{ij}.}\tag{3.1}
\]

Proof: the diagonal pairing is <O(sigma_i),O(sigma_i)>=-W_i; the mixed pairing is <O(sigma_i),O(sigma_j)>=Delta_ij. Negate the resulting square using the degree-zero identity. This remains an identity of line bundles when points coincide: their restrictions are interpreted through adjunction, not through evaluating a divergent logarithm of a vanishing section.

Define the normalized polarized pairing

\[
B(n,m)=-\langle D_n,D_m\rangle_q
=\sum_i n_i m_iW_i
-\sum_{i<j}(n_i m_j+n_jm_i)\Delta_{ij}.\tag{3.2}
\]

Then

  Phi_{n+m}^*Theta - Phi_n^*Theta - Phi_m^*Theta = 2B(n,m).

Thus the general object is a full Poincare quadratic form; there is no requirement that the Jacobian split into one-dimensional factors. Evaluating it over a global field gives the corresponding Neron–Tate quadratic and bilinear forms with the above double-theta convention. This does not assert positivity of each individual local Green-function summand.

If D'_a=sum_b T_ab D_b for a fixed integer matrix T, the matrix of polarized pairings transforms by

\[
\boxed{G'=TGT^{\mathsf t}.}\tag{3.3}
\]

Keeping the off-diagonal entries is essential.

### Three-point/basepoint-change test

For (P0,P1,P2), put u=[P1-P0] and v=[P2-P0]. Let

  L_ij = W_i+W_j+2Delta_ij.

Then

  B(u,v)=W_0+Delta_01+Delta_02-Delta_12.

Changing the basepoint from P0 to P1 sends

  (u,v) -> (-u,v-u),
  T = [[-1,0],[-1,1]] in GL_2(Z).

The second diagonal of TGT^t is

  L_02+L_01-2B(u,v)=L_12.

This gives an actual basepoint-change identity in the general Jacobian. It is not a claim that a change of basepoint is the same geometric operation as switching elliptic quotient diagrams.

## 4. Recovering the Ciani polarization decomposition

Use the actual Ciani quotient data retained in the project's `Absorption/Isogeny` input: degree-two quotients f_i:X -> E_i, pullbacks P_i=f_i^*:E_i -> J, and norms N_i:J -> E_i. They are adjoint for the principal polarizations and satisfy

  sum_i P_i N_i=[2]_J.

For the Klein-four action, this follows from P_i N_i=1+iota_i and sum_{g in G}g^*=0 on J because the full quotient has genus zero. This is a Jacobian-homomorphism identity, not merely a differential identity.

Let Theta_i and Theta_J all use the double-theta convention. A homomorphism N_i pulls back the polarization to the self-adjoint endomorphism P_i N_i. Summing therefore gives

\[
\boxed{\sum_iN_i^*\Theta_i=2\Theta_J.}\tag{4.1}
\]

Here equality is in the rigidified canonically metrized Q-Picard group. To justify the usual polarization-to-line step, the difference has zero polarization, is symmetric and rigidified, and hence is a relative degree-zero 2-torsion line; rationalizing kills it. The canonical metric respects this torsion identification. For families, rigidification removes a possible pullback from the base.

Pull (4.1) back along any Phi_n:

\[
\boxed{\sum_i(N_i\circ\Phi_n)^*\Theta_i
=2\Phi_n^*\Theta_J
=2\left(\sum_jn_j^2W_j-2\sum_{j<k}n_jn_k\Delta_{jk}\right).}\tag{4.2}
\]

After evaluation,

  sum_i h_{Theta_i}(N_i z)=2h_{Theta_J}(z).

The same identity holds for the polarized bilinear forms. The Ciani construction supplies a factorization of the general quadratic object into three elliptic channels. The object on the right of (4.2) exists with its canonical metric for every curve, regardless of whether that factorization exists.

In this precise sense the generalization is already available. It is the replacement of a special diagonal factorization by the full intrinsic pairing, not a construction of elliptic factors in a general Jacobian. These canonical-height identities are not an identification of arbitrary Faltings heights with a sum of elliptic Faltings heights.

## 5. The direct DGH correspondence

The basepoint-free difference map is

  j:X x_S X -> J, (x,y) |-> [y-x].

Putting n=(-1,1) in (3.1) gives

\[
\boxed{L:=j^*\Theta=2\Delta+W_1+W_2.}\tag{5.1}
\]

It has degree 2g along either curve fibre. On the diagonal it restricts to zero:

  2(-W)+W+W=0,

as required because j maps the diagonal to the rigidified zero section.

The Faltings–Zhang morphism used by DGH is

  D_m:X_S^{m+1} -> J_S^m,
  (P0,...,Pm) |-> ([P1-P0],...,[Pm-P0]).

For Theta^(m)=sum_i pr_i^*Theta, (5.1) yields

\[
\boxed{D_m^*\Theta^{(m)}
=mW_0+\sum_{i=1}^mW_i+2\sum_{i=1}^m\Delta_{0i}.}\tag{5.2}
\]

This is the pullback line of the actual DGH morphism, with no choice of a global rational point or degree-one class. DGH constructs it in Section 6.1. Yuan Section 4.2 explicitly identifies his corresponding difference-map example with the one used by DGH.

### Its relative self-pairing, reconstructed

Let q=p1:X x_S X -> X. Admissible adjunction and the projection formula give

  <W1,W1>_q=0,
  <W2,W2>_q=pi^*N,
  <W1,W2>_q=(2g-2)W,
  <W1,Delta>_q=<W2,Delta>_q=W,
  <Delta,Delta>_q=-W.

Expanding L=W1+W2+2Delta gives

\[
\boxed{\langle L,L\rangle_q=4gW+\pi^*N.}\tag{5.3}
\]

In genus three:

\[
\boxed{\langle L,L\rangle_q=12W+\pi^*N.}\tag{5.4}
\]

This is the explicit link between the difference map and the project's canonical/admissible Deligne-pairing data. There are no elliptic-quotient assumptions in its proof.

## 6. Canonical Abel–Jacobi and universal translations

The morphism

  kappa:X -> J, x |-> [(2g-2)x-omega]

is defined without choosing a basepoint. Taking alpha=omega and d=2g-2 in (2.1)–(2.3) gives

\[
\kappa^*\Theta=4g(g-1)W-\pi^*N,\qquad
\langle\kappa^*\Theta,\kappa^*\Theta\rangle_\pi
=16g(g-1)^3N.\tag{6.1}
\]

For g=3 this is

\[
\boxed{\kappa(x)=[4x-\omega],\quad
\kappa^*\Theta=24W-\pi^*N,\quad
\langle\kappa^*\Theta,\kappa^*\Theta\rangle_\pi=384N.}\tag{6.2}
\]

The fibre degree is 96. This agrees with multiplying the degree-6 pullback of double theta along an ordinary Abel–Jacobi map by 4^2.

Now consider all translations at once:

  a:J x_S X -> J, (y,x) |-> y+kappa(x),
  q:J x_S X -> J,
  M=a^*Theta.

Locally where a universal degree-zero line Q is represented on X_J, write alpha=omega-Q and d=2g-2. The canonical mismatch in (2.3) is -dQ, whose classifying morphism on J is [-d]. Since [-d]^*Theta=d^2Theta, formula (2.3) gives

\[
\boxed{\langle M,M\rangle_q
=16(g-1)^3\Theta+16g(g-1)^3\pi_J^*N.}\tag{6.3}
\]

The morphism a itself is global. The local calculation descends by the base-change compatibility of the Poincare and Deligne constructions; it does not depend on a chosen representing universal line.

In genus three:

\[
\boxed{\langle M,M\rangle_q=128\Theta+384\pi_J^*N.}\tag{6.4}
\]

Thus translating an Abel–Jacobi image has an exact universal pairing law. This is Yuan Theorem 2.10(3), reconstructed from the general formula rather than conjectured as a new correspondence.

## 7. There is also a genuine positivity theorem

The identities above require no maximal-variation hypothesis. Positivity statements must retain their hypotheses.

The constructed Theta is nef. Hence all its displayed pullbacks are nef. Yuan's deeper Theorems 3.1–3.2 establish that W and N are nef and big for maximal-variation families, in the stated adelic framework. Consequently (5.3) and (6.3) are not only identities: they are the input to Yuan's Theorem 4.5(2)(3), proving potential bigness for the difference-map line and the universal-translation line.

The elementary part of the fibre-power argument can be seen as follows. Let q:Y -> B be the relevant relative curve, let L be its nef pullback line of positive fibre degree e, and set K=<L,L>_q. Suppose K is nef and big. On the m-fold fibre power over B put L_m=sum_i p_i^*L. If b is the dimension used for intersections on B and m>=b, the expansion of L_m^{b+m} contains the positive term

  (p_1^*L)^2 ... (p_b^*L)^2 (p_{b+1}^*L)...(p_m^*L)
  = e^{m-b} K^b > 0.

All other terms are nonnegative. This proves bigness of L_m in the corresponding setting. For the difference map in genus three, e=6 and K=12W+pi^*N.

The existence/positivity theorem for N itself is an identified literature input, not proved by this binomial calculation. DGH's Betti nondegeneracy is likewise a substantive theorem with its own hypotheses; it is not inferred merely from writing down D_m.

## 8. Precise project conclusion and next implementation

At the requested geometric and canonical-height level, the extension is available:

  special elliptic-factor polarization identity
  -> intrinsic Poincare–Deligne quadratic form
  -> Abel–Jacobi/difference-map pullback
  -> relative self-pairing and, under variation, potential bigness.

The difference is that the general expression retains cross-pairings instead of diagonalizing into three elliptic factors. There is no requirement to construct those factors to define or use (3.1), (5.3), or (6.3).

A minimal implementation should target the actual line bundle j^*Theta on X x_S X and prove (5.1) and (5.3), consuming the actual degree-zero Poincare–Deligne identification and admissible adjunction. The zero-sum formula (3.1) can then produce the DGH pullback (5.2) and all integer-coordinate-change identities. Merely storing (5.3) as a field of a structure would not implement its geometric proof.

The source-level universal formulas should be recorded as existing Yuan results, not as a new mathematical discovery. The contribution of this iteration is the explicit, normalized connection to the project's Ciani morphisms and a reconstruction of the calculations needed for reuse.

## Sources and verification

[Y] Xinyi Yuan, *Arithmetic bigness and a uniform Bogomolov-type result*, arXiv:2108.05625v4 (30 April 2024), Definition 2.4, Proposition 2.7, Theorems 2.8–2.10, 3.1–3.2 and 4.5. The formulas were checked against the rendered PDF pages 35 and 37, not only extracted text. The published paper is Annals of Mathematics 203 (2026), 15–119; theorem numbers here refer to the inspected arXiv version.
https://arxiv.org/pdf/2108.05625v4

[DGH] Vesselin Dimitrov, Ziyang Gao and Philipp Habegger, *Uniformity in Mordell–Lang for curves*, Annals of Mathematics 194 (2021), 237–298; arXiv:2001.10276, Section 6.1 (equations (6.3)–(6.5)) and Theorem 1.6.
https://arxiv.org/pdf/2001.10276

[P] Project source inspected live: `docs/Parshin/ELLIPTIC_QUOTIENT_ABSORPTION.md` on `codex/parshin-branch`, blob `02e00e288ebcc2ed12c845a17fbbfafffc847783`; and the attached `CIANI_FULL_PARAMETER_THICKNESS.md`, sections on the actual quotient diagrams. Only the polarization/norm input is used in this note.

The companion script checks 28 symbolic identities and coefficient specializations. It does not verify quotient schemes, Picard representability, adelic metrics, autoduality, bigness, or Lean elaboration.


## Repository formalization appendix

The note above is preserved as source material. The package
`RequestProject.Parshin.AbelJacobiYuanDGH` formalizes its deductions in rational
class modules with bilinear pairings. It does not construct the actual group of
integrable adelic Q-line bundles, a relative Jacobian, its admissible Poincare
metric or the actual geometric morphisms. Instantiating the package in those
objects is an outstanding foundation-level obligation. No new axioms are added.

The distinction between an input and a derived result is enforced as follows:

- `Pairing.lean` accepts a genuine bilinear linear-map object, derives square and
  finite-sum expansions, proves the degree-zero condition and applies the
  separately supplied Poincare comparison only to degree-zero classes.
- `AbelPullback.lean` derives (2.1) from diagonal adjunction, the mixed pairing,
  the pullback of the base pairing and Poincare comparison. It derives (2.2)
  from the pairing's bilinearity and projection evaluations, and (2.3) from the
  mismatch's degree-zero comparison. The genus-three degree-one decomposition
  and extension-shift cancellation are checked in the same class module.
- `Multipoint.lean` derives the unordered-pair formulas (3.1) and (3.2) from the
  full double sum, retaining every off-diagonal term. It proves polarization
  on the degree-zero locus. Rational coefficients specialize to integer vectors.
- `CoordinateChange.lean` proves the general class-valued Gram transformation
  entry by entry. For a Q-valued pairing it proves the literal matrix equality
  `G' = T * G * T.transpose`. It also proves the three-point cross-pairing,
  the basepoint divisor changes, the second diagonal change and det(T)=-1.
- `DifferenceMap.lean` derives (5.1) from the section-divisor self and mixed
  pairings plus Poincare comparison. It derives (5.3) by expanding the bilinear
  square from the six adjunction/projection evaluations; the result is not
  stored as an assumed field. It verifies diagonal restriction, fibre degree,
  the genus-three specialization and the DGH fibre-power sum (5.2).
- `CanonicalTranslation.lean` derives (6.1) by specializing the previously
  derived Abel pullback and square expressions. It derives (6.3) from the
  mismatch decomposition and the canonical multiplication pullback law, then
  checks 24, 96, 128 and 384 and the genus-three line-class statements.
- `CianiFactorization.lean` derives the sum of norm/pullback endomorphisms from
  the Klein-four deck action in a rational homomorphism realization. It proves
  that a two-torsion polarization kernel vanishes after rationalization and
  derives the quotient-theta decomposition. Its polarization hypotheses explicitly
  use the double-theta convention: `pol Theta = 2*id` and quotient polarization
  `2*P_i*N_i`. Class pullback and canonical-height
  evaluation then preserve the factorization. The geometric adjointness,
  rigidification, torsion-kernel and canonical metric identifications are
  explicit inputs; arbitrary Faltings heights are not identified here.
- `PositiveIntersection.lean` proves positivity of the mixed fibre-power term
  and the numerical top-intersection consumer from a specified expansion with
  nonnegative terms. It does not prove geometric nefness, bigness, maximal
  variation or Betti nondegeneracy.
- `DGHConsumer.lean` connects the intrinsic pairing cost to the existing
  quantitative thickness consumer. It retains both the lower-bound open-locus
  condition and a controlled tuple producer for every allowed curve.

In particular, this is a **conditional pairing formalization**, not completion
of the requested minimal geometric implementation of actual `j^*Theta`. Its
remaining obstruction is the actual admissibly metrized Poincare–Deligne and
adjunction infrastructure. The formulas are kernel-derived from their listed
foundation inputs rather than bundled as desired conclusions.

Focused validation command:

```text
lake build RequestProject.Parshin.AbelJacobiYuanDGH.Audit
```

The audit checks every declaration in all nine new proof modules and recursively
rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`.

Validation completed: **3,113 Lake jobs succeeded**. The exhaustive audit
checked **54 declarations, including generated declarations, in nine proof
modules**, and found only `propext`, `Quot.sound` and `Classical.choice`.
The focused build log is retained at
`docs/Integration/ABEL_JACOBI_YUAN_DGH_2026-10-10.focused-check.txt`.
No full-repository build or completed actual geometric bridge is claimed.
