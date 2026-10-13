# Global conjugacy of the gluing costs and an actual cycle-level target

## Scope and provenance

Read-only repository snapshot: `ChangweiZhou/arithmetic-cohomology`,
`codex/parshin-branch@913c728a00fe3865892c074443823c906785b75c`.

The new repository receipt reports 88 named Lean theorems and 50 labelled exact
checks. It formalizes the prior scalar factors, coprimality, contact parity and
rank-ten rational representation; it explicitly leaves alternative field costs
and geometric regulator realization outside that verification. We did not rerun
Lean. Everything identified below as a new deduction is a paper-level deduction,
with exact algebra checked by the attached scripts. No completed BMY score, new
numerical maximal-order computation, or independent regulator-height bound is
claimed.

Two conclusions of the preceding research note require different treatment:
(1) the local disappearance of the old two ramification witnesses at 89 is correct;
(2) calling the old and alternative choices distinct *absolute reconstruction-cost*
profiles was premature. The larger coefficient-field automorphism below proves
conjugacy of their reconstruction quadratic fields. Coprimality of their divisor
polynomials on the labelled q-line remains correct.

## 1. An order-three automorphism fixing the actual source

Put

    z(q)=-16(q-2)^2(q+1)^2 / ((q^2+2)(q^2+8q-2)),
    w(q)=-z(q)(z(q)^2+144)/(z(q)^2+16)=N(q)^2/D(q),
    N(q)=4(q-2)(q+1)(q^2+2q+10)(5q^2-2q+2),
    D(q)=(q^2+2)(q^2+8q-2)
         *(q^4-4q^3+8q^2+8q+4)
         *(17q^4+20q^3-24q^2-40q+68).

The actual source has u=451080529, v=9184114578, w=(v/u)^2. The repository's
coefficient field is L=Q(q,i), [L:Q]=24, i^2=-1. Its minimal equation for q is
u^2 N(q)^2-v^2 D(q)=0 (after removing content).

Define the rational transformation

    T(q)=((-1-i)q+2)/(q+1-i).

Exact identities:

    T^3(q)=q,
    z(T(q))=4(i z(q)+12)/(z(q)+4i),
    w(T(q))=w(q).

Consequently q -> T(q), i -> i defines an order-three automorphism tau of the
actual L, fixing the rational source parameter. Denominators are nonzero because
the relevant low-degree polynomials cannot vanish at this degree-twelve element
over Q(i). This uses the repository's established degree of L; no new normal-
closure assumption is made.

## 2. Exact conjugacy of the actual HSS scalars

Let sigma0(q) be the actual alpha=-1 HSS reconstruction scalar and sigma2(q)
the actual alpha=2 scalar, with the same global root labels and the correct
elliptic leading coefficient (-lambda_E=27i). These are the raw HSS scalars,
not only unnormalized primitive polynomials.

Define

    p(q)=q^2-10q-2,
    h_minus(q)=q^2+((-4-6i)/13)q+(10-24i)/13,
    W(q)=((122+597i)/1024)
         *(q+1-3i)^10*h_minus(q)^5 / ((q+1)^10*p(q)^5).

A direct rational-function computation from the HSS formula proves

    sigma0(T(q)) = sigma2(q) W(q)^2.                       (A)

`raw_conjugacy.py` derives the square witness afresh from the ratio of the two
raw HSS expressions and verifies (A) exactly. `check_conjugacy.py` independently
uses the prior Lean-verified representative R0 and the archived representative
for alpha=2. It verifies

    R0(T(q)) = representative2(q)
               *[((2568/65)+(13352/195)i)/(q+1-i)^8]^2.

The original source archive's factorization of the HSS expressions, and the
new raw-scalar computation, agree. All constants are retained.

It follows that

    F0=L(sqrt(sigma0)), F2=L(sqrt(sigma2))

are conjugate number fields: tau extends by sending sqrt(sigma0) to
W sqrt(sigma2). Hence their absolute discriminants and normalized absolute
log-discriminants are equal. The prior conjugacy of alpha=2 and alpha=1/2 then
puts all THREE reconstruction quadratic fields into one absolute discriminant
profile. This corrects a research interpretation, not the valid Lean statements
about labelled polynomial divisors.

This is not an isomorphism assertion about the reconstructed genus-three curves.
An identity of square classes or field isomorphism does not identify their
canonical embeddings, their Ceresa cycles, or their stable boundary divisors.

## 3. The apparently removed 89-cost is at other places

The old witnesses had q=18,z=65 and i=34 or55 modulo89. The alternative scalar
is a unit at those two places, as verified last round. However tau permutes
prime ideals over the rational prime.

New alpha=2 witnesses obtained with the inverse transformation T^2 are:

| q mod89 | z mod89 | i mod89 | q mod89^2 | i mod89^2 | sigma2 mod89^2 |
|---:|---:|---:|---:|---:|---:|
|23|6|34|6431|3861|1691|
|30|73|55|6438|4060|5874|

The new scalar has order exactly one at both places. The code evaluates the raw
HSS scalar, using Hensel lifts of the actual q polynomial and i^2+1. It does not
infer these orders from a rational norm.

More generally tau preserves residue degrees and permutes the complete local
conductor inventory. The normalized different of F2/L has precisely the same
absolute norm as that of F0/L. Local relief at one fixed label is not a global
reconstruction-discriminant saving.

The square witness W is not to be erased from canonical lattice or metric
calculations: valuations differ by 2v(W), and the specialized W satisfies the
number-field product formula. The field conclusion uses its square class only.

## 4. The full ordered-Prym towers differ by at most a tiny dyadic term

The source already supplies actual field calculations:

    Norm_L/Q Disc(L(t)/L)=16,
    Norm Disc(L(sqrt(sigma0))/L)
      = Norm Disc(L(t sqrt(sigma0))/L),
    K0=L(t,sqrt(sigma0)), [K0:Q]=96,
    d(K0)=51.86416979789231.

The second equality is equality of the norm factors in the published inventory;
it is enough for the argument. The ordered-Prym quadratic is unramified outside2.
Let K2=L(t,sqrt(sigma2)). Odd ramification of sigma2 at89 proves independence of
its square class from that of t^2, so [K2:Q]=96 as well.

For a local one-dimensional character chi, let a(chi) be its conductor exponent.
For two characters chi and eta,

    |a(chi eta)-a(chi)| <= a(eta).                        (B)

Proof: if a(chi)>a(eta), the product retains the larger conductor; if the reverse
strict inequality holds, the product has conductor a(eta); if they are equal,
the product's conductor lies between0 and that common value.

Apply (B) to the reconstruction quadratic and the ordered-Prym quadratic,
sum with residue-degree/logarithm weights, and use the biquadratic conductor-
discriminant formula. Because F0 and F2 are conjugate, their different norms
agree, while the two remaining possible product-character norms differ from the
corresponding sigma norm by at most log16. The source identifies the old product
norm with its sigma norm. Therefore

    |d(K2)-d(K0)| <= log16/96 = log2/24
                   = 0.0288811325233311... .             (C)

The possible change of the ordinary score's -3d term is at most log2/8,
approximately0.08664339757. All moving odd reconstruction cost is unchanged.
This is a proved bound using the already computed field data and (A), not a new
PARI maximal-order calculation. Additional extensions for as-yet-unresolved
stable models are not covered by (C).

This does not reject the complete alternative BMY candidate. Boundary and metric
terms can differ. It does reject the rationale that alpha=2 should yield a large
reconstruction-field saving because the two original 89-witnesses disappeared.

## 5. Turning the rank-ten representation into an actual algebraic cycle

Here the notation B denotes the genus-two Jacobian surface J(B_z), not just its
curve. Work over a common finite field of definition of the already constructed
polarized maps, and choose a symmetric representative theta of its principal
polarization. Any field extensions used to make these objects explicit must not
be silently added to, or erased from, the arithmetic stress field.

Set A=E x B. The existing Prym/HSS geometric inputs give maps

    f_s:J(C_source)->A,
    f_alpha:J(C_alpha)->A

of degree8 and polarization multiplier2. The second is the polarized adjoint of
the HSS gluing isogeny. This uses those actual maps, not a new assumed height bound.

In this example the symmetric theta representative can be fixed concretely:
the genus-two curve B_z has the rational Weierstrass point r1=-8/(z-4).
Its Abel--Jacobi image P -> [P-r1] defines a symmetric principal theta divisor
on B=J(B_z). Thus no extra field is needed merely to choose this theta divisor;
the fields needed for the actual polarized comparison maps remain retained.

Let T_B denote the transpose-graph correspondence inducing [2]^* on B. The
Deninger--Murre Chow--Kunneth theorem gives the actual middle-degree projector

    pi2_B=((T_B-1)(T_B-2)(T_B-8)(T_B-16))/288.

The formula is Lagrange interpolation at1,2,4,8,16. Its validity as a Chow
correspondence uses the cited motivic decomposition, rather than assuming that
checking its action on cohomology suffices.

Since theta is symmetric and theta^2=2, the correspondence

    e_theta=(theta x theta)/2

is an idempotent in CH^2(B x B)_Q, and lies in pi2_B. Define

    pi2_B,prim = pi2_B-e_theta,
    pi1_E = Delta_E - {0}xE - E x{0},
    Pi = pi1_E tensor pi2_B,prim in CH^3(A x A)_Q.

This is a genuine algebraic idempotent. Its realization is the rank-ten
V tensor wedge^2_0 P from the new Lean package. Its construction is independent
of a conjectural regulator bound. The attached algebra script checks the
interpolation and coefficient normalizations; it does not reprove Deninger--Murre.

### A basepoint-free cycle

For every genus-three curve X define the actual canonical map

    kappa_X(P)=[4P-K_X] in J(X).

It is defined over the curve's field and needs no chosen rational point or
unpriced fourth-root of a canonical class. Put j_X=f_X o kappa_X and define

    Z_X = (1/64) Pi_* (j_X)_*[X] in CH^2(A)_Q.            (D)

Because Pi realizes cohomological degree3, while a codimension-two algebraic
cycle has class in degree4, Z_X is homologically trivial. On Pi, [-1] acts by-1,
so it is half the projected antisymmetrized curve cycle. The factor1/64 has a
specific purpose: geometrically choosing e with4e=K_X gives kappa_X=[4]o i_e;
[4]_* acts by4^(6-3)=64 on h^3 of an abelian threefold. Thus (D) is the correctly
normalized primitive projection of the transferred canonical Ceresa half-cycle.
No equality of source and target Z_X is asserted.

This advances beyond identifying a ten-dimensional vector space: (D) is a
specified rational algebraic cycle on the common product, built from actual
canonical maps and algebraic correspondences. Its numerical height has NOT
been computed, and the rational-function reconstruction equality (A) does NOT
imply that Z_source or the Z_alpha coincide.

## 6. An explicit elliptic-point test for an algebraic primitive channel

Suppose an actual symmetric divisor class D_B on B satisfies

    theta.D_B=0, d=D_B^2 !=0.

It must be a genuine nonzero Neron--Severi class. A torsion root-pair class on the
genus-two curve is not such a divisor and cannot be substituted here.
The correspondence (D_B x D_B)/d is an idempotent orthogonal to e_theta.
Write j_X=(u_X,v_X), with u_X:X->E and v_X:X->B. Define

    Q_D(X)=(1/64)(u_X)_*(v_X^*D_B) in CH^1(E)_Q.          (E)

This has degree0. Indeed f_X has degree8 and f_X^*theta_A=2theta_X. The Poincare
curve class yields (f_X)_*[i_e(X)]=theta_A^2. Applying [4] multiplies that degree4
class by16, so (j_X)_*[X]=16theta_A^2 in cohomology. Its intersection with
p_B^*D_B has degree32(theta.D_B)=0. Thus (E) defines an actual point of E over
the field of definition, with rational coefficients.

The algebraic-divisor component of (D) is explicitly

    (pi1_E tensor (D_B x D_B)/d)_* Z_X
       = (1/d) p_E^* Q_D(X) . p_B^* D_B.                 (F)

Formula (F) follows by composing correspondences and applying the projection
formula. It gives a concrete route to a Neron--Tate computation: obtain a real
primitive divisor D_B, pull it back along the existing curve map, and push its
intersection divisor to the fixed elliptic curve. It does NOT assert that the
whole rank-ten motive is elliptic or that such a D_B has been constructed for
this B. The remaining transcendental part cannot be discarded.

One can form the actual cycle difference Z_target-Z_source, or compare an
alternative with a Galois conjugate after correctly normalized rational isogeny
transport. Scalar conjugacy alone does not kill that difference. This is the
specific regulator relation now to compute, rather than another conditional
variable G satisfying a desired upper bound.

## 7. Next tests and stop rules

1. Add the order-three raw-scalar identity to the current proof record. It corrects
   the previous interpretation of the alternative's local89 saving. A large new
   field-discriminant campaign is not needed to decide its leading potential.
2. Compare actual quotient curves or their projected cycles under tau. The scalar
   identity does not prove curve conjugacy. A genuine curve/cycle comparison
   would tell whether the remaining boundary/metric change is also a relabelling.
3. On the mechanism side, implement/evaluate (D), then test an actual divisor
   channel (E)-(F) if a primitive NS divisor is available. No new cycle-height
   upper bound or Picard-family identification should be supplied as an input.
4. Finish the old candidate's outstanding fixed-place models and rigorous metric
   enclosure in parallel. Its old moving-node ledger and degree96 discriminant
   are already completed source results.

## Sources

Pinned repository files:
- docs/Parshin/BIDIRECTIONAL_FORMALIZATION_2026-10-12.txt
- scripts/genus3_gluing_formula.py
- docs/Parshin/SPLIT_FIRST_NEXT_MILESTONE_2026-10-12.txt
- archived input gluing_variants.json from the user's prior package (included).

External mathematical inputs:
- Deninger--Murre, Motivic decomposition of abelian schemes and the Fourier
  transform, J. reine angew. Math.422 (1991),201--219.
- Laga--Shnidman, arXiv:2312.12965v2, Theorem4.4 and section4.8 (precise
  Chow--Kunneth/eigenvalue conventions), section2.1 (canonical Ceresa choices).
  https://arxiv.org/html/2312.12965
- J.S. Milne, Class Field Theory, TheoremV.3.27, conductor-discriminant formula.
  https://www.jmilne.org/math/CourseNotes/CFT.pdf

No general theorem saying the regulator is bounded, no uncomputed Arakelov
quantity, and no new claimed global stress row is included in these results.
