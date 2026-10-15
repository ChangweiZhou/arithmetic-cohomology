# Double squeeze: the absolute-score budget and a global Kummer conductor obstruction

## 0. Scope and provenance

Reviewed live Parshin head: `b110f6bbc651d480738c2dfe16e73473a0ff315a`.
Its DivisorCuspEscape report records 507 named theorems/certificates, 1921
kernel-checked declarations and 647 reproduced source assertions. The proper
stable-family interpretation, uniform local/metric comparisons and the infinite
continued-fraction realization remain geometric/analytic inputs, not new Lean
constructions. We did not run Lean or modify the repository.

We retain the preceding positive *relative* gain. This iteration distinguishes
it from the absolute retained-field score and obtains an independent necessary
field-cost bound from the actual reconstruction character. No ABC, squarefree
value conjecture, Ceresa identity, value of c, or desired BMY inequality is used
to derive the field bound. The asymptotic score calculation uses the actual
family and Hodge-height realization described below; it is paper-level work.

Computational output: nine actual full-orbit rational parameters from the
preceding 84-row experiment, mandatory field-cost lower bounds, and exact
integer sign checks for the resulting *main expressions*. No complete
maximal-order discriminant, effective Arakelov error bound, absolute score,
or counterexample is claimed. Some integer factorizations are incomplete;
uncertified cofactors are omitted from lower bounds, never called prime.

## 1. Objects and retained results

Write k=v/u with coprime positive integers u,v and k near alpha=432^(1/4).
Set

    H=log(v)=h(k),  ell=-log|k^4-432|,  Delta=v^4-432u^4.

The same source and globally labelled alpha=-1 split-first target are used.
All self-intersections are ORDINARY Arakelov self-intersections. Set

    T(X)=omega_bar^2(X)-3(D(X)+delta_F(X)),
    S(X/K)=T(X)-3 d_K,
    d_K=log|Disc(K)|/[K:Q].

The preceding complete horizontal-divisor calculation gives, in the fixed
exceptional-place neighborhoods used there,

    Ds=(1/6)log|Delta|+O(1)=(2/3)H-ell/6+O(1),
    Dt=(1/24)log|Delta|+(7/12)log(v)+O(1)
      =(3/4)H-ell/24+O(1),
    delta_s=(4/9)ell+O(1),
    mean(delta_t)=(1/9)ell+O(1).

The full orbit is essential for Dt and mean(delta_t). O(1) includes the
fixed-place model contributions and fixed normalization constants; it is not
an evaluated interval for the finite rows below. The degree-64 isogeny gives
h_F(target)-h_F(source)=O(1).

The coefficient field is L=Q(q,i), [L:Q]=24. Put F0=Q(i), so [L:F0]=12.
Here

    N(q)=4(q-2)(q+1)(q^2+2q+10)(5q^2-2q+2),
    D(q)=(q^2+2)(q^2+8q-2)
       *(q^4-4q^3+8q^2+8q+4)
       *(17q^4+20q^3-24q^2-40q+68),
    N(q)^2=k^2 D(q),
    z=-16(q-2)^2(q+1)^2/((q^2+2)(q^2+8q-2)).

The source cubic is z^3+k^2 z^2+144z+16k^2=0. Let M=L(sqrt(sigma)), with
sigma the actual, already constructed central reconstruction scalar. All field
claims in this note concern this L-based reconstruction and fields K containing
M. They are NOT lower bounds for every possible field of definition after an
unproved descent of the replacement to a smaller field.

## 2. New absolute field-free asymptotic

### Hodge-height normalization, not an assumption on the final score

The source moduli map is defined over P1_k, and all its characteristic-zero
stable limits have compact type. After one fixed stack/parameter cover, its
Jacobian is an abelian scheme everywhere on the proper base. Take a common
positive power of the Hodge line which kills its finite stabilizer characters.
It descends to a line on P1_k. The normalized degree calculated in the preceding
work is 1/3. Therefore the descended rational line has class O(1/3).

The Hodge metric extends continuously at the compact-type limits: the limiting
period matrix is a product of positive-definite component period matrices.
It also extends at the smooth hyperelliptic limit. Away from finitely many
arithmetic primes, spread out the fixed comparison with O(1/3). At the remaining
primes use the same fixed local neighborhoods as the preceding experiment;
the corresponding model-metric discrepancies are bounded. Thus

    h_F(source)=H/3+O(1),
    h_F(target)=H/3+O(1).

This argument uses that the SOURCE family descends to P1_k, and the extension
of its Hodge metric. Equality of degrees on the genus-five q-cover alone would
NOT imply a bounded difference of heights: a degree-zero line on that cover
could carry a nonconstant height. This potential gap is not ignored.

A completely internal Lean proof would still need the geometric Hodge-line
and metric realization. The scalar consequence below does not manufacture
that realization or assume the desired absolute score.

### Calculate the two scores separately

From ordinary Noether, T=12h_F-4(D+delta_F)+the fixed genus constant. Hence

    T(source) = (4/3)H-(10/9)ell+O(1),
    T(target) = H-(5/18)ell+O(1).                          (A)

Subtracting reproduces -H/3+5ell/6+O(1), exactly the preceding relative theorem.
For the prescribed approximants ell>=2H-C, (A) yields

    T(target)<= (4/9)H+O(1).

With Roth's optional sharp approximation limit ell/H->2, the two slopes are
-8/9 and +4/9, respectively, while the relative slope is +4/3. The inequality
T(target)<=4H/9+O(1) does NOT require Roth.

Thus any nonnegative absolute retained-field score along an unbounded-height
subsequence of this construction necessarily satisfies

    d_K <= (4/27)H+O(1).                                  (B)

The same conclusion applies to testing unbounded positive absolute deficits.
Positive relative gain does not mean that 4H/3 is available to pay for the
field: most of that gain removes the source's negative near-cusp score.

## 3. An exact Kummer corestriction on the same global family

Keep

    p=q^2-10q-2,
    h=13q^4-8q^3+24q^2+16q+52,
    A=5q^2-2q+2,
    V2=7q^2+8q-8,
    V3=q^3+8q^2+10q+12,
    V4=q^4+2q^2-4q+2,
    V=V2 V3 V4,
    R0=(q-2) p V h.

The previously checked scalar identity is sigma=R0 Z^2 with nonzero Z in L.
The complete divisor-ratio function is

    F=V(q-2)^9 A^6/(D p^3 h^3).

On the actual parameter cover, not on an unrelated formal line, put

    U=(q-2)^4 A^3 k/(N p^2 h^2).

Then

    F=R0 U^2.                                             (C)

This follows by substituting D=N^2/k^2. The source norm formula is

    Norm_(L/F0)(F)
      =-k^42 Bcal(k^2)/(2^104 3^54 (k^4-432)^9),

where

    B2(w)=13783175w^2-79509600w-4368681216,
    B3(w)=1649w^3+73024w^2-5136048w+60466176,
    B4(w)=5035825w^4-314015840w^3+7264941568w^2
          -73569669120w+279595597824,
    Bcal=B2 B3 B4.

The new checker independently reproduces this norm by resultants. Its exact
factorization modulo squares is

    Norm(F)=-(k^4-432) Bcal(k^2)
       *[k^21/(2^52 3^27 (k^4-432)^5)]^2.

Define the integer

    Bhom(v,u)=u^18 Bcal(v^2/u^2).

Since u^22 is a square, (C) and sigma=R0 Z^2 give

    [Norm_(L/F0)(sigma)] = [-Delta Bhom(v,u)]
                              in F0^*/F0^{*2}.             (D)

Equivalently, corestriction of the ACTUAL Kummer class of sigma is the quadratic
class [-Delta Bhom] over Q(i). The sign is retained even though -1 is a square
in Q(i). This is not the rational norm through Q(i), which would square away
this information.

(D) does not assert that F0(sqrt(-Delta Bhom)) is a subfield of M. Corestriction
and inclusion of fields are different. We use (D) only through prime-ideal
valuation identities, so this mistake is avoided.

## 4. A mandatory field-cost lower bound without a maximal-order computation

Define

    C3(Delta)=sum_{p>=5, p|Delta, 3 not dividing ord_p(Delta)} log p,

    O2(Bhom;Delta)=sum_{p>=5, p not dividing Delta,
                                ord_p(Bhom) odd} log p.

For the specified full-orbit fields K containing M, we prove

    d_K >= (2/3) C3(Delta)+(1/24) O2(Bhom;Delta).            (E)

This is an actual lower bound, not a conjectural size prediction for polynomial
values and not an upper discriminant envelope.

### 4.1 The coefficient-field term

At p>=5 dividing Delta, coprimality makes u and v units. Write w=k^2 and shift
z=X-w/3. The source equation becomes

    X^3-(w^2-432)X/3+(2w/27)(w^2-432)=0.                  (F)

For N=ord_p(Delta)>0 its Newton polygon has the single slope -N/3. All roots X
have p-normalized valuation N/3. When 3 does not divide N, every completion of
L containing its specified z has ramification index divisible by 3.
The local different exponent is at least e-1; summing f(e-1) with the absolute
normalization gives at least (2/3)log p. Therefore

    d_L >= (2/3)C3(Delta).

No claim that this is the COMPLETE discriminant of L is necessary. Wild and
other contributions, if any, have nonnegative sign.

### 4.2 The reconstruction term and its normalization

Take p>=5 not dividing Delta, with ord_p(Bhom) odd, and a prime l of F0=Q(i)
over p. The norm identity gives

    ord_l Norm(sigma) = sum_{P|l} f(P/l) ord_P(sigma),

an odd integer. Hence at least one odd-order term occurs, and the weighted sum
of f(P/l) over odd ord_P(sigma) is at least one. At odd residue characteristic,
L(sqrt(sigma))/L ramifies at every such P, with quadratic different exponent
one. Thus the relative discriminant has norm contribution at least
f(l/p) log p. Sum over all l|p; the total of f(l/p) is two because p is unramified
in Q(i). The absolute degree of M is 48 when this quadratic is nonsplit, giving

    d_M-d_L >= (1/24)log p.

When the quadratic is split, the relevant O2 is zero and the bound is trivial.
This argument does not require L to be unramified at p. No cancellation of
individual odd prime-ideal orders is inferred from an even rational norm.

The discriminant tower formula gives d_K>=d_M. Summing the two nonnegative
contributions proves (E). The prime sets used for its two displayed terms are
disjoint. We are not adding these to a previously completed d_K measurement;
(E) is a lower bound on that SINGLE field cost.

## 5. The resulting arithmetic gate for genuine absolute stress

Combining (A) and (E), the absolute score satisfies

    S(target/K)
      <= H-(5/18)ell-2 C3(Delta)-(1/8)O2(Bhom;Delta)+O(1). (G)

On the exponent-two cusp approximants, a necessary leading condition is

    2 C3 +(1/8)O2 <= (4/9)H+O(1).                        (H)

In particular C3<=2H/9+O(1), even if the reconstruction field itself had zero
odd-prime cost.

For a squarepart formulation, enlarge the fixed exceptional set S to include
all primes in resultants between Bcal(k^2) and k(k^4-432), and the fixed coefficient
support. Require the same bounded local-neighborhood conditions as in the
preceding construction. The polynomial Bcal does not vanish at alpha^2, so

    log|Bhom| = 18H+O(1),
    log|Bhom|_(outside S) = 18H+O(1).

Put

    A2(Bhom)=sum_{p outside S} floor(ord_p(Bhom)/2) log p.

Outside S the cusp and new-contact supports are disjoint. Therefore

    O2(Bhom;Delta) >= 18H-2A2(Bhom)+O(1).

For ell>=2H-O(1), (G) becomes

    S(target/K)
      <= -(65/36)H + A2(Bhom)/4 -2 C3(Delta)+O(1).        (I)

A necessary condition for nonnegative absolute stress at large height is

    A2(Bhom) >= (65/9)H+8C3(Delta)-O(1).                  (J)

Even in the favorable case C3=o(H), the extracted square part has logarithmic
size at least 65H/9. Since the whole degree-eighteen value has size 18H, at
least the fraction 65/81 (=about 80.25 percent) of that logarithmic size must
lie in the EVEN part of its prime exponents. This is a NECESSARY condition,
not a proof that such values cannot occur.

This isolates a joint problem for two explicitly related global polynomial
values. It does not postulate squarefreeness, invoke ABC, or replace the original
contact by a newly assumed small radical. No independent bound for A2 is proved.

## 6. Executed stress controls with certified prime factors

Nine existing rational parameters (indices7,9,10,11,13,20,40,60,80 in the previous
84-row file) were tested. Their congruences k=2 mod5 and k=1 mod19 retain the
full-orbit certificate. The modulus95 controls that orbit; it is NOT the larger
unspecified modulus for all geometric exceptional places. Thus the numbers below
are exact field-cost controls and main-expression diagnostics, not complete
Arakelov evaluations with a common numerical error constant.

The checker forms Delta and the three integer homogeneous factors of Bcal.
Partial factorizations are checked by exact multiplication. Primes used in lower
bounds carry recursive Pocklington certificates or small trial-division proofs.
All exponents are recomputed on the full integer values, so overlap between
polynomial factors is not mistaken for odd valuation. Unproved cofactors are
omitted. A complete factorization is unnecessary for a LOWER bound.

For the later indices40,60,80, even a very small certified part of Delta is
already enough to give the displayed mandatory cost. The extra reconstruction
contribution is not counted unless prime certificates are available.

For each row the checker proves the exact integer inequality

    v^72 |Delta|^20 < u^80 C^144 B_*^9,

where C is the product of the certified cusp primes with exponent not divisible
by3 and B_* is the product of the certified odd-contact primes away from Delta.
Taking logarithms proves negativity of

    H-(5/18)ell - 3[(2/3)log C + (1/24)log B_*].

Again this is the COSTED MAIN EXPRESSION. The O(1) geometric/metric remainder
has not been evaluated, so it is not a certified negative finite BMY score.

The complete nine-row output is field_account_results.json. It includes both
successful complete factorizations and explicitly incomplete ones. Decimal
logarithms are high-precision diagnostics; the sign is certified by the integer
inequality, not by floating point.

## 7. Interpretation and next substantive task

The positive relative cusp escape remains valid. The new calculation shows
that its absolute field-free budget has slope only4/9, and that the specific
reconstruction is constrained by a corestricted quadratic character whose
value is -Delta Bhom. The displayed field budget4/27 is much smaller than the
relative-gain slope4/3.

This supplies a pre-admission arithmetic test that can fail using a few prime
certificates, before attempting a degree96 maximal-order computation or all
period integrals. A candidate passing (H) or (J) would be more informative than
another approximant with a large relative gain alone. Passing is still not
sufficient: the full field and remaining finite/archimedean contributions must
then be computed.

The genuine remaining escape routes include unusually large square parts in
Bhom together with small C3(Delta), or an actual descent/reconstruction over a
smaller field that does not contain the current labelled L-based tower. No
such descent or simultaneous high-power sequence is constructed here. Nor is
its nonexistence claimed.

The Ceresa normalization coefficient c is not used, determined, or assumed.
The independent regulator programme retains its prior geometric comparison
boundary. The new front-side information is instead a global Galois-character
constraint on the same stress family, derived from its norm and arithmetic
ramification rather than fitted to the desired inequality.

## 8. Verification boundary and primary inputs

Run `python check_global_field_account.py`. It reproduces the norm via exact
resultants, checks the square witnesses and ordinary-score coefficient algebra,
verifies121 primality certificates (including recursive auxiliary primes),
checks3375 weighted parity controls, validates nine actual source parameters,
and proves the exact integer signs. The reported191 check groups are not191
new geometric theorems.

No external numerical number-field service, PARI maximal-order result or new
Lean build is represented as having succeeded in this iteration. Pocklington
certificates make the used primality statements independently reproducible.

Primary mathematical inputs used in the written proof:
* The preceding actual stable-chart, divisor-completeness and separating-delta
  arguments in cusp_escape_20261014/RESEARCH_NOTE.md, now formalized conditionally
  at b110f6bb; their remaining geometric hypotheses are retained.
* Stable Faltings height as the arithmetic Hodge degree, and the Hodge metric
  formula det(Im Omega)^(1/2): R. de Jong, arXiv:1711.02990, Sections4 and6.
  https://arxiv.org/html/1711.02990
* The number-field discriminant tower formula, local different exponent>=e-1,
  and quadratic tame ramification: standard algebraic/local number theory.
  J.S. Milne, Algebraic Number Theory and Class Field Theory course notes.
  https://www.jmilne.org/math/CourseNotes/ANT.pdf
  https://www.jmilne.org/math/CourseNotes/CFT.pdf
* The identity of Kummer corestriction with the field norm is used only as
  language for the explicitly proved norm-valuation calculation, not as an
  additional unverified arithmetic inequality.

This is a paper-level absolute-budget and conductor-obstruction result for
ONE fixed construction, plus exact finite controls. It is not general BMY,
a complete finite counterexample/rejection, or a bound over every possible
field of definition of the same geometric curve.
