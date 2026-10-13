# Focused double squeeze: explicit elliptic sections and completion of a denominator fibre

## Scope and provenance

The live Parshin branch visible in this session remains at
`420294749182a3e660e594acd611bf800a58da09`. The user reports newer formalization;
its separate Richelot/tricuspidal receipt was not visible at that published head.
We use the supplied `double_squeeze_20261013/RESEARCH_NOTE.md` as the mathematical
starting point, not as evidence that its geometry has been internally rebuilt.
No Lean compilation, repository write, full BMY score, or actual Ceresa-point
identification is claimed here.

There are two new outputs.

* Back: the two branches `5q^2-2q+2=0` have one separating node each, of normalized
  length one. The complete fibre budget at 90040339 is now determined. At 17,
  the two `q^2+2q+10=0` branches remain exceptional.
* Front: on the exact RM elliptic twist from the prior note, we construct two
  explicit rational sections, prove that they span the rational Mordell-Weil
  group over the specified source function field, and prove that the first is
  non-torsion at the actual arithmetic row. This DOES NOT identify either section
  with the cycle extraction Q_e. Descent and the cycle coefficients remain open.

## I. Front: solve the ambient elliptic-section problem exactly

Let

    K = Q(z,k),  k^2 = w(z) = -z(z^2+144)/(z^2+16),
    eta = 3(z^2-48).

The elliptic curve selected by the real-multiplication divisor in the prior note is

    E_eta: Y^2 = X^3 + 9 eta^2 X
                  = X^3 + 81(z^2-48)^2 X.

Everything in this section is a statement about this actual elliptic curve over
K. No conjectural relation between a scalar and an Arakelov intersection is used.

### 1. Two explicit sections

    R1 = (-144z, 108 k (z^2+16)),

    R2 = (-9216 z^3/(z^2+48)^2,
          -864 k z (z^2+16)(z^4-32z^2+2304)/(z^2+48)^3).

Both satisfy E_eta identically after substitution of k^2=w(z). The formulas
are valid away from their displayed affine poles and extend as points of the
proper elliptic curve at ordinary chart changes.

These are NOT names assigned to the unknown cycle point Q_e.

### 2. The character curve and three actual elliptic quotient maps

Adjoin a square root kappa of eta. Put

    Y_H = k kappa (z^2+16).

The simultaneous-sign quotient of the resulting biquadratic parameter curve is

    H: Y_H^2 = -3z(z^2-48)(z^2+144)(z^2+16).

It is smooth of genus three: the degree-seven polynomial is squarefree. It has
three rational morphisms to elliptic curves, initially written on affine opens:

To E_9: y^2=x^3+9x,

    f1_x = -48z/(z^2-48),
    f1_y = 12 Y_H/(z^2-48)^2;

    f2_x = -3072 z^3/((z^2-48)(z^2+48)^2),
    f2_y = -96 z(z^4-32z^2+2304) Y_H
             /((z^2-48)^2 (z^2+48)^3).

To E_-48: y^2=x^3-48x,

    f3_x = w(z)/3,
    f3_y = (z^2-48)Y_H/(9(z^2+16)^2).

The exact curve identities are independently checked. Rational maps from the
smooth projective H to these proper smooth elliptic curves extend everywhere.
Their differential pullbacks, for dx/(2y), are respectively

    2(z^2+48) dz/Y_H,
    -48z dz/Y_H,
    -(3/2)(z^2-48) dz/Y_H.

The three coefficient vectors have determinant 13824. Thus they induce an
isogeny over Q

    Jac(H) -> E_9 x E_9 x E_-48.

At 5 both elliptic curves have good reduction, and exact counts give

    #E_9(F5)=8, #E_-48(F5)=2.

Their traces are different, so the two elliptic curves are not isogenous over Q.
Also End_Q(E_9)=Z: geometrically its endomorphism ring is Z[i], and complex
conjugation fixes precisely Z. Consequently Hom_Q(Jac(H),E_9) tensor Q has
dimension two, spanned by the first two quotient maps. This is rational-span
information, not a claim about an integral saturated Mordell-Weil basis.

### 3. Why this is the whole rationalized section space over K

Let T be the smooth projective curve with function field Q(z,k,kappa). A point
of E_eta(K) becomes a map T -> E_9 that is anti-invariant under kappa -> -kappa.
Constant anti-invariant maps are 2-torsion and disappear after tensoring with Q.

The V4 decomposition of Jac(T), using pullback/norm correspondences, separates
three quadratic subcovers:

* k^2=w(z), of genus two;
* kappa^2=eta, of genus zero (not asserted to be a rational conic over Q);
* H, of genus three.

The anti-kappa part consists of the Jacobians of the last two covers. The
genus-zero term is zero. Hence the rational section space injects into
Hom_Q(Jac(H),E_9) tensor Q and has dimension at most two. The displayed R1,R2
are the descents of f1,f2 and are independent. Therefore

    E_eta(Q(z,k)) tensor Q = Q R1 + Q R2.

No rational point on the genus-zero cover is required for this argument: a
map from a smooth genus-zero curve to E is constant, and the Jacobian projectors
are defined by norm/pullback after rationalization. Likewise one may formulate
the upper bound using the homomorphism induced on Jacobians, whose constant-map
kernel is killed by anti-invariance.

This is NOT an upper bound for the group over the much larger reconstruction
field. Additional parameter covers and constant-field extensions can add
sections. A cycle point must first be shown to descend to the stated K before
this rank-two conclusion can be applied to it.

### 4. R1 is non-torsion on the actual arithmetic row

Specialize k=v/u, with

    u=451080529, v=9184114578=6*17*90040339,
    z^3+k^2 z^2+144z+16k^2=0.

At 17 this cubic has a unique simple root congruent to zero. Its derivative is
144 modulo 17, a unit. Hensel lifting gives a degree-one, unramified local place
with ord(k)=1 and ord(z)=2. eta is a unit and E_eta has good reduction.

R1 reduces to the two-torsion point T0=(0,0). Its translate R1+T0 has coordinates

    X = -9(z^2-48)^2/(16z),
    Y = -27 k (z^2-48)^2(z^2+16)/(64z^2),

of valuations -2 and -3. The formal parameter -X/Y has valuation one, so the
point is nonzero in the good 17-adic formal group. The formal logarithm is
injective on 17 Z_17: its linear term has strictly smaller valuation than the
higher terms, and it is a homomorphism to a characteristic-zero additive group.
Thus R1+T0, and hence R1, is non-torsion.

This produces an actual non-torsion point on the precise arithmetic twist
selected by the preceding RM construction. It does not prove that Q_e is this point.

### 5. Independent absolute-height calculation

After adjoining kappa, the twist is identified with the fixed E_9 by
(X,Y) -> (X/eta, Y/(eta kappa)). The x-maps for R1 and R2 are f1_x and f2_x,
of degrees two and six on P1_z. The corresponding x-maps for R1+R2 and R1-R2
have degree eight. All coprimality and degree claims are checked exactly.

Using the canonical principal-polarization height convention
hat h_E(P)=(1/2)h(x(P))+O_E(1), valid uniformly on the fixed E, this gives

    hat h(R1)=h(z)+O(1),
    hat h(R2)=3h(z)+O(1),
    <R1,R2>_NT=O(1).

For fixed a,b in Q,

    hat h(aR1+bR2)=(a^2+3b^2)h(z)+O_(a,b)(1).

Because w(z)=k^2 is a degree-three rational map,

    3h(z)=2h(k)+O(1).

Thus the leading canonical-height form is explicitly

    (2/3)(a^2+3b^2)h(k).

These are height estimates for actual sections, not a Petri-Noether rearrangement
and not an asserted independent upper bound on the unknown regulator. If Q_e
is proved to descend and to equal aR1+bR2, the coefficient must be determined by
the actual cycle correspondence. It must NOT be selected to fit a desired
height inequality. The other rank-eight cycle component remains separate.

## II. Back: complete the ordinary denominator fibre, except its 17-exceptional branches

Use the same globally labelled q and HSS quartic as in the supplied note. Let

    N(q)=4(q-2)(q+1)(q^2+2q+10)(5q^2-2q+2).

At p=17 or 90040339, k has order one. The six zeros of N are

    2, -1, -1+3i, -1-3i, (1+3i)/5, (1-3i)/5.

They are distinct at these primes. At each one w(q)=k^2 has a double zero with
unit leading coefficient, so m=q-q0 has order one. The coefficient field L is
unramified at both primes by its already computed maximal-order discriminant
2^66 3^32 A_cusp^16. Hensel decomposition, including residue degrees and all
conjugates, gives normalized weight 1/6 to each of these six geometric labels.
The two labels from 5q^2-2q+2 therefore have combined weight 1/3.

### 6. The branch q=-1 is actually smooth

With x=mX, y=mY+Z, divide the raw HSS quartic by m^6. Its limit is

    (8i/9)*(X^4+(4i/3)X^2 Z^2-2Y^4-(4/81)Z^4).

It is smooth away from 2,3. The actual involution twist has order -4, so it is
removed by integral coordinate scaling and an unramified unit square root.
The central reconstruction scalar has even order six. Thus this label supplies
zero nodes at both rational primes, not an unmeasured allowance.

### 7. The two new single-cusp branches

At q0=(1+3i)/5 the special raw quartic is

    4X^4+7X^2Y^2-8X^2YZ+10X^2Z^2
      -2Y^4+20Y^3Z-48Y^2Z^2+44YZ^3-14Z^4.

Its sole cusp is [0:1:1]. The line substitution X=t(Y-1) gives the smooth
genus-two normalization

    W^2=-72(t^2-1)(t^2+2)(2t^2+1).

With m=q-q0, X=m^3 x, Y=1+m^2 y, Z=1, all orders below m^6 vanish. The
m^6 coefficient is

    9*(x^2+(4/3)y^3+(2/3-7i/36)y^2
        +(-527/1944+14i/81)y-143/1296+11753i/93312).

At q0=(1-3i)/5 the cusp is [0:1/2:1]. It MUST be recentered first:

    Y=1/2+(-1/2-2i/3)m+m^2 y, X=m^3 x, Z=1.

Without this linear recentering there are spurious terms below weight six.
After it, the leading equation is

    (9/64)*(x^2-(4/3)y^3+(-1/6+59i/72)y^2
        +(247/972+331i/2592)y+5785/186624-8695i/497664).

The normalization at the second branch is

    W^2=(9/256)*(t^2-1)(4t^2-1)(2t^2+1).

The normalizations and elliptic-tail cubic discriminants are units at both
17 and 90040339. For example the norm of the first displayed tail discriminant
is 5^24/(2^22 3^16). The code checks the second as well.

The actual involution twist has order -4 at each label. Its leading units have
norm supported only on 2,3,5. The actual central reconstruction scalars are
units, so no additional ramified extension is needed here. The weighted
blowup with weights (3,2,1) uses m itself; its overlap is

    (m^3 x/(m^2 y))*(y/x)=m.

The proper normalized strict transform therefore consists of the smooth
genus-two normalization and one elliptic tail, joined by a single separating
node of length one. This is a paper-level geometric construction supported by
the exact equations, discriminants and overlap, not a Lean-built scheme.

### 8. Complete at 90040339; precisely two exceptional labels remain at 17

At q=-1-3i, the chart x=mX,y=mY, divided by m^6, gives

    -(i/18)*(X^4-(9/4)X^2Y^2-(i/48)X^2Z^2+Y^4
              -(i/48)Y^2Z^2+Z^4/10368).

At q=-1+3i, the chart x=X/m^2,y=Y/m, multiplied by m^12, gives

    -2592*(X^4+81i X^2Y^2-972X^2Z^2-1296Y^4
            +34992i Y^2Z^2-209952Z^4).

The exact binary discriminants of these bielliptic quartics are supported on
2,3,17. Hence both are smooth at 90040339. They are NOT asserted smooth at17.
The field and twist parity must still be interpreted in their actual charts;
all involution-twist orders are even, and the scalar orders are even at the
large prime. The raw exceptional factor17 is explicitly retained.

At 90040339 the complete six-label table is now:

    q=2:               weight1/6, three nodes of normalized length1/2 (prior note);
    q=-1:              weight1/6, smooth;
    q=-1 +/-3i:        weight1/3 in total, smooth;
    q=(1 +/-3i)/5:     weight1/3 in total, one node of length1.

Therefore

    D0'=0, D1'=(7/12)log90040339.

At17 the same terms are a certified lower contribution; the two J-labels
q=-1 +/-3i remain to be resolved. They cannot be assigned zero.

### 9. New score entry, without recharging field ramification

The newly computed two single-cusp branches contribute

    D1_new=(log17+log90040339)/3 = 7.049660561015091...

and change the ordinary score comparison by

    -4D1_new=-(4/3)(log17+log90040339)=-28.198642244060363... .

Combining this with the preceding tricuspidal result, the already identified
denominator contribution is

    D1_denominator >= (7/12)(log17+log90040339),

with equality at the large prime and the specified unresolved 17 labels.
Its score cost is -49.34762392710564..., larger in magnitude than the previously
computed +42.49943737915303 moving-cusp boundary gain. The resulting identified
boundary subtotal is -6.848186547952608... .

This is NOT a completed BMY score or even the entire source-minus-target
boundary change: source fixed-prime contributions, other target primes, all
field baselines and rigorous metric errors retain their earlier scope. No
additional field discriminant is charged for ramification already included in
the published reconstruction tower.

## III. Exact next gap

The front is now a coefficient problem only AFTER the actual extraction is
shown to descend to the indicated source function field. The source and target
Prym comparison maps and their quadratic descent cocycles must be examined;
being in the same elliptic group is not evidence of equality of points.
If descent holds, determine the actual coefficients a,b in Q_e=aR1+bR2 from
correspondences or rigorously computed Abel-Jacobi data. Never assume nonzero
coefficients or choose them by matching the desired BMY term. For the target,
the larger kernel/reconstruction field may add sections; the rank-two theorem
must not be extended to it without a separate descent argument.

The back has only two remaining labels at17 within this pair of denominator
primes. Complete those, then the outstanding2/3 and other exceptional charts
and a one-sided rigorous analytic enclosure. The old moving-cusp lengths,
degree96 field discriminant, and the large denominator fibre are not new
missing tasks.

## Verification and references

`check_elliptic_sections.py`: 38 exact checks.
`check_remaining_branches.py`: 57 exact checks.
The checks establish polynomial/rational-function equations, differential
independence, selected finite-field counts, divisor/degree facts, actual Taylor
charts and unit discriminants. The note separately proves the Jacobian and
Mordell-Weil consequences. None is advertised as a new Lean verification.

Source inputs: the user's previous Richelot/tricuspidal note and archive;
Parshin commit42029474, especially SPLIT_FIRST_NEXT_MILESTONE_2026-10-12.txt;
and the actual HSS formulas preserved from the source package.
Standard geometric inputs: extension of rational curve maps to proper curves,
Jacobian functoriality and Poincare reducibility; norm/pullback decomposition for
V4 covers; canonical-height comparison on a fixed elliptic curve; torsion-free
good-p-adic formal logarithm. None assumes an Arakelov upper bound.

Primary external contextual references:
Hanselman--Schiavone--Sijsling, arXiv:2005.03587 (the source gluing construction);
Laga--Shnidman, arXiv:2312.12965v2, sections5.3--5.4 (a known example of using an
actual Mordell-Weil group to identify an actual Ceresa section, not a theorem
identifying our present cycle).
