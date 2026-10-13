# Double squeeze: a nonzero source regulator channel and the remaining 17-adic branches

## Scope and source boundary

Reviewed Parshin head: `770fadc07643333fe84dda13309c629a9a5a9c4d`.
The repository reports 117 named Lean theorems and 95 reproduced checks for the
preceding elliptic sections/denominator calculation. That receipt explicitly
keeps the Prym realization, cycle extraction, section-space interpretation and
proper stable-model arguments outside its Lean certificates.

The present note gives NEW paper-level deductions, supported by two executable
checkers. No Lean build, repository mutation, full BMY score, numerical regulator
coefficient, or new number-field discriminant is claimed.

The main front result is for the SOURCE family, not automatically for its
replacement over the larger reconstruction field:

    Q_e(C_k) = c R1 in E_eta(Q(z,k)) tensor Q, for some fixed c in Q, c != 0.

Its proof uses actual functoriality of the earlier allowable-Prym and Richelot
constructions, a family automorphism, and an independent Frobenius divisor
calculation. It does not set the coefficient by fitting a height or a BMY term.
The precise rational coefficient c is NOT determined. In particular the finite
congruence below is not used to claim c=2 or c=-2.

The back result resolves the two formerly exceptional root labels over 17.
They have smooth hyperelliptic stable reduction, not additional nodes. Four
actual degree-two places are accounted for; the raw scalar orders are 7 and -13,
but their normalized canonical contact is 1 after quadratic ramification.

## 1. Actual source, Prym and extraction

Normalize the source geometrically as

    C_k: (k X Z-Y^2)^2=f0(X,Z),
    f0=X^4-8X^3 Z-16X Z^3-4Z^4.

Let K=Q(z,k), with

    k^2=-z(z^2+144)/(z^2+16),  eta=3(z^2-48),  kappa^2=eta.

The source's genus-two factor is

    B_z: W^2=k A_z(x) R_z(x),
    A_z=((z-4)x+8)(4x+z+4),
    R_z=(z+16)x^4+8(z-4)x^3-48x^2+16(z+4)x-4z+64.

We write B=Jac(B_z), and E:y^2=x^3+9x. The actual source elliptic quotient
has quartic equation e^2=f0(x,1); an explicit isomorphism to E is

    X_E=(e+x^2-4x)/2,
    Y_E=(e+x^2-4x-8)(1-x/2)+10.

It sends infinity-plus to O and infinity-minus to T=(4,-10).

The previous geometric construction supplies a symmetric endomorphism e_B of B
with e_B^2=[2], and the symmetric rational divisor

    D_e=((1+e_B)^*Theta-3Theta)/2,
    Theta.D_e=0,  D_e^2=-4.

Theta is based at the rational Weierstrass point r1=-8/(z-4). These are the
actual Richelot/endormorphism inputs from the preceding source note; they are
not re-inferred here from point counts. Their differential is

    e_B^*=-N_z/kappa,
    N_z=[[-2z,z-12],[2z+24,2z]].

For the actual split-first map f=(f_E,f_B):J(C_k)->E x B, of polarization
multiplier two, define j=f o [P -> 4P-K_C]=(u_C,v_C), and

    Q_e(C_k)=(1/64) (u_C)_*(v_C^*D_e) in Pic^0(E) tensor Q.

This is the existing cycle extraction, not a newly chosen point. The point is
anti-invariant under kappa-conjugation and hence belongs to the eta-quadratic
elliptic twist after descent. The preceding section-space result is

    E_eta(K) tensor Q = Q R1 + Q R2,
    E_eta: Y^2=X^3+81(z^2-48)^2 X,
    R1=(-144z,108k(z^2+16)),
    R2=(-9216z^3/(z^2+48)^2,
        -864kz(z^2+16)(z^4-32z^2+2304)/(z^2+48)^3).

We use that paper-level rank calculation, not an assertion about the group over
an arbitrary enlarged reconstruction field.

## 2. Descent of the SOURCE extraction through the ordered-Prym quadratic

The extra ordered-Prym parameter satisfies

    t^2=16(z-4)^2/(z^2+16).

Write

    F_t=x^2-(4+t)x+z/2+2(z-4)/t,
    G_t=F_{-t}.

The allowable-cover construction for f=F_t, g=-G_t, h=2kXZ has coordinates

    x1*x2=f,  x2^2+x1*x3=h,  x2*x3=g.

Replacing t by -t changes (f,h,g) to (-g,h,-f). There is an actual isomorphism
of the allowable covers, with identity on the normalization C_k,

    (x1,x2,x3;X,Z) -> (-x3,x2,-x1;X,Z).

Its determinant on the three x-coordinates is -1. In the inverse-matrix
quadric-net construction of the genus-two discriminant double cover, the base
parameter is unchanged and the ordinate is multiplied by -1. Thus, with the
shortened genus-two equation used here, the two induced source-to-Prym maps
differ by the hyperelliptic sign. This follows from functoriality of the
allowable-Prym/discriminant construction; the actual coordinate transformation
and net identities, rather than equality of invariants alone, specify it.

Since D_e is symmetric, its pullback to C is unchanged. Consequently Q_e is
invariant under t-conjugation. Under kappa-conjugation, D_e changes sign modulo
symmetric Picard torsion, which is two-primary. Therefore after rationalization
Q_e descends to E_eta(K).

For integral specialization statements one may clear a power of two throughout:
D_e has denominator two; the canonical extraction has denominator 64; the
remaining symmetric Picard ambiguities and the t/kappa descent groups are
2-primary. No odd denominator is introduced by this descent argument.

The original arithmetic equation with u,v, k=v/u, differs from this normalized
source by the involution twist Y -> Y/sqrt(u). Its deck involution changes the
Prym map by sign and preserves D_e, so the same extracted point descends across
this twist. This does not assert that the two CURVES have the same stable model.

## 3. A family symmetry removes the second section direction

Over Q(i), the map

    (z,k;X,Y,Z) -> (-z,-ik;-2Z,(1+i)Y,X)

is an isomorphism C_k -> C_{-ik}. It preserves eta and we choose kappa unchanged.
On the elliptic quotient it acts by

    (x,e) -> (-2/x, 2i e/x^2).

The differential dx/e is multiplied by -i. Hence its induced map on Pic^0(E)
is [-i]; any translation caused by the chosen origin is immaterial on degree-zero
classes (and cancels in the canonical degree-four map).

The corresponding genus-two isomorphism is, up to the hyperelliptic sign,

    (x,W) -> (-2/x, 2(1+i) W/x^3),   B_{z,k} -> B_{-z,-ik}.

The exact sextic identity is

    x^6 A_{-z}(-2/x) R_{-z}(-2/x) = -8 A_z(x) R_z(x).

This is the isomorphism induced by the SOURCE construction, not an unrelated
isomorphism between two sextics. To see its functorial origin, put F0=F_t(0),
G0=G_t(0), so F0 G0=-4, and t'=-t(z+4)/(z-4). Then

    x^2 F_{-z,t'}(-2/x)=4F_{z,t}(x)/F0,
    x^2 G_{-z,t'}(-2/x)=4G_{z,t}(x)/G0.

On allowable-cover coordinates use the diagonal factors

    c1=4/((1+i)F0), c2=1+i, c3=4/((1+i)G0).

They satisfy c1 c3=2i and determinant 2i(1+i), while (X,Z)->(-2Z,X).
The quadratic net changes to (4q3,-2q2,q1), so

    4q3-4T q2+T^2 q1 = T^2(q1+2(-2/T)q2+(-2/T)^2 q3).

This gives the stated genus-two base-coordinate transformation, including its
ordinate scaling after the already-tracked shortening. It sends r1 to r2 of
the new curve; the two symmetric theta representatives differ by 2-torsion,
and coincide rationally.

On differentials let J=[[0,1],[-2,0]]. The exact intertwining relation

    N_{-z} J=J N_z

shows that the primitive divisor D_e is preserved under this correspondence
(and the isogeny differential is faithful in characteristic zero). Consequently

    Q_e(-z,-ik)=[-i]Q_e(z,k).

The previously constructed sections have OPPOSITE covariance:

    R1(-z,-ik)=[-i]R1(z,k),
    R2(-z,-ik)=[ i]R2(z,k).

Writing Q_e=aR1+bR2 with rational constants, the covariance gives
2i*b*R2=0. Independence/non-torsion of R2 forces b=0. We have proved

    Q_e=c R1, c in Q.

Nothing yet in this argument says c is nonzero. The next calculation supplies
an independent nonvanishing test on the ACTUAL extracted divisor.

## 4. A Frobenius divisor detects the actual component

Use the finite parameter point

    p=43, z=2, k=21, kappa=13.

All source/Prym/Richelot denominators and curve smoothness exclusions are units.
The ordered-Prym quadratic t^2=29 is nonsplit over F43, but its sign descent
was handled above. The endomorphism on the source Prym nevertheless descends,
since signs cancel in f_B^dagger e_B f_B.

Two independent computations (enumerating the plane curve directly, and
counting lifts over the elliptic quotient) give

    #C(F43)=44,       #C(F43^2)=2104,
    #E(F43)=44,       #E(F43^2)=1936,
    #B_z(F43)=44,     #B_z(F43^2)=2018.

Thus the source Prym Frobenius polynomial is

    P_B(T)=T^4+84T^2+43^2.

It is irreducible over Q and ordinary. Writing F for Frobenius and V=43/F,
Cayley-Hamilton gives

    (F+V)^2=[2]

on the Prym. Tate's endomorphism theorem implies that the F43-endomorphism
algebra is the degree-four Frobenius field. Its Rosati-fixed field is Q(sqrt2).
The descended RM endomorphism on the source Prym is therefore +(F+V) or
-(F+V). The sign is immaterial for nonvanishing. On the elliptic factor,
F+V=[0], since its trace is zero. Consequently the symmetric endomorphism

    S=f_B^dagger e_B f_B on J(C)

is +(2F+2V) or -(2F+2V), on the entire Jacobian. Here the factor two follows
from f_B f_B^dagger=[2]. It is not fixed by fitting a point or a height.

As a further exact control, the Cartier matrix of the displayed B_z is

    [[40,14],[21,3]] modulo43,

which equals the earlier explicit RM differential at z=2,kappa=13 and squares
to 2I. This check is NOT used as a replacement for Tate/endomorphism equality
in positive characteristic, where differentials alone are not faithful.

### Symmetric Poincare-line computation

For a canonical degree-one base class e0=K_C/4, the principal Poincare bundle
pulled back to C x C has class

    e0 x C + C x e0 - Delta.

Pulling it back along (id,F) gives the symmetric line associated to F+V:

    i_e0^* L_(F+V) = (p+1)e0 - sum_{P in C(Fp)} P.

The fixed-point intersection is reduced because the differential of Frobenius
is zero. To compare this directly with the canonical extraction, write
j=([4] f_E i_e0,[4] f_B i_e0). A symmetric divisor pulls back under [4] by
16, and pushing a degree-zero divisor class on E under [4] multiplies it by4.
These factors cancel 1/64. Thus Q_e equals the push to E of
i_e0^*f_B^*D_e, in Pic^0(E) tensor Z[1/2]. Formulas may be interpreted after
clearing powers of two; symmetric
Picard and base-class ambiguities disappear in the odd-primary component.
This is the same type of ACTUAL Frobenius-correspondence calculation used in
finite-field shadows of modified diagonal cycles, not a numerical cycle-height
comparison.

The degree-two source cover has K_C=pi^*O_E(infty_plus+infty_minus). Hence
pi_*e0=(O+T)/2, where T=(4,-10). Set

    S1=sum_{P in C(F43)} pi(P) in E(F43).

The exact direct enumeration gives

    S1=(10,31), order22;
    T=(4,33), order11;
    4S1=(17,11), order11.

Therefore the projected Frobenius divisor is

    (44/2)T-S1 = -S1.

Since S=+/-2(F+V), the odd-primary part of the actual D_e extraction is
-2S1 or +2S1. In particular it is a nonzero power-of-two multiple of S1. Clearing the canonical factor 1/64 and
the denominator in D_e does not kill its order-eleven component.

### Why this proves generic nonvanishing, not just a nonzero torsion reduction

We do NOT argue that a nonzero reduction of an arbitrary point implies infinite
order. Here we already know the relevant function-field torsion: after adjoining
kappa the elliptic curve is the constant E9. A torsion section is a constant
map on the geometrically connected parameter cover. Anti-kappa invariance
requires P=-P, so the torsion of E_eta(K) is at most E9[2](Q). It is 2-primary.
The actual extraction has an integral representative after clearing only a
power of two, and the preceding descent extends over this good prime.

If Q_e were zero in E_eta(K) tensor Q, that representative would be 2-primary
torsion, as would its good reduction. The nonzero order-eleven shadow contradicts
this. Thus c != 0.

This proves, at paper level using the named geometric inputs,

    Q_e(C_k)=c R1,  c in Q^x.

The exact number c is not determined. The accidental equality S1=R1 at this
finite parameter point is a consistency check ONLY: it does not determine c
from a congruence modulo11.

## 5. Consequences and explicit remaining front gap

The prior independent height calculation now applies to the ACTUAL source
elliptic extraction:

    hat h(Q_e(C_k)) = c^2 h(z)+O(1)
                    = (2c^2/3) h(k)+O(1).

The constants depend on the fixed correspondence normalization, not on k.
At the original arithmetic row R1 is non-torsion by the previous 17-adic
formal-log argument. The generic correspondence relation specializes on the
smooth open containing that row, so its source elliptic component is nonzero.

This is not an upper bound for the full Ceresa/Gross-Schoen height. It does not
identify the target replacement's extracted point or the remaining rank-eight
component. It does not justify choosing c so as to cancel a BMY coefficient.
The next front task is the exact normalization of c, followed by the actual
target comparison. We no longer need to posit that the source extraction merely
happens to land in the same elliptic group as a convenient non-torsion section.

## 6. Back: finish the J labels at17

The old arithmetic row is u=451080529, v=9184114578. The q parameter, all root
labels, and raw HSS coefficients are unchanged. At17 the only unresolved labels
were q0=-1-3i and q0=-1+3i. Both signs i=4,13 modulo17 must be retained.

Put m=q-q0. The source equation w(q)=k^2 gives an unramified quadratic residue
field

    F17[t]/(t^2-3),  t=m/17 modulo17.

This accounts for one degree-two prime for each (i,q0) label: four primes in L,
combined normalized weight 8/24=1/3. The checker derives t^2=3 from the actual
source value v/u, not from a freely chosen local arc.

Use the previously derived integral quartic charts:

    q0=-1-3i: substitute x=mX,y=mY and divide by m^6;
    q0=-1+3i: substitute x=X/m^2,y=Y/m and multiply by m^12.

Write each normalized quartic as a X^4+H2(Y,Z)X^2+H4(Y,Z). Set

    Q=2a X^2+H2, G=H2^2-4a H4.

Actual arithmetic substitution modulo17^2, including the first m-jet, gives
G divisible by17 with exact order one. For each of the four places:

* Q mod17 is a nonsingular conic;
* (G/17) mod17 is squarefree of degree four in Y/Z;
* its roots avoid the ramification divisor of the conic projection.

For example i=4 and q0=-1-3i gives

    Q=9X^2+9Y^2+6Z^2,
    G/17=(1+15t)Y^4+(12+10t)Y^2 Z^2+(4+9t)Z^4,
    t^2=3.

The other three explicit rows are recorded in check17_results.json. Polynomial
gcds are computed in the actual residue field, not just over its prime subfield.

The raw HSS scalar has order7 on the minus label and order-13 on the plus label.
These match the earlier maximal-order inventory. They are NOT the canonical
Petri orders. After the retained chart normalization, divide sigma by m^6 or
m^-14 respectively; the resulting square-class parameter has order one.
The original curve-involution twist has order-4 or-2, with a unit leading
coefficient at17. Thus it requires at most an unramified unit square root
besides the already included coordinate scaling.

Over the already-priced reconstruction quadratic the model

    Q=sqrt(tau) U,  U^2=G/tau,

with tau the normalized order-one scalar, is a smooth weighted complete
intersection: the nonsingular conic double cover has eight distinct geometric
branch points. Adjunction gives its canonical O(1) and the usual Petri matrix
has coefficient sqrt(tau) times a unit. It is a smooth hyperelliptic stable
fibre, with no nodes and contact one in the ramified uniformizer.

Therefore

    D0'=D1'=0 on the four newly resolved places,
    H_selected=log(17)/6,
    reconstructionDifferent_selected=log(17)/6.

That different was ALREADY in the complete degree-96 inventory. It is not a
new charge to the old score. The selected contact-minus-field entry is
-5log(17)/24, but this is not the entire ordinary score.

Combining with the previous four labels gives the now COMPLETE denominator
fibre at17:

    D0'(17)=0,  D1'(17)=7log(17)/12.

Both denominator primes17 and90040339 now have complete nodal budgets. Their
combined boundary contribution is exactly 7(log17+log90040339)/12, not merely
a lower bound. The prior negative boundary subtotal is unchanged; the newly
resolved labels add contact, not nodes. Fixed2/3 models, other exceptional
charts, and rigorous metric errors remain open.

## 7. Verification and sources

Run:

    python check17.py
    python check_front.py

The first script performs70 exact arithmetic/field/chart checks. The second
performs81 exact symmetry, point-count, group-law and polynomial checks,
including independent enumeration of the44 source points overF43. Counts are
computational assertions, not counts of new geometric theorems.

The scripts use the previous actual HSS scalar/formulas from the source archive.
`finite_shadow.py` implements exact finite fields and the elliptic group law.
No symbolic equation is verified by floating-point sampling.

Mathematical inputs outside these programs:

* Ritzenthaler--Romagny, On the Prym variety of genus3 covers of genus1 curves,
  Theorem1 and Sections2--3, https://arxiv.org/html/1612.07033 . We use the
  functorial allowable-Prym/quadric-net realization and track its coordinate maps.
* Tate, Endomorphisms of Abelian Varieties over Finite Fields, Invent.Math.2
  (1966),134--144, https://eudml.org/doc/141848 . Used to identify the commutative
  finite-field endomorphism algebra; not replaced by a differential test.
* Laga--Shnidman, Ceresa cycles of bielliptic Picard curves, Section2.2,
  https://arxiv.org/html/2312.12965v2 . Related Frobenius-correspondence method;
  its Picard-family height theorem is NOT applied to our different family.
* Previous attached Richelot construction, section-space proof, canonical-cycle
  normalization, actual HSS maps and field inventory, at the pinned repository.

The paper-level descent and line-bundle arguments are written out above. They
require the same genuine geometric realizations as the existing project; they
are not claimed to have been newly verified inside Lean. No BMY upper bound is
used at any step of the front argument or to choose the stable model on the back.
