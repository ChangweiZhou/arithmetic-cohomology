# Bidirectional iteration: reconstruction square classes and regulator accounting

## Scope

Repository snapshot: `ChangweiZhou/arithmetic-cohomology`, Parshin head
`9c64251093461626a63d0bdd0f8e38af746d6adb`; stress continuation
`ec796ff6e925db84ed314fd016c074ed16a85143`.

This note contains new exact algebraic deductions from the published gluing
formula and reconstruction scalar. No repository edit, Lean compilation,
new complete field discriminant, independent regulator-height upper bound,
or completed BMY score is claimed.

The stress report now computes the unmixed node lengths, the whole specified
degree-96 reconstruction field, and twenty smooth hyperelliptic reductions.
Its numerical periods and delta estimates are exploratory, not interval proofs.
The IndependentRegulator modules prove their explicit algebra and representation
theory; the actual cycle and an independent height estimate remain separate.

## 1. Source-derived progress

The source row is u=451080529, v=9184114578. The source moving separating
thickness is 14.166479126384344, and the target moving thickness is one quarter
of it. Their contribution to the score improvement is 42.49943737915303.
The full specified reconstruction field has degree 96 and normalized absolute
log discriminant 51.86416979789231. The verified new smooth-hyperelliptic
contact at twenty places over eleven rational primes is 17.26843612792635;
its quadratic-different contribution is the same. The source explicitly leaves
other stable models and certified metric errors open.

These numbers are repository results, not computations independently rerun in
this iteration. We use them only in labelled partial comparisons.

## 2. Exact simplification of the reconstruction square class

Let q be the same globally labelled quartic root as in the constructed candidate.
Set

```
r=q^2+2q-2
j=q^2+2q+10
p=q^2-10q-2
h=13q^4-8q^3+24q^2+16q+52
v2=7q^2+8q-8
v3=q^3+8q^2+10q+12
v4=q^4+2q^2-4q+2
R0=(q-2)*p*v2*v3*v4*h.
```

The source writes sigma=A(q)+i B(q). Its norm in the i-extension is C(q)^2,
where

```
C=9216*(q-2)^3*(q+1)^6*p^3*v2*v3*v4/(r^4*j^4*h^2).
```

Our exact factorization writes

```
A/C=S/D,  B/C=T/D,  D=j^10*h^5,
D=U^2+V^2, S=U^2-V^2, T=2UV.
```

Here U=3(q-2)v3*l16, V=2(q+1)^2*p*k16. The degree-16 polynomials l16 and
k16 are supplied verbatim in `obstruction_algebra.py`. The identities are
verified as polynomial identities, not numerical samples.

Define

```
s0=96*(q-2)*(q+1)^3*p/(r^2*j^7*h^4)
Z=s0*(U+iV).
```

Then the exact identity is

**sigma = R0(q) Z(q)^2.**

The script checks both the rational Pythagorean identity and C/D=R0*s0^2.
A second implementation, directly using the HSS scalar and the globally labelled
Mobius transformations, agrees with the inventory scalar exactly.
Consequently

**L(sqrt(sigma)) = L(sqrt(R0(q))).**

R0 is a squarefree polynomial of degree 16. This eliminates a large amount of
nonessential expression complexity, but it does NOT reduce the true field
ramification. Nor can one replace the actual Petri order by v(R0)/2 without
tracking the square witness and the canonical integral frames. The identity
v(sigma)=v(R0)+2v(Z) must be retained. For a specialized nonzero Z in a number
field its normalized logarithms sum to zero by the product formula.

The square norm of sigma is now explained explicitly: its square class descends
to Q(q), and norm to Q(q) squares that class. It is not evidence that sigma is a
square in L or that all prime-ideal orders are even.

## 3. A genuine alternative global gluing

Keep the source elliptic and genus-two factors, the globally labelled q, and the
same genus-two kernel line H. Change the identification of the elliptic
2-torsion with the genus-two quotient 2-torsion. In HSS Legendre coordinates
three representatives are alpha=-1,2,1/2.

For E:Y^2=X^3+9X the coordinate substitutions are respectively
X=3i*x, X=3i*(x-1), X=6i*(x-1/2). Their leading coefficients are -27i,-27i,-216i.
The genus-two Mobius normalization is unchanged. Thus the alternative scalar
is obtained from the ACTUAL HSS formula, with its leading coefficient included,
not by changing a sign at individual primes.

Let B0=(q-2)*v2*v3*v4 and define

```
Bplus=(5q-1-3i)
      *(q^2-(2+6i)q+6i)
      *(17q^2+(6+10i)q-8-2i)
      *(73q^2+(158+114i)q-176-66i)
      *(q^3-(5+5i)q^2-(16+10i)q-10-14i),
Bminus=conjugate(Bplus).
```

Up to an explicit nonzero constant and an explicitly retained square, the
three scalars have representatives

```
p*h*B0,  p*h*Bplus,  p*h*Bminus.
```

The exact constants, square factors and raw scalar factorizations are in
`gluing_variants.json` and `compare_variants.json`. They must not be omitted at
primes dividing their norms or denominators. B0,Bplus,Bminus are pairwise
coprime over Q(i). The norms of the pairwise resultants are:

```
B0/Bplus and B0/Bminus:
  2^102 3^134 5^10 11^6 17^18 19^4 73^10 281^2 1201^2
Bplus/Bminus:
  2^202 3^134 5^20 11^6 17^28 19^4 73^20 281^2 1201^2.
```

Outside these fixed primes, coefficient denominators/leading coefficients, and
the common divisor p*h, a zero of one primitive representative is not a zero
of the others. A safe exceptional set for this comparison is
{2,3,5,7,11,13,17,19,73,281,1201}.

### Independent check at the old obstruction prime 89

At the two already used global places q=18,z=65 modulo89, the Hensel lift has
q=2688 modulo89^2. Evaluating the actual scalars gives:

```
i mod89     sigma(-1)     sigma(2)     sigma(1/2), all modulo7921
34           5874          4741          4999
55           1691          4296          5147
```

The first column has order one. The two alternative columns are units. This
really removes these two quadratic ramification witnesses for one globally
defined changed gluing. It is not a claim that the alternatives have no other
ramification or a better completed score.

There are only TWO distinct absolute reconstruction-cost profiles among these
three labels. Bminus is conjugate to Bplus. The quotient of their retained
constants after conjugation is

```
((145668-341525i)/371293)^2.
```

All other factors in the scalar quotient are squares by construction. Therefore
the two alternative quadratic extensions are conjugate over Q(q); the ordered
Prym extension is preserved by this conjugation. Their absolute field
costs agree. It suffices to compute one new full reconstruction tower initially.

### Do not eliminate all costs by an unjustified parameterization

The source relation for rational q is k=N(q)/sqrt(Dsource(q)), with

```
Dsource=(q^2+2)*(q^2+8q-2)
 *(q^4-4q^3+8q^2+8q+4)
 *(17q^4+20q^3-24q^2-40q+68).
```

Dsource and R0 are squarefree of degrees12 and16 and have gcd1. The separate
double covers have genera5 and7. Their connected biquadratic fibre product has
28 branch points and genus25, by RH: 2g-2=-8+2*28=48. This is not a
nonexistence theorem or a claim about all alternative constructions. It shows
why simultaneously declaring k and sqrt(R0) rational is a new substantial
Diophantine condition, not a free simplification.

## 4. Mechanism: what reconstruction ramification actually pays for

Use an actual normalized double-conic stable chart at an odd unramified base
place, with Q=sqrt(tau)U and U^2=F, where the conic and branch data are smooth
units and m=v(tau)>=1. Do NOT replace tau by an arbitrary raw field coefficient.
The normalized hyperelliptic contact is m/2. The quadratic extension has
normalized tame different (m mod2)/2. Writing m=2r+epsilon gives

**H_local - (9/4)d_quadratic = r-(5/8)epsilon**

before multiplying by the common normalized logarithmic residue weight.

Thus a simple zero is overpaid by the permitted field contribution. High even
contact is not paid by quadratic ramification. This is an exact accounting
statement on the specified chart, NOT a uniform local contact bound. At the
twenty measured reconstruction places m=1, so the sum is
-5/4 * 17.26843612792635 = -21.58554515990794, as in the new repository report.

The product formula does not automatically bound r. It says the even scalar
part, its poles and its archimedean values must be compared globally. The
squareclass simplification in section2 makes that separation explicit, rather
than hiding the even orders inside a degree-24 field norm.

## 5. Connect the regulator to the SAME stress family

The source and replacement in this test are bielliptic, not generic Ciani
curves with three elliptic factors. Let V=H^1(E) and P=H^1(B), of ranks2 and4.
The involution acts as +1 on V and -1 on P. Hence

```
( wedge^3(V+P) )^+ = V tensor wedge^2(P)      (rank12).
```

The invariant Lefschetz part is V tensor theta_P (rank2). Consequently the
primitive invariant part is

**V tensor wedge^2_0(P), of rank10.**

For a symplectic basis of P, contraction c has c(theta_P)=2. The explicit
primitive projector is x -> x-c(x)*theta_P/2. Its square equals itself and its
rank is5; tensoring by V gives rank10. These matrix identities were checked.
This is the correct cohomological target for comparing the two primitive
Ceresa classes under the constructed isogeny. It is not the rank8 triple-
elliptic target already formalized for Ciani curves.

The two cycles must still be constructed/compared in that motive. Isogeny of
Jacobians does not identify their Ceresa cycles. No independent regulator
upper bound follows merely from this rank calculation.

Using the existing three-type Gross--Schoen local formula, the measured removed
separating term contributes -10.624859344788257 to its finite account, while
the new smooth contact contributes (7/3)*17.26843612792635. The known change is
therefore +29.668158287039894. Old hyperelliptic places, other boundary places,
and archimedean contributions remain a signed remainder. This is not a value
of the global cycle height. Its purpose is to put BOTH experiments on the same
cycle-height account with the correct signs.

## 6. Next executable steps

1. Generate the alternative alpha=2 quartic for the existing q and field L,
   using the displayed actual elliptic-coordinate change and leading scalar.
   Reuse the existing full-field scripts with the new sigma; do not duplicate
   the already completed old-field calculation. Price its new primes and all
   conjugate places before claiming a global saving. The alpha=1/2 field-cost
   computation is redundant by conjugacy.
2. Complete one-sided boundary and metric enclosures for the existing candidate.
   The newly computed moving-node saving and full field cost must not be listed
   as missing again. Remaining models at2,3 and the specified exceptional charts
   plus rigorous analytic errors are still real obligations.
3. On the mechanism side, realize and compare the two projected Ceresa classes
   in the SAME rank10 motive. Test for an actual relation or independent height
   estimate. The finite +29.668 contribution and its signed remainder provide
   a concrete normalization test. Do not import the Picard elliptic-height
   theorem into these different curves, or assume the Ciani rank8 decomposition.

## Sources

Pinned repository files:
- docs/Parshin/SPLIT_FIRST_NEXT_MILESTONE_2026-10-12.txt
- docs/Parshin/sources/split_first_milestone_20261012/inventory.gp
- scripts/genus3_gluing_formula.py
- scripts/run_genus3_split_first.py
- RequestProject/Parshin/IndependentRegulator/LocalLedger.lean
- RequestProject/Parshin/IndependentRegulator/CianiCharacters.lean

All at commit9c64251093461626a63d0bdd0f8e38af746d6adb of
https://github.com/ChangweiZhou/arithmetic-cohomology .

External mathematical inputs:
- Hanselman--Schiavone--Sijsling, gluing formulas and central twist,
  https://arxiv.org/abs/2005.03587 .
- Ritzenthaler--Romagny, genus-two Prym construction,
  https://arxiv.org/abs/1612.07033 .
- Robin de Jong, On the height of Gross--Schoen cycles in genus three,
  https://arxiv.org/abs/1711.02990 , Sections4,5,8,9.
- Laga--Shnidman, Ceresa cycles of bielliptic Picard curves,
  https://arxiv.org/abs/2312.12965 . Its special-family height theorem is not
  asserted for this stress family.
