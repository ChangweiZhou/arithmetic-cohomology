# Depth-two continuation: the actual k=0 fibre, a nonhyperelliptic witness, and the orbit-selection boundary

## 0. Source state and claims

Reviewed live repository: `ChangweiZhou/arithmetic-cohomology`, branch
`codex/parshin-branch`, commit `5bd7f8b59ca95196436ba584d41d89666efd1d2b`.
The new `DEPTH_TWO_PACKET_20261016.txt` receipt reports 272 named theorems,
811 kernel-checked declarations and 54 focused compilation/audit entries.
It certifies the 576 supplied actual mod-four subgroups and their intersection
properties. It keeps their geometric realization, polarized quotient, descent,
the k=0 fibre and generic nonhyperellipticity separate. Equality with the entire
intrinsic packet is the reproduced Python calculation, not its Lean theorem.

This iteration makes three NEW calculations on that same packet:

1. The actual source at k=0 is a Fermat quartic. Its polarized Jacobian lattice
   gives a COMPLETE classification of potentially principal elliptic images
   under a multiplier-four quotient. There are 63 lines to test. On the supplied
   packet, 464 quotients are indecomposable, 72 split as an elliptic curve times
   an indecomposable surface, and 40 split as three elliptic curves.
2. The previously displayed K_* has an explicit exact period matrix. All its
   36 even theta constants are certified nonzero by rational outward intervals
   and a proved infinite-tail bound. Consequently this k=0 quotient is the
   Jacobian of a smooth NONHYPERELLIPTIC genus-three curve. The generic quotient
   on the packet-cover component through this point is nonhyperelliptic.
3. Ten explicit symplectic transformations fixing U pointwise generate three
   packet orbits of size 192; each contains both good and bad k=0 quotients.
   These transformations are NOT identified with the actual family monodromy.
   This is a warning against declaring the 464 good kernels to be a globally
   invariant subpacket. Actual monodromy/orbit selection is still required.

The first two conclusions use HLP's polarized Fermat realization, classification
of elliptic subvarieties of an isotypic Gaussian-CM variety, and the genus-three
Jacobian/thetanull criteria. The exact calculations check their concrete inputs.
No new Lean build, repository mutation, explicit generic target equation,
reconstruction square class, arithmetic field discriminant, node thickness,
full BMY score or value of the Ceresa coefficient is claimed.

## 1. Identify the ACTUAL k=0 polarized Jacobian

The source is the same family

    C_k: (k X Z-Y^2)^2=f0(X,Z),
    f0=(X^2+2Z^2)(X^2-8XZ-2Z^2).

The exact binary identity

    3 f0(X,Z)=4(X-Z)^4-(X+2Z)^4

identifies C_0, over a fixed algebraic extension, with

    A^4+B^4=C^4,
    A=X+2Z, B=3^(1/4)Y, C=sqrt(2)(X-Z).

The fixed bielliptic involution Y -> -Y becomes a coordinate-sign involution.
This fixes which degree-two elliptic subvariety is distinguished; the three
coordinate factors may be relabelled so that it is the first one.

Let O=Z[i], E=C/O, Q=(1+i)/2 and P=1/2. HLP, Section 4.1 and Proposition 15,
applied to E_j:y^2=x^3-x (A_j=0, B_j=-1), identifies the polarized Fermat
Jacobian with the quotient of E^3 by

    G=< (0,Q,Q), (Q,0,Q), (P,P,P) >.

Indeed the three cross coefficients in HLP's plane quartic vanish, the twisting
factor is nonzero, and their theorem identifies the principal polarization as
well as the abelian variety. A fixed quadratic extension in that theorem causes
no ambiguity over C. This is NOT an identification inferred from three equal
j-invariants. The constant extension here is used for a geometric test only;
no arithmetic extension is being added at zero cost to a stress row.

Use real coordinates (Re1,Im1,Re2,Im2,Re3,Im3), and let J be the direct sum of
three matrices [[0,1],[-1,0]]. Write

    h1=(0,0,1,1,1,1), h2=(1,1,0,0,1,1), h3=(1,0,1,0,1,0).

The source lattice and its Riemann form are

    Gamma=Z^6+(1/2)<h1,h2,h3>_Z,       E_Gamma=2J.

Gamma contains Z^6 with index eight, and 2J is integral and unimodular on it.
The physical first complex-coordinate line has lattice Z[i], with polarization
degree two. An explicit symplectic basis for Gamma is the column matrix

    T=[ 1  -3/2   0  -1/2   0    0  ]
      [ 0   1/2   0    0   0    0  ]
      [ 0   -1    2  -3/2   1   -1/2]
      [ 0    0    0    0   0    1/2]
      [ 0  -1/2   1  -1/2   0   -1/2]
      [ 0   1/2  -1    1   0   -1/2].

The checker proves that T is a full basis, T^t(2J)T=J, and that the distinguished
elliptic lattice becomes

    U=<e1, 2f1+e2>.

More explicitly, the old physical basis of this elliptic lattice maps to
(e1,3e1+2f1+e2); it has the same span U. Thus the existing packet is applied to
the correct MARKED polarized source lattice.

## 2. Reduce every possible principal elliptic factor to 63 lines

Since Gamma is commensurable with O^3, every elliptic subvariety is a rational
Q(i)-line in Q(i)^3. Represent such a line by a primitive vector r in O^3,
unique up to a Gaussian unit. Primitivity is with respect to O, not just Z.
Put

    n=N(r1)+N(r2)+N(r3).

The lattice Or on this line may enlarge inside Gamma. Let

    h=[Gamma intersect C r : O r].

Because Gamma is between O^3 and (1/2)O^3, h is 1,2 or4. Its exact value is

    h = #{t in O/2O : t r mod2 belongs to <h1,h2,h3> mod2}.

The induced polarization degree of that elliptic subvariety in the source is

    d=2n/h.                                                  (2.1)

### The index-four case is impossible for a primitive Gaussian vector

Let H be the eight-element binary glue subgroup. Direct binary calculation gives

    H intersect iH
      = {(a,a,b,b,c,c): a+b+c=0 in F2}.

If h=4, both r and ir modulo2 lie in H; therefore r modulo2 lies in H intersect
 iH. Every Gaussian coordinate of r is then divisible by 1+i. This contradicts
Gaussian primitivity. Hence

    h<=2.                                                    (2.2)

This finite parity identity proves the bound for ALL Gaussian vectors, not just
for the vectors subsequently enumerated.

### Why the finite search is complete

For a packet kernel K, the target lattice is

    Gamma_K=Gamma+(1/4) T K,

and its principal Riemann form is 8J in physical coordinates. If F is the source
elliptic subvariety with degree d, its image in the target has degree

    d' = 4d / |K intersect F[4]|.                             (2.3)

Every target elliptic subvariety is obtained this way from the connected
component of its preimage. Since F[4] has order16, a principal image requires

    d in {1,2,4}.

Equations (2.1)-(2.2) then imply n<=4. The complete search is therefore just the
primitive Gaussian triples with norm at most4, modulo the four units. It gives

    norm n   enlargement h   source degree d   number of lines
      1            1                2                3
      2            2                2               12
      4            2                4               48.

There are precisely 63 candidate lines; in particular there is no source
principal elliptic factor. For each line, the checker constructs its FULL
saturated integral lattice inside Gamma, verifies saturation by its minors,
enumerates its sixteen four-torsion points in the normal basis, and computes
(2.3) on all 576 existing packet kernels.

This search does not silently identify a mixed elliptic direction with one of
the three coordinate factors. The 60 non-coordinate candidates are included.

## 3. Complete k=0 ppav partition of the existing packet

The exact result is

    464: no principal elliptic subvariety;
     72: exactly one principal elliptic subvariety;
     40: exactly three principal elliptic subvarieties.

A decomposable principally polarized threefold contains a principal elliptic
factor. Hence the first 464 are geometrically indecomposable. The next72 are
an elliptic curve times an indecomposable principally polarized surface. The
last40 are products of three elliptic curves; their three principal directions
are also checked pairwise orthogonal.

These are counts of KERNELS in the supplied packet, not counts of pairwise
nonisomorphic curves. Geometrically isomorphic quotient ppavs can occur at
multiple kernels. The counts are also NOT normalized arithmetic orbit weights.

The displayed kernel from the preceding note,

    K_* = <f1, e2+2e3, 2f2+f3> mod4,

is position0 in the reproduced packet. It has no principal elliptic image.
An independent direct finite-set membership test verifies this for all63 lines.

For contrast, another intrinsic packet member is

    < f1,
      e2+2f3,
      2f2+e3+2f3 > mod4.

It has THREE principal elliptic images at k=0. Thus being in the packet is not
sufficient to keep the k=0 quotient indecomposable, even though the earlier cusp
argument works for every packet member.

### Mechanism: the two CM fibres behave differently

At an old cusp, the troublesome isotypic surface has Eisenstein CM and
polarization degrees (2,1). Inertness of2 in Z[zeta3] excludes mixed degrees
that are powers of2, which made the preceding all-cusp argument possible.

At k=0 all three factors have Gaussian CM; 2 is ramified in Z[i]. Mixed
primitive Gaussian directions DO have degrees2 and4. A 2-power quotient can
make them principal. The 63-line classification, not the inherited
product-splitting test alone, is required here.

This explains the local successes and failures without fitting them to any
height or BMY coefficient.

## 4. A certified nonhyperelliptic witness, not merely indecomposability

For K_*, the exact target lattice and its principal form admit a symplectic
basis with period matrix

    Omega_* = (1/8) [ 4+2i   5+i    6+2i ]
                    [ 5+i    8+2i   6+2i ]
                    [ 6+2i   6+2i  12+4i ].                  (4.1)

`period_certificate.json` gives both integral/rational lattice bases and their
change of basis. The checker verifies that the target lattice really is
Gamma+(1/4)TK_*, the form is8J, the new form matrix is the standard principal J,
and normalization of its A-period matrix gives (4.1). No floating-point lattice
recognition is used.

The three leading principal minors of

    16 Im(Omega_*)-I = [[3,2,4],[2,3,4],[4,4,7]]

are3,5,3. Hence Im(Omega_*)>I/16.

### Exact integer interval computation

For binary characteristics a,b with a.b even, evaluate

    theta[a;b](0,Omega)
       = sum_{n in Z^3} exp(pi*i*(n+a/2)^t Omega(n+a/2)
                            +pi*i*(n+a/2).b).

All36 even characteristics are used. The sum over [-8,8]^3 has4913 terms.
For z=2n+a, let X=8Re(Omega), Y=8Im(Omega). Each term is

    exp(-pi/32)^(z^tYz) * exp(pi*i/32)^(z^tXz)
             * (-1)^(n.b+(a.b)/2).

The implementation groups equal integer exponents and phases. It uses signed
integer endpoints scaled by2^128, with outward floor/ceiling after EVERY
arithmetic operation. Pi is enclosed by Machin's arctangent identity and exact
alternating-series remainders. Exp, sine and cosine are enclosed by Taylor
polynomials with explicit rational remainders. No floating-point arithmetic,
mpmath, interval-library oracle or numerical nonzero threshold is used.

For each characteristic, at least one component of the finite sum has
absolute value strictly greater than11/20, certified with integer endpoints.

The omitted absolute tail is less than1/1000. Indeed Im(Omega)>I/16 and each
one-dimensional shifted Gaussian sum is at most6, giving

    tail <= 216 exp(-pi*(17/2)^2/16)/(1-exp(-18pi/16)).

Using pi>3, exp(27/8)>16 and exp(867/64)>230400 makes this strictly less than
1/1000. The latter two exponential inequalities are themselves proved by
positive rational partial sums in the checker. The one-dimensional bound
follows by comparing a unimodal Gaussian sum with its integral plus two maxima.

Consequently EVERY even theta constant satisfies

    |theta[a;b](0,Omega_*)| > 11/20-1/1000 > 1/2.             (4.2)

The product chi18 is therefore nonzero. We already know the ppav is
indecomposable; the genus-three Jacobian theorem and the vanishing divisor of
chi18 now imply that it is the polarized Jacobian of a smooth NONHYPERELLIPTIC
genus-three curve.

This does not give an algebraic quartic equation or a minimal field of
definition. It does give a certified geometric witness at the actual k=0
fibre, not a conjecture based on small decimal theta values.

## 5. What globalizes, and what does NOT

The intrinsic packet cover of the smooth source locus includes k=0, since the
source is smooth there. Select a geometric point over k=0 whose kernel is K_*
in the explicit marked lattice above, and take its connected packet-cover
component. That component carries a universal kernel. The earlier all-cusp
proposition remains applicable to it.

At the selected k=0 point the ppav is the nonhyperelliptic Jacobian of Section4.
The nonvanishing locus of chi18 is open. Therefore the GENERIC ppav on this
component is also nonhyperelliptic. After the required Torelli/Serre
reconstruction and stable extension, the curve has smooth nonhyperelliptic
special fibre at this selected point. Its old four-cusp special fibres are
smooth by the preceding indecomposability proposition, whose geometric inputs
are retained.

The remaining issue is that this SAME component may contain other points over
k=0 with decomposable quotient. A single favorable point does not determine all
Galois conjugates or the normalized k=0 boundary contribution.

### An exact compatibility warning

Use the old normal-form W basis. For its four basis vectors and their six
pairwise sums, define the ten symplectic transvections

    T_v = I + v (Jv)^t mod4.

They preserve the symplectic pairing and fix U pointwise. Thus they preserve
the entire intrinsic packet. Their generated orbits are exactly:

    orbit size   indecomposable   one elliptic factor   three elliptic factors
       192             144                 8                     40
       192             160                32                      0
       192             160                32                      0.

Each orbit has both good and bad quotients at k=0. Hence no nonempty subset of
this packet that is invariant under ALL compatible U-preserving symplectic
actions can consist entirely of k=0-indecomposable quotients: invariance under
these ten already prevents it.

These transformations are NOT claimed to be the actual family monodromy or
arithmetic Galois generators. In particular the table does not prove a positive
bad-fibre proportion for the true global family. It proves why the local good
set of464 cannot simply be declared a new intrinsic globally invariant packet.
A smaller actual monodromy group might have an entirely good orbit, or might
not. That is now the decisive finite-action question.

## 6. Arithmetic status and next critical path

Changed:
- The k=0 polarized decomposition calculation is complete for all576 supplied
  packet kernels, including all mixed elliptic directions.
- K_* passes that local test and has certified nonzero chi18.
- Generic nonhyperellipticity is established on a specific packet-cover component
  through this point, at paper level with the standard geometric inputs.

Unchanged:
- There is no explicit generic replacement curve equation, reconstruction square
  class, field-of-moduli or stable-field discriminant calculation for this packet.
- The actual monodromy orbit of the selected point has not been identified.
- Decomposability of a special ppav does not determine node lengths. Neither72
  nor40 may be assigned an arithmetic thickness by analogy with the old target.
- The complete Petri/contact/boundary divisor on the new cover is not calculated.
- No positive lower absolute BMY score follows from f_cusp=0, from a favorable
  k=0 point, or from the nonzero theta constants. The upper/lower distinction
  from the existing formalization remains essential.

The next focused task is to identify the actual action on the new packet and
intersect its orbits with the certified k=0 good set, using the same global
kernel. The exact 576-coloring and explicit transvection control are supplied
so that this is no longer an unstructured search. If an actual orbit has no
bad point above k=0, reconstruct its curve and price its new contact and field.
If the actual orbit crosses the bad set, compute the genuine smoothing
parameters at those points before declaring a new boundary cost.

The old f_cusp=0 result is not reopened by this calculation. The new question
is how much of the remaining k=0 splitting a GLOBAL kernel can avoid.

## 7. Reproduction and sources

Run

    python run_checks.py

with Python, NumPy and SymPy. The supplied original packet checker is replayed
in a temporary directory and its output compared byte-for-byte. The new
k=0 checker generates complete line, lattice, subgroup and orbit certificates.
The theta checker uses only Python's standard library and exact integers or
fractions. All outputs are compared with their archived versions in a fresh
copy. Input and output hashes are retained in MANIFEST.json.

Primary external mathematical inputs:

- E. Howe, F. Leprevost, B. Poonen, Large torsion subgroups of split Jacobians of
  curves of genus two or three, arXiv:math/9809210, Section4.1, Lemma13 and
  Proposition15. The A_j=0, B_j=-1 specialization supplies the POLARIZED Fermat
  model and its marked coordinate elliptic factors. The same section recalls
  the dimension-three indecomposable-ppav/Jacobian theorem.
  https://arxiv.org/html/math/9809210
- R. de Jong, On the height of Gross-Schoen cycles in genus three,
  arXiv:1711.02990, Section8, especially Proposition8.1. The product of36 even
  theta constants is chi18, and its divisor on smooth genus-three curves is
  twice the hyperelliptic divisor. Only this criterion is used here, not a
  cycle-height bound. https://arxiv.org/html/1711.02990
- The Gaussian integers are Euclidean. Rational complex subspaces of a torus
  commensurable with (C/Z[i])^3 are classified by Q(i)-subspaces. Pullback of
  polarizations and degree scaling give (2.1) and (2.3). These elementary CM
  and polarized-lattice facts are explained above rather than inferred from
  matching j-invariants or theta approximations.

Project source: supplied `parshin_depth_two_packet_20261016.zip` and the live
`DEPTH_TWO_PACKET_20261016.txt` receipt at the pinned SHA. Its actual source
elliptic embedding, primitive symplectic normal form and four-cusp geometric
interpretation remain the stated inherited inputs.

No assertion uses the desired BMY inequality, an assumed small field cost,
a chosen cancellation coefficient or a Ceresa identification as a premise.
