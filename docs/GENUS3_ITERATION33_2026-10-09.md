# Iteration XXXIII — simultaneous square contacts in a Ciani family

Input: the human-supplied XXXIII chat text. Its formulas are transcribed in
`docs/Parshin/sources/iteration-thirty-three/USER_FORMULAS.md` with hashes.
The subsequently supplied `parshin_genus3_iteration_xxxiii_sources.zip`
adds the original TeX, PDF and exact verification script; these are archived
unchanged with SHA256 provenance.

## Actual producers

`FamilyAlgebra.lean` defines the genuine two-parameter quartic equation and
its Ciani coordinate transform X=u+v, Z=u−v, Y=w. It proves the coordinate
identity, both principal-minor identities, and the actual matrix determinant
`16P`. The five displayed specialization identities are proved over every
commutative ring, including the simultaneous squares P=U² and M=V².
For every integer t≥2, it proves all five factors are positive.

`Jacobian.lean` computes the actual univariate derivatives in each homogeneous
coordinate, then proves that simultaneous vanishing forces all coordinates
to be zero when A,C,H,P,M are nonzero. The proof handles every coordinate
support case by explicit elimination. It instantiates nonvanishing for
every integer t≥2 over every characteristic-zero field. Thus the absence
of projective critical points is an actual equation-level theorem, not a
consequence of an assumed discriminant formula. Conversion into a smooth
projective scheme, its genus and nonhyperellipticity are not newly implemented
by this module.

`FactorDegrees.lean` proves the natDegrees 47 and 31 of the actual rational
polynomial products. It also identifies the specialization of the explicit
factorized discriminant candidate with 2^28 times the thickness polynomial.
The candidate is **not** defined to be the primitive ternary discriminant.
The reduced-support polynomial retains the reported generic node weights;
its degree is not asserted to equal an already-constructed stable boundary.

`FamilyAlgebra.lean` also proves the completed-square identity, its restriction
to the original equation and invariance under Y↦−Y. This genuinely produces
points of the displayed quartic-cover equation from points of the plane
quartic. It does not assert the global quotient universal property.

`EllipticModel.lean` constructs an actual Weierstrass model

    y² = x³ − 2c x² + (c²−4)x.

It computes c4=16(c²+12) and Δ=256(c²−4)², constructs its IsElliptic instance
when c²≠4, and proves its actual mathlib j-invariant is
16(c²+12)³/(c²−4)². It proves c−2=P/H, c+2=M/H, and denominator factorization.
It also constructs an explicit open-chart map from the normalized quartic
`y²=x⁴+cx²+1` to this cubic, checking its equation by algebra. The completed-
square cover has coefficient H, so normalization may require adjoining a
square root of H. The global Jacobian identification and its twist descent
are not silently inferred from this open-chart map or from the j formula.

`PoleValuation.lean` derives the exact rational valuation identity

    v_p(j-expression) = v_p(16) + 3v_p(c²+12) + 4v_p(H)
                         − 4v_p(U) − 4v_p(V).

It proves v_p(16)=0 for every prime p≥7, and derives each isolated-pole formula
−4v_p(U) or −4v_p(V) from explicit local unit hypotheses. It also proves the
field-level noncancellation certificate c²+12=16 at P=0 or M=0 whenever H is
invertible, and proves the specialized Weierstrass model is elliptic for all
integer t≥2.

`Chebyshev.lean` constructs the general pair recurrence and proves Cassini's
identity and both simultaneous-square identities for every index over every
commutative ring. For all integer t≥2, it proves strict positivity and growth
of the recurrence and positivity of all five specialized factors for every
index j≥1. The first member is identified with the initial cubic parameter.
It proves the boundary coupling M−P=4H, the exact third-member parameter at
t=−1, and its exceptional quartic/conic-factorization identities. Tangency
and tacnode classification are not inferred solely from these identities.

The source's Ciani normalization was checked against the primary publication:
[Lachaud–Ritzenthaler–Zykin, Proposition 3.1.1 and Example 3.1.2](https://arxiv.org/pdf/0802.4017).
It gives discriminant weight 36 and the Ciani expression with factor 2^40.
Lean proves the actual algebraic substitution into that expression with the
2^36 coordinate weight cleared. This literature check does not implement
that general discriminant theorem or identify an actual resultant in Lean.

`PrimeUnits.lean` removes the pole corollaries' supplied unit hypotheses.
It proves the integer certificates U²−(t−2)H=1, V²−(t+2)H=1,
V²−U²=4H and N=U²V²+16H². For every prime p≥7 dividing U or V, it
proves H, the opposite square-root factor and N have no p divisor.
It transports these actual integer facts to rational valuations and proves
both pole formulas for every integer t≥2, with no local-unit premises.
These formulas are for the computed rational j-expression of the constructed
Weierstrass model; the global quotient-Jacobian identification remains open.

## What remains unproved

* Identification of the factorized candidate with the actual primitive
  ternary resultant/discriminant, including normalization.
* The generic 2,2,1,4,4 node census and its local smoothing thicknesses,
  especially intersections of discriminant components.
* Scheme-level smooth projective curve, genus-three and nonhyperelliptic
  realization from the already-proved homogeneous Jacobian criterion.
* The global involution quotient, its Jacobian and the necessary twist descent.
* Identifying the computed rational j-expression with the quotient Jacobian
  over the original ground field (the integer prime-unit derivation itself
  is now proved).
* Potential multiplicative reduction and stable-model/conductor comparisons.
* The general hierarchy's polynomial-degree and squarefree-degree bounds,
  its scheme realization, and the source's arithmetic progression/finite
  node-cost theorem. The general algebraic recurrence and positivity are
  proved, but these stronger conclusions are not certified by finite samples.
* Hodge-height compensation and any arithmetic BMY conclusion.

The old 14d+12 theorem has a fixed-pencil ramification-profile scope. The new
family varies a second coefficient and does not satisfy that fixed-pencil
setup. We do not treat 31 versus 47 as a contradiction of that theorem or as
an arithmetic counterexample. It gives genuine simultaneous square contact
in actual parameter polynomials; its arithmetic significance still requires
the missing model and height comparisons.

## Verification

Run `python3 scripts/check_genus3_iteration33.py`. The gate freezes local Lean
imports, transcribed source input, Lake configuration and compiler wrappers;
scans for forbidden proof shortcuts; checks all declarations, including
private and generated ones, in all seven new modules; and recursively permits
only propext, Classical.choice and Quot.sound. Focused build evidence and
input/log hashes are in the adjacent receipt and compiler log. No numerical
sampling or external CAS is used as a substitute for a Lean proof.

Final focused verification: **3,112 Lake jobs succeeded; all 152 declarations
in seven producer modules passed the private-import kernel audit**. The nine
local Lean source files, original source material, configuration and compiler
wrappers remained hash-identical throughout the gate. No forbidden proof
escapes were found; recursive axioms were exactly propext, Classical.choice
and Quot.sound. This is not a fresh full-repository build. The original
SymPy verification script was inspected and archived but not rerun because
SymPy is unavailable in the installed system/bundled Python runtimes. Its
finite samples are not claimed as newly verified general theorems.
