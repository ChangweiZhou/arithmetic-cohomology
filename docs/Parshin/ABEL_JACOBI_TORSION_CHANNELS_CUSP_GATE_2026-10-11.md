# Abel–Jacobi torsion incidence across a 2+1 separating node; cusp ramification no-go

**Research iteration:** 11 October 2026. **Destination:** codex/parshin-branch.  
**Scope:** new paper-level algebraic/geometric computations and a function-field no-go theorem. No new Lean geometric realization, complete arithmetic BMY theorem, or CI run is claimed.

## 0. Inputs, certification boundary, and decisions

This note combines the independent audit supplied on 11 October with the previous endpoint/Petri research, and then carries out two targeted calculations. The audit inspected codex/parshin-branch at fbf28c9 and codex/parshin-ramification at 9bbd431. In a fresh check the ramification head was confirmed as 9bbd431, including the cusp report. The latter reports 256 constrained cusp constructions, **zero** admissions, and best known-cofactor log ratio 0.7319338210109977 versus required 37/300. We did **not** replay those 256 samples in this iteration.

Prior **Lean-proved algebra, not yet geometric identification**:
- TangentSeparation (8bd2e007): actual matrix identities and mixed-block determinant, but no identification with variation of actual Abel–Jacobi integrals.
- EndpointJetContact (e4ee9358): endpoint coefficient identities, 5-adic example and coordinate-shift algebra.
- AbelJacobiContact (4ca6432e): rational-function cocycles, formal simple zeros and arithmetic unit-packet theorem; not actual relative Jacobian incidence.
- CuspStress (9bbd431): exact polynomial and local node-chart certificates, but not a kernel-verified global stable model, Hodge lattice, or arithmetic comparison.

The accepted negative tests are: unit higher jet does not bound lower-order contact; an s-dependent correction to a boundary coordinate is not invariant; infinitely many channels H_i=u_i h with units u_i do not constrain ord(h). The exact cusp-admission generator failed its sufficient gate, not the overarching number-field target. We retain the usual distinction between thickness D and reduced-node count, and between ordinary omega^2 and admissible omega_a^2.

The additions **in this note** are:
1. a same-family, good-reduction-at-5 calculation for representatives of all three torsion channel types;
2. the exact second-order *raw plumbing* principal part for an E–E channel and its Wronskian projection, explicitly distinguishing it from the still-unbuilt saturated relative incidence ideal;
3. a new rigorous rational-function-base-change obstruction to reducing the cusp construction's *geometric weighted* semistabilization cost, with a sharp polynomial example.

An exact SymPy regression accompanies this note as scripts/check_torsion_channel_iteration.py. It certifies rational coefficients and sample factorizations, not geometric theorems.

## 1. A single smooth, integral model for the three channels

Work at a characteristic-zero generic point with residue characteristic 5 (or over Z_5), with 2 and 3 invertible. Fix smooth good-reduction pointed curves

    M: y^2 = F(x) = x(x-1)(x-2)(x-3)(x-4),
       P_0 = W_0 = (0,0),
    E: z^2 = X(X-1)(X-2), O = infinity.

The five finite M branch points and infinity are distinct mod 5; F mod 5 is x^5-x with derivative -1. The E cubic has distinct roots mod 5. Choose M coordinate u=y near W_0; F'(0)=24 is a unit. Formal inversion and canonical differentials give

    x(u) = u^2/24 + 25u^4/6912 + O(u^6),
    alpha = dx/y = (1/12 + 25u^2/1728 + O(u^4))du,
    beta  = x dx/y = (u^2/288 + O(u^4))du,
    Wr_M(u) = (u/1728 + 25u^3/82944 + O(u^5))(du)^3.

In particular Wr'_M(W_0)=1/1728, a 5-adic unit in this coordinate/frame. Unlike the older model prod_{i=0}^5(x-i), this model has **good** reduction at 5. In the older bad-reduction model a leading ratio 15 was not a 5-adic unit; no rational-field unit comparison may be silently upgraded to a Z_5-unit comparison.

At E infinity take the standard odd coordinate v=-X/z, and let T=1/X. Then

    T = v^2-3v^4+O(v^6).

For E's two finite nonzero 2-torsion points at X=1,2,

    f_E=(X-1)/(X-2)=(1-T)/(1-2T)
       =1+v^2-v^4+O(v^6).

The linear coefficient is exactly zero and the quadratic coefficient 1 is a 5-adic unit. All statements are local exact algebra, not a claim that a relative Jacobian has been constructed in Lean.

The hyperelliptic smoothing has five M branch points away from the attaching W_0 and three E branch points away from O. The 28 differences of branch points on a smooth genus-3 hyperelliptic fibre therefore split as

    28 = binom(5,2) + 5*3 + binom(3,2) = 10 + 15 + 3.

Their compact-type 2-torsion specializations belong to J(M)[2] x E[2]. This classification requires the hyperelliptic admissible-double-cover degeneration; the integer census alone is not a construction of that family.

## 2. M–M: first plumbing obstruction s times a third-kind differential

Take M Weierstrass points W_1,W_2 (x=1 and 2). Their torsion relation is represented by

    f_M=(x-1)/(x-2),   (f_M)=2W_1-2W_2.

Its logarithmic derivative near W_0 is

    rho_12=dlog(f_M)=(-u/24-17u^3/1728+O(u^5))du.

Thus rho_12/Wr_M has leading scalar -72 after fixing the local-dualizing/Hodge frames; crucially **-72 is a Z_5 unit**. This is an integral version of the local simple-zero comparison for this *particular good model*, not a universal primitive trivialization.

For plumbing uv=s and fixed component data, the ratio f_M(s/v)/f_M(P) has first collar mismatch proportional to

    s * (dlog f_M/du)(P) / v.

Its class in H^1(E,O_E), paired with a nowhere-vanishing elliptic differential at O, has leading coefficient a unit times s rho_12(P). Moving the attaching point from u=0 to u=w gives rho_12(P(w))=-w/24+O(w^3). This is the *first-order* raw obstruction. Its congruence mod s^2 does NOT determine deep contact when ord(w)>=ord(s), as already shown in EndpointJetContact.

## 3. M–E: transverse already on the boundary, but a twister is required

For a nonzero 2-torsion section whose central specialization is

    t_ME = ([W_1-W_0], [O-E_1]) in J(M)[2] x E[2],

the boundary difference of R on M and S on E is, in compact-type multidegree-zero coordinates,

    [R-S]_{s=0} = ([R-P], [O-S]).

At (R,S,P)=(W_1,E_1,W_0), the E component determines S locally. In the M component, the first derivative in the variables (R,P) has columns eval_K(W_1) and -eval_K(W_0). With local parameters y at both branch points, the canonical evaluation vectors are

    eval(W_0)=(1/12,0),
    eval(W_1)=(-1/3,-1/3).

Their wedge is -1/36 (up to column sign), again a Z_5 unit. Thus the boundary equation of the M–E torsion incidence, after eliminating its movable endpoints, cuts the attaching-point Weierstrass locus **transversely**:

    G_ME mod(s) = unit * w.

This assertion is about the actual boundary difference map and its derivative. Extending G_ME as an intrinsic, integral, saturated relative-Jacobian incidence equation over the smoothing has *not* yet been done here.

**Mandatory multidegree/twister correction.** The naive divisor 2R_M-2S_E has special multidegree (+2,-2); it does not represent a section of Pic^0 of the separating fibre without correction. On a **regular thickness-one** total surface, if E_vert is its elliptic component,

    L_ME = O_X(2R_M-2S_E-2E_vert)

restricts to O_M(2R-2P) and O_E(2O-2S). Both become 2-torsion at the proposed central Weierstrass configuration. This explains the corrected central torsion class above. For a split thick node uv=pi^n with n>1, the normal total-space node has local Weil class group Z/n; E_vert is not generally Cartier, and -2E_vert is Cartier locally only when n divides 2. Work on a regular semistable resolution or with the compact-type Neron/Picard model before claiming an integral line or its order. Arbitrary rational changes of twister/frame must not be treated as arithmetic units.

## 4. E–E: the first collar mismatch is second order

For E_1,E_2 at X=1,2, the relation (f_E)=2E_1-2E_2 has expansion

    f_E(v)=1+v^2-v^4+O(v^6)

at the elliptic attaching point O. Hence the first-order M-side mismatch is zero. Substitute v=s/u in the collar:

    f_E(s/u)=1+s^2/u^2-s^4/u^4+...

Its **first nonzero raw principal part** is s^2/u^2. Pair with a genus-two holomorphic differential omega=a(u)du. By Serre duality,

    Res_{u=0} (a(u)du/u^2) = a'(0).

Thus the order-s^2 obstruction vector in the M Hodge dual is, up to the chosen overall frame/sign,

    s^2 * (alpha'(P), beta'(P)).

For E–E both endpoint tangent directions limit to the one-dimensional E tangent. Their M directions start at order s; the normalized second-kind differential on E has form (X+c)dX/z, and its evaluations at X=1 and 2 differ by the unit (1-2) after division by the elliptic differential. After eliminating those movable point directions, the surviving M-normal class is measured by the wedge with

    (alpha(P), beta(P)),

thereby producing the **candidate leading normalized coefficient**

    s^2 * unit * (alpha(P)beta'(P)-beta(P)alpha'(P))
      = s^2 * unit * Wr_M(P).

For the fixed integral model its Wronskian begins w/1728, with unit leading coefficient.

**Precise scope:** the local collar expansion, residue functional, and wedge identity are explicit. They do not yet show that a canonical saturated E–E incidence equation globally factors as s^2 h, because that requires (i) actual relative 2-torsion, (ii) the first nonzero cross-component endpoint tangent map on the same Hodge lattice, (iii) point-motion elimination without dividing by a nonunit, (iv) extension through thickness-n nodes. In particular one may not infer a new arithmetic length formula 2n+ord(h) from this raw Cech calculation. If normalization succeeds and gives a unit multiple of residual Petri, it adds no independent normal depth bound.

## 5. Cusp stress: a new rational-base-change no-go theorem

The separate cusp stress experiment uses P(M)=432M^4-1. Its retained-field score for the specified arithmetic family has shape

    (1/3) log P(M) - beta*S(M) + O(1),

where S(M)=sum_{p|P(M)} (1-gcd(6,v_p P(M))/6)*log p for p>=5. For beta=3, an adverse growing arithmetic sequence requires S(M)/log P(M)<1/9 asymptotically. The archived 256-attempt root-lifting generator had zero sufficient-gate admissions. This section tests a *different* proposal: force systematically low ramification by a rational function reparameterization M=phi(T).

**Theorem (geometric weighted cusp cost).** Let k be algebraically closed of characteristic zero and phi:P^1_T -> P^1_M a nonconstant rational map of degree d. Let c_1,...,c_4 be the four distinct roots of 432M^4-1. For each preimage t of one of those values, let e_t be its ramification index, and set

    S_geom(phi) = sum_{phi(t) in {c_i}} [1-gcd(6,e_t)/6].

Then

    S_geom(phi) >= (4/3)d+2,
    S_geom(phi)/(4d) >= 1/3+1/(2d).

If phi is polynomial, the stronger bounds hold:

    S_geom(phi) >= (7/3)d+1,
    S_geom(phi)/(4d) >= 7/12+1/(4d).

*Proof.* There are four distinct target values, so sum e_t=4d. Put R=sum(e_t-1) over their preimages. For every positive integer e,

    1-gcd(6,e)/6 >= 5e/6-(e-1),

because gcd(6,e)<=e. Summing gives S_geom >= (5/6)4d-R. Riemann–Hurwitz on P^1 gives R<=2d-2, proving the rational bound. For polynomial phi, infinity is totally ramified with index d, leaving at most d-1 ramification over finite values; hence R<=d-1 and the stronger bound. QED.

**Sharp polynomial example.** Take

    phi(T)=5T-110592T^5  (degree 5).

An exact polynomial factorization is

    432phi(T)^4-1
      =(110592T^4-1)^2
       *(5283615080448T^12-859963392T^8+48816T^4-1).

The first factor contributes four double zeros, the second twelve simple zeros. Therefore

    S_geom=4*(2/3)+12*(5/6)=38/3,
    S_geom/(4*5)=19/30=7/12+1/20.

So the polynomial inequality is *sharp*, not just a loose qualitative estimate.

**Sixth-power-free cofactor version.** Let phi be polynomial of degree d, factor 432phi^4-1=A(T)Z(T)^6 with Z extracting all complete sixth powers over k[T], and a=deg A. Since a zero of multiplicity e uses 6 floor(e/6) degrees in Z^6, and 6 floor(e/6) <=(6/5)(e-1), the finite ramification budget R<=d-1 gives

    a >= 4d-(6/5)(d-1) = (14d+6)/5,
    a/(4d)>=7/10+3/(10d).

Hence polynomial composition cannot yield a whole-value *polynomial identity* with sixth-power-free degree ratio approaching the arithmetic sufficient-gate ratio 37/300.

**Scope warning:** S_geom is a function-field branch divisor cost, not the finite-prime number-field sum S(M(t)). Exceptional integer specializations can have extra p-adic multiplicities not visible from polynomial-factor exponents. The theorem excludes low-cost *rational reparameterization identities* as a replacement mechanism, not every possible Diophantine integer sequence. It also does not prove end-to-end stable-model or number-field comparisons in Lean. Poles of rational phi may add Kummer cost; omitting them only makes this lower bound weaker.

## 6. Research decision and exact next producer

The three torsion channels demonstrably have different **raw orders** and twister requirements. What has *not* appeared is an independent scalar Cartier direction beyond residual Petri h.

The next finite geometric experiment is an actual relative Pic^0/2-torsion construction on the same completed smoothing, with an **intrinsic saturated incidence ideal** for representative M–E and E–E labels:
1. Make the multidegree-zero twister and thickness-n resolution explicit; identify integral Jacobian torsion sections.
2. Compute E–E's s-rescaled two-point tangent minor and the order-s^2 principal-parts class in a single integral Hodge frame, eliminating movable endpoints.
3. Compare saturated incidence ideals to the geometric residual Petri ideal **without assuming** they agree. Stop adding scalar detectors if both become units times h.
4. Preserve all unit-versus-rational comparisons. Nonunit factors must be recorded as actual vertical components, not discarded.
5. Do not repeat the 256 cusp-root generator or replace it with polynomial/rational reparameterization; the theorem above closes that particular whole-value route at the geometric level. Exceptional arithmetic constructions would need independently bounded exact S(M), not a plausible-looking sixth-power factor.

**Acceptance boundary:** no new relative-Jacobian geometric proof, global arithmetic control, or Lean kernel certificate is claimed by this note. The companion exact checker is deliberately limited to coefficients, 5-adic unit tests, and sample polynomial factorizations. The Riemann–Hurwitz bounds and the degree inequality are proved in the argument above, not inferred from that finite checker.

## References in this repository

- docs/Parshin/MECHANISM_TANGENT_SEPARATION_2026-10-10.md (endpoint response, conditional geometry).
- docs/Parshin/PETRI_CONTACT_NORMAL_FORM_2026-10-10.md (residual Petri normal form and formal arcs).
- docs/Parshin/PETRI_ARITHMETIC_JET_BRIDGE_2026-10-10.md (actual first-jet obstruction and truncated contact).
- codex/parshin-ramification: docs/Parshin/ABEL_JACOBI_CONTACT_2026-10-11.txt (44 Lean-audited algebra declarations).
- codex/parshin-ramification: docs/Parshin/CUSP_STRESS_2026-10-11.txt (205 algebraic Lean declarations, full retained-field ledger, 256/0 admission).
- User-supplied independent audit dated 2026-10-11: distinguishes verified algebra, unresolved geometry, and the failed cusp admission experiment.
