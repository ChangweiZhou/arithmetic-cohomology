# Genus-three double-conic pencil: fixed integral comparison model

Date: 7 October 2026.
Checked repository: `ChangweiZhou/arithmetic-cohomology`.
Checked branch: `codex/parshin-ramification`.
Pinned head: `5a6fbf0f7777e46c9512594df252cd7f5c042849`.

## Status

This is a new paper-level construction and formalization handoff. No Lean compiler was run and no repository files were changed in this iteration. The existing coordinate-ring, polynomial, frame and numerical results are retained at the pinned checkpoint.

The new step is to derive the previously supplied fixed-comparison-model hypothesis from a stable family over the entire characteristic-zero parameter curve and standard proper-stack/scheme-cover theorems. Those foundational theorems are explicitly cited inputs, not newly proved Lean results. The argument does not assume a uniform arithmetic error, a final slope inequality, a tame model at two, a universal Prym-root construction, or a geometric Quillen/DRR comparison.

A further consequence is a fixed-family slope estimate for every rational parameter in any fixed compact subset of the smooth real parameter locus, not just the integer tail.

## 1. Frozen family and polynomial data

Let

    q = XZ - Y^2,
    f = X^4 + Y^4 + Z^4 + X^3Y + 2XYZ^2 + 3YZ^3 + Y^3Z.

Write B = P^1_Z with homogeneous coordinates [u:v], s=u/v, r=v/u.

On the finite chart the family is

    q = s w,     w^2 = f

in weighted projective space P(1,1,1,2). On the infinity chart it is

    f-r^2 q^2 = 0

in P^2. The overlap is the proved map w=rq.

Let P(s)=p(s^2) be the exact integer polynomial from the repository, of degree 26, and put

    P_h(u,v) = v^26 P(u/v).

The pinned certificates establish the relevant characteristic-zero polynomial facts: squarefree branch octavic; thirteen distinct nonzero critical values; twenty-six distinct roots of P; nonzero critical Hessians; no additional projective singularities; and a smooth limiting quartic at infinity. The determinants of the residue-adjusted frame changes are -r^3 and r^13. The Petri section has finite coordinate s and infinity coordinate 1.

The ternary discriminant factorization and a quotient characteristic-polynomial identity are not needed in this argument and are not newly asserted as Lean theorems.

## 2. Construct the characteristic-zero stable family

### 2.1 A concrete blow-up presentation of the same family

There is a useful geometric realization of precisely the frozen equations. Let S be the smooth double plane

    S: w^2=f(X,Y,Z) in P(1,1,1,2).

The finite double-cover description is Spec over P^2 of O plus O(-2), with multiplication determined by f. The branch quartic is smooth by the pinned certificates. The double-cover canonical formula, equivalently weighted hypersurface adjunction, gives

    -K_S=O_S(1),     K_S^2=2.

Both q and w are sections of O_S(2)=-2K_S. Their common zero scheme is w=q=0, or q=f=0 downstairs. It has eight geometric points, reduced because the branch octavic is squarefree. At each base point q and w are regular local parameters: along the ramification curve w=0, the restriction of q has a simple zero.

Blow up this finite etale length-eight base scheme. The resolved pencil is

    pi_Q: Bl_(q,w) S -> P^1_Q,     [u:v]=[q:w].

Locally the two-generator regular ideal has Rees algebra R[U,V]/(wU-qV). One can prove this without a black-box resolution: reduce a homogeneous relation modulo q, use that w is a nonzero divisor modulo q, subtract a multiple of wU-qV, and induct on the degree. Thus the graph is the incidence scheme vq=uw. Its v=1 chart is exactly q=sw, w^2=f, and its u=1 chart is w=rq, f=r^2q^2. The exceptional curves are horizontal sections after the base points split, not extra fiber components.

The total surface is smooth over Q. The pencil is flat over the nonsingular base curve: its local rings are torsion-free over the relevant base DVR. Adjunction on each member of |-2K_S| gives genus three. Combining this presentation with the pinned singularity certificates gives the stable family and the transverse nonseparating nodes described below.

There is also an independent geometric intersection check. If E denotes the sum of the eight exceptional curves and F a fiber, then

    F=b^*(-2K_S)-E,     F^2=8-8=0,
    K_X=b^*K_S+E,       K_X^2=2-8=-6,
    K_X.F=-4+8=4,
    K_(X/P^1)^2=(K_X+2F)^2=-6+16=10.

The last 10 is an algebraic intersection number on the parameter surface, not an arithmetic self-intersection of a single specialization. It agrees with the later arithmetic height slope for the stated compact parameter regimes. No Prym or elliptic-quotient argument is used in this construction.

### 2.1bis Graded flatness and the canonical line

In every characteristic-zero geometric s-fiber the two weighted equations are a regular sequence. If s is nonzero, eliminate w; the remaining quartic is not the zero polynomial, because f contains X^4 whereas q^2 does not. If s=0, the irreducible conic equation q gives the domain k[X,Y,Z,w]/(q), and the monic w^2-f is a nonzero divisor.

The weighted Hilbert series of each fiber is therefore

    (1-z^2)(1-z^4) / ((1-z)^3(1-z^2))
      = (1-z^4)/(1-z)^3.

For each weighted degree, the graded quotient is a finite Q[s]-module with constant geometric fiber dimension, equal to its generic rank. The structure theorem over the PID Q[s] shows it has no torsion, hence is free. Taking their direct sum and then homogeneous localizations proves flatness of the finite Proj chart. The ordinary quartic infinity chart is flat by the same argument. The proved graded overlap glues them.

The weighted vertex is disjoint from the family: X=Y=Z=0 would force w=0. The ambient space is smooth away from that vertex. Relative complete-intersection adjunction, with sum of weights 5 and equation degrees 2+4, gives

    omega = O(1)

on the finite chart; ordinary quartic adjunction gives the same conclusion at infinity. O(1) is invertible on the curve and ample.

The checked squarefreeness produces a smooth branched double cover at s=0, of genus three. Away from zero the smooth fibers are plane quartics. At a critical value the checked nonzero Hessian gives a node. The parameter derivative is -2s f, which is nonzero at such a critical point. Thus the smoothing is transverse. The critical-value bijection excludes a second singular point in the same fiber.

A reducible plane quartic cannot have just one ordinary node: a nontrivial partition of its component degrees has total intersection multiplicity at least three, which cannot be accounted for by a single transverse ordinary node. Hence the nodal fibers here are irreducible. All geometric fibers are connected and stable, and all 26 characteristic-zero nodes are nonseparating.

This gives an actual stable family

    pi_Q : X_Q -> B_Q

and its moduli morphism c_Q : B_Q -> Mbar_3,Q.

### 2.2 From the proved graded pieces to actual direct images

Intermediate cohomology of O(k) on P(1,1,1,2) vanishes over Q. One concrete reduction is the finite quotient

    P^3 -> P(1,1,1,2),   (X,Y,Z,t) -> (X,Y,Z,t^2).

The invariant graded ring for t -> -t is Q[X,Y,Z,t^2]. Exact invariants in characteristic zero reduce the intermediate-cohomology assertion to H^1(P^3,O(k))=H^2(P^3,O(k))=0.

The sheafified Koszul resolution

    0 -> O(m-6) -> O(m-2) + O(m-4) -> O(m) -> O_X(m) -> 0

therefore identifies H^0(O_X(m)) with the proved homogeneous quotient in degrees m=1,2. Its relative version yields the actual locally free direct images in these degrees. On the infinity chart the same assertion follows from the ordinary hypersurface sequence.

The residue transition and the proved piece maps now identify, as vector bundles on B_Q,

    E_1 = pi_Q*omega = O(1)^3,
    E_2 = pi_Q*omega^2 = O(2)^5 + O(3).

For the second statement use XZ-Y^2 as the last infinity quadratic basis vector. Its overlap with w is r times that vector, and the residue square contributes r^2. The other five quadratic basis vectors contribute r^2.

Consequently

    lambda_H = det E_1 = O(3),
    det E_2 = O(13),
    P_Petri = det E_2 (det E_1)^(-4) = O(1).

The actual multiplication morphism has determinant section u. This yields the Cartier-pair identity

    (P_Petri, s_Petri) = (O(1), u).

The full stable boundary pair is

    (Delta, s_Delta) = (O(26), P_h),

because every root is simple and its unique node has a transverse smoothing. There is no stable boundary point at s=0 or infinity. The separating pair is trivial, with section 1.

These are identifications of bundles and divisor pairs over the ENTIRE B_Q, not merely equalities of degrees or identifications on the generic smooth fiber.

### 2.3 Cohomology convention

The Hodge line above is det pi_*omega. For a stable connected family, pi_*O=O and relative duality gives the actual trace identification R^1 pi_*omega = O. This identifies lambda(omega) with det pi_*omega algebraically; the trace normalization must be retained when specifying a determinant metric.

Also H^1(omega^2)=H^0(omega^(-1))^*=0 on every stable fiber, since omega has positive degree on every component. Thus lambda(omega^2) identifies with det pi_*omega^2 by actual cohomology/base change. None of this asserts that arbitrary locally rank-one eta has the root-specific H^1-vanishing property, or produces all 63 roots.

## 3. Fixed-model construction lemma

### Statement

Let M be a proper Deligne-Mumford stack of finite type over Z and let c_Q : P^1_Q -> M_Q be a morphism. There exist:

* a normal integral scheme T, proper and flat over Z;
* a proper surjective map a:T -> P^1_Z whose generic-fiber map is finite surjective;
* a map b:T -> M;
* a specified 2-isomorphism b_Q = c_Q a_Q.

Every rational point x in P^1(Q) lifts, after a finite number-field extension L/Q, to Spec O_L -> T over its integral section in P^1_Z. No bound on [L:Q] is needed for the normalized estimates.

### Standard existence inputs

Mbar_g is proper, smooth and Deligne-Mumford over Z for g>=2 (Stacks, Tag 0E9C). A finite-type algebraic stack over a noetherian base with quasi-finite diagonal admits a finite surjective scheme cover (Edidin-Hassett-Kresch-Vistoli, Theorem 2.7). This theorem has no hypothesis inverting two. Finite normalization in the construction is valid because schemes of finite type over Z are excellent/Nagata.

These results remain foundational inputs. The construction and its consequences below are the new deduction; the finite-cover theorem is not being claimed as reconstructed in this note.

### Proof

1. Choose a finite surjective scheme cover U -> M. Since M is proper over Spec Z, the covering scheme U is proper over Spec Z.
2. Form the TWO-fiber product Y=P^1_Q x_M U. It is a scheme finite surjective over P^1_Q. Its objects include an isomorphism of the two represented families. Choose a dominant integral component and normalize it; call the resulting proper normal curve B'.
3. Let F=Q(B'). Normalize P^1_Z in F, giving a scheme Btilde finite over P^1_Z. Its generic fiber is B'.
4. The map B' -> U_Q is defined on all of B'. Take its graph in Btilde_Q x_Q U_Q, close that graph in Btilde x_(Spec Z) U, take the reduced irreducible closure, and normalize. Call the result T. Projection to Btilde is proper, because U is proper over Spec Z. Normalization is finite. Over Q this construction leaves the graph unchanged, since B' is normal.
5. Projection to U gives b:T -> M. The isomorphism carried by the original two-fiber product gives b_Q = c_Q a_Q, over the entire B'. Thus the constructed family is the specified original family after base change, not an uncontrolled twist with the same coarse moduli point.
6. The image of T -> P^1_Z is closed and contains all of P^1_Q, so it is surjective. T is integral with characteristic-zero function field; on affines it is torsion-free over Z and hence flat. All objects were fixed before choosing a specialization.
7. Given x in P^1(Q), select a closed point of the nonempty finite fiber T_Q,x, with residue number field L. Properness extends Spec L -> T over the section Spec O_L -> P^1_Z at every nonzero prime of O_L. Since O_L is a regular one-dimensional scheme, these unique local extensions glue to Spec O_L -> T.

Apply the lemma to the actual c_Q from Section 2. Pulling the universal stable curve back to T gives one stable family pi_T:X_T -> T over ALL finite characteristics.

## 4. Actual vertical discrepancy divisors

On T let

    L_H = det pi_T*omega,
    L_2 = det pi_T*omega^2,
    P_T = L_2 L_H^(-4),
    Delta_T = b^*O(Delta_0+Delta_1),
    Delta_1,T = b^*O(Delta_1).

The associated boundary sections are the actual universal ones. They are nonzero rational sections because the generic family is smooth. The Petri section is nonzero generically because the generic curve is a plane quartic.

The entire-generic-fiber comparisons from Section 2 give rational trivializations of

    L_H a^*O(-3),
    P_T a^*O(-1),
    Delta_T a^*O(-26),
    Delta_1,T.

Let their Cartier divisors be Z_H,Z_P,Z_D,Z_1. For the boundary and Petri comparisons, use the ratio of the ACTUAL sections, so the horizontal polynomial factors are retained. Each trivialization is nonvanishing on all of T_Q, hence each Z_j is vertical. It has finite support on the noetherian scheme T and therefore involves only finitely many rational primes.

For the Hodge line, define one rational section sigma_H by transporting u^3 through the rational comparison. Its horizontal divisor is a^*(3[0]); its additional divisor is precisely Z_H. It is not selected separately at each infinite place.

These constructions give exact line/divisor identities

    L_H = a^*O(3) tensor O(Z_H),
    (P_T,s_Petri) = a^*(O(1),u) tensor (O(Z_P),1_ZP),
    (Delta_T,s_Delta) = a^*(O(26),P_h) tensor (O(Z_D),1_ZD).

The section of Delta_1,T has divisor Z_1, which is vertical. No isometry is inferred from a Picard-class equality. The metrics at infinity are pulled back through the specified actual family isomorphism, and will be handled separately.

## 5. Uniform all-place bounds, with the field degree retained

Fix a vertical Cartier divisor Z on T. Write

    F_p = div_T(p) = sum_{E over p} m_E E,
    Z = sum a_E E,

where m_E>0 for every vertical prime divisor E. Set

    c_p = ceil(max_{E over p} |a_E|/m_E),

with c_p=0 away from the finite prime support of Z. Then

    -c_p F_p <= Z_p <= c_p F_p.

Indeed the corresponding differences have nonnegative orders at all height-one points. On a normal noetherian affine domain, a rational function lying in every height-one DVR lies in the domain; applying this in local trivializations proves effectivity as a Cartier divisor. Horizontal orders are zero here.

For a lift xi:Spec O_L -> T, put d=[L:Q]. Its generic point is in T_Q, so pulling back every vertical Cartier divisor is defined. At w|p,

    |ord_w(xi^*Z)| <= c_p e(w/p).

Therefore

    |(1/d) sum_w ord_w(xi^*Z) log Nw|
      <= sum_p c_p log p,

using sum_{w|p} e(w/p) f(w/p)=d. This bound is independent of the rational specialization and of the chosen finite extension. The primes above two are included; no tame two-torsion splitting is used or claimed.

For integer s=n>=12, the actual common sections yield

    ord_w(s_Delta)=e(w/p) v_p(P(n)) + ord_w(xi^*Z_D),
    ord_w(s_Petri)=e(w/p) v_p(n) + ord_w(xi^*Z_P),
    ord_w(sigma_H)=3e(w/p) v_p(n) + ord_w(xi^*Z_H).

The boundary order is the full sum of smoothing-parameter orders of the stable nodes. This is seen on the usual nodal deformation chart, where a node has equation xy=a and the boundary section has local factor a. Node splitting after further finite extension is allowed, and normalization preserves the mass. The factor s^28 in a plane discriminant is not substituted for this stable boundary section.

Thus the previously supplied all-place comparisons are derived from the model:

    D(C_n) = log|P(n)| + O(1),
    I_Petri(C_n) = log n + O(1),
    D_1(C_n) = O(1),
    finiteDegree(sigma_H)/d = 3 log n + O(1).

The constants depend only on the once-chosen model and rational comparisons, not on n or L.

## 6. Exact interface with FixedComparisonModel

To instantiate the existing abstract structure, take:

    E = vertical prime divisors of T;
    V = the additive group of VERTICAL Cartier divisors on T;
    order(E,Z) = the height-one valuation;
    prime(E) = its underlying rational prime;
    multiplicity(E) = ord_E(p);
    fiber(p) = div_T(p) when p is prime, and 0 otherwise;
    vertical(j) = Z_D, Z_P, Z_H, Z_1;
    coefficient(j) = the finite-support Weil divisor of vertical(j).

The order on V is Cartier effectivity. Normality gives `normal_effective`. It is important NOT to use all Cartier divisors as V while checking only vertical primes: a negative horizontal divisor would then violate this axiom. The vertical subgroup is the correct input.

For a specialization use O_L-prime valuations as the trait pullbacks, residue and ramification degrees as above, and the exact local section identities. Take the finite prime set containing the factors of nP(n) and the fixed vertical supports. This derives `local_comparison`, rather than inserting the final uniform bounds as fields.

### Petri index versus hyperelliptic contribution

The literal Petri determinant has order

    I_Petri = Hyp + 2D_1

under the standard primitive genus-three divisor identity (de Jong, Proposition 9.6). They need not agree at exceptional primes. Therefore

    Hyp(C_n)=log n+O(1)

follows with error bounded by C_P+2C_1, not by silently identifying Hyp with I_Petri.

The Noether closure does not need this distinction to obtain W. If the Horikawa consumer is used in the form

    W = D_0/3 + 3D_1 + (4/3)Hyp + Phi,

its input must be Hyp. At the fixed-model level replace Z_P by Z_P-2Z_1 to supply that quantity while keeping horizontal value n. Alternatively retain the literal Petri index and use

    W = D/3 + (4/3)I_Petri + Phi.

This is a geometric-adapter bookkeeping requirement; it changes neither the proved coefficient nor the frozen conditional scalar theorems.

## 7. The metric on the same Hodge section

For n>=12, r=1/n lies in the proved compact smooth infinity tail. The original family is recovered at every complex embedding of L through the specified family isomorphism. The Hodge norm of sigma_H is the norm of the same infinity determinant frame, not a independently optimized detector.

Let m(r)>0 be that norm. Smooth-family differential forms give a continuous positive Hodge Gram determinant, hence m is continuous and positive. Consequently log m is bounded on the compact tail. Counting all embeddings, or equivalently complex places with multiplicity two, gives

    (1/d) sum_sigma log||sigma_H||_sigma = log m(1/n).

The common-section arithmetic degree formula now proves

    h_Hodge(C_n)=3log n+O(1).

The known smooth-family continuity of delta_F gives a bounded delta term on this same tail. Arithmetic Noether, with its fixed genus normalization constant c_3 retained, gives

    12h_Hodge = W + D + delta_F + c_3.

Combine the already checked growth log|P(n)|=26log n+O(1) to obtain

    W(C_n)=10log n+O(1),
    W(C_n)=(5/13)D(C_n)+O(1).

The new work is the source of the uniform model comparison and its actual section compatibility, not a new computation of 5/13. Numerical values for the global constants are not produced.

The Hodge line here is endowed with the ordinary Hodge determinant metric appearing in arithmetic Noether. Transport to the S6 cochain determinant still requires the actual determinant comparison with the H1 trace normalization. A Quillen isometry and a complete 63-root construction have not been obtained by the model lemma.

## 8. A genuine extension: rational parameters in a compact smooth locus

Let S be the smooth locus of the characteristic-zero parameter family and let K be any fixed compact subset of S(R), viewed in P^1(R). K may contain s=0: the central weighted fiber is smooth hyperelliptic there. It may contain infinity as well. It must exclude the actual nodal parameters.

For s=[u:v] in K with coprime integers u,v, define

    H_FS(s) = log sqrt(u^2+v^2).

The fixed model construction applies to these rational points too. The pullback of O(1) has its standard primitive lattice, so the stable boundary comparison is

    D(C_s)=log|P_h(u,v)|+O(1).

The function

    F([u:v])=|P_h(u,v)|/(u^2+v^2)^13

is well-defined, continuous and strictly positive on K. Thus

    D(C_s)=26H_FS(s)+O_K(1).

Transport the actual Hodge metric through lambda_H=O(3), and compare it with the cube of the standard Fubini-Study metric. Their logarithmic ratio is continuous on the smooth parameter locus and bounded on K. The finite discrepancy is already uniformly bounded. Hence

    h_Hodge(C_s)=3H_FS(s)+O_K(1).

Together with bounded delta_F on K and arithmetic Noether this gives

    W(C_s)=10H_FS(s)+O_K(1),
    |W(C_s)-(5/13)D(C_s)| <= C_K.

The same holds with log max(|u|,|v|) since it differs from H_FS by at most (1/2)log2. Every sequence in K of unbounded rational height has W/D -> 5/13.

For example the reciprocal sequence s=1/n lies eventually in a compact smooth neighborhood of the hyperelliptic parameter 0. It has the same D=26log n+O(1), h_Hodge=3log n+O(1), W=10log n+O(1). This extension uses no nonvanishing Petri norm near 0: the Hodge metric and delta_F remain regular there, while the Petri section can vanish. For s=0 itself no finite order of a nonzero generic Petri section is asserted; the Hodge/Noether statement remains meaningful.

This is still one fixed pencil. Constants are not asserted uniform as K approaches a nodal parameter or as the defining quartic f varies. It is not a theorem for all of M_3 and not a conductor/radical statement.

## 9. What has and has not advanced

New paper-level deductions:

1. The same family is the blow-up of a degree-two del Pezzo surface in the eight reduced base points of the pencil generated by q and w. Its geometric relative canonical square is 10. Actual Hodge/bicanonical direct-image bundles follow from the pinned graded-ring and residue certificates using standard Proj/cohomology/adjunction theory.
2. Proper stable moduli and a finite scheme cover yield one fixed normal integral comparison model, together with the actual generic family identification. There is no new family-specific AP assumption.
3. The four vertical discrepancies and all-place comparisons are derived. Normality and the field-degree identity prove the uniform arithmetic error.
4. The fixed-tail slope extends to arbitrary rational parameters in any fixed compact smooth parameter subset.

Still not newly Lean-certified:

* stable weighted Proj, geometric adjunction/cohomology comparisons;
* the proper-stack finite-cover/graph/normalization construction;
* geometric Cartier-pair and arithmetic-section identifications;
* actual Hodge/Quillen cochain determinant comparison and arithmetic Noether realization.

Still outside the mathematical conclusion:

* a uniform inequality over all genus-three moduli;
* construction of every compactified two-torsion root;
* a new general Prym positivity theorem;
* numerical evaluation of the fixed constants;
* a radical/conductor bound or an abc consequence.

The corrected packet estimate remains a consequence of the W,D estimates plus its separate individual RR realization. No claim is made that Prym redundancy supplies the 5/13 saving.

## 10. Focused formalization handoff

Do not change the pinned polynomial, frame, or closure packages. Add producers, in this order:

1. Geometric `Proj`/direct-image realization of the already proved degree-one/two pieces, with the actual overlap and residue maps.
2. A general proper-stack comparison-model lemma with the finite-cover theorem as an explicitly declared accepted foundational input until formalized; do not replace it by an assumed final Cartier model.
3. Vertical rational-trivialization divisors of actual line comparisons; instantiate `FixedComparisonModel` on the vertical Cartier subgroup.
4. Arithmetic lifts and exact trait-order identities; preserve e/f/d normalization and the same Hodge section.
5. Compose with the frozen `fixed_model_noether_closure` and `fixed_model_noether_ratio_limit`.

Do not insert D=26log n+O(1), h=3log n+O(1), the 5/13 inequality, bounded metric discrepancy, or vanishing dyadic discrepancy as producer fields. Keep the total Petri index separate from Hyp when using the Horikawa alternate proof.

No extra coefficient-only or numerical verification package is included: the new obligation is geometric existence and compatibility, not new polynomial arithmetic.

## Sources and dependency register

Repository, pinned at 5a6fbf0f7777e46c9512594df252cd7f5c042849:

* `docs/Parshin/PRYM_DOUBLE_CONIC.md`
* `RequestProject/Parshin/PrymDoubleConic/AllPlace.lean`
* `RequestProject/Parshin/PrymDoubleConic/GlobalClosure.lean`
* `RequestProject/Parshin/PrymDoubleConic/FrameRingLink.lean`

External primary sources used as stated foundational inputs:

* Stacks Project, Tag 0E9C: properness and Deligne-Mumford property of stable-curve moduli over Z. https://stacks.math.columbia.edu/tag/0E9C
* Edidin-Hassett-Kresch-Vistoli, *Brauer Groups and Quotient Stacks*, Theorem 2.7: finite scheme covers. https://arxiv.org/pdf/math/9905049
* Stacks Project, Tags 0AVK and 035S: finite relative normalization and normalization for Nagata schemes. https://stacks.math.columbia.edu/tag/0AVK ; https://stacks.math.columbia.edu/tag/035S
* Stacks Project, Tag 0AVC: height-one intersection description over noetherian normal domains. https://stacks.math.columbia.edu/tag/0AVC
* Stacks Project, Tag 0E6N: relative dualizing sheaf and base change for families of curves. https://stacks.math.columbia.edu/tag/0E6N
* Classical double-plane context: *Arithmetic and topology of classical structures associated with plane quartics*, Section 2.3. The exact pencil and blow-up calculation here are our deduction from the pinned equations. https://link.springer.com/article/10.1007/s40879-023-00711-3
* Robin de Jong, *On the height of Gross-Schoen cycles in genus three*, equation (4.3), and Section 9, especially Proposition 9.6: arithmetic Noether conventions and the primitive Petri/hyperelliptic divisor identity. https://arxiv.org/pdf/1711.02990

This construction should be independently checked as a paper proof before being promoted to a geometric producer in Lean. Its foundational inputs and formalization boundary are part of the statement.
