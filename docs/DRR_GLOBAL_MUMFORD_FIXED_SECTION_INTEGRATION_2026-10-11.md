# Global Mumford: critical path and fixed-section integration (2026-10-11)

**Source branch:** `codex/global-mumford-fixed-section-20261011`, based on `codex/drr-branch@4e15c6d8d091084bf4ee1fd9fc85e7376764a2a8`. **Validation status: source candidate only.** There is no Lean/Lake executable and no pinned Mathlib cache in this environment. The new modules and `#print axioms` audits have NOT been kernel-checked. No claim of global Mumford or full DRR is made.

## The exact unresolved dependency chain

1. **CP1—geometric producer (OPEN):** construct a canonical, nonzero generic Mumford comparison section `c` from the **original** structure-sheaf determinant and **norm-defined** Deligne self-pairing, with the correct Mumford normalization. Prove its cover/model/frame independence, signs, and base-change compatibility. An arbitrarily chosen equivalence of one-dimensional K-spaces is not acceptable. The existing `CriticalPathUnitSerre` isomorphism `lambda(O) ≃ lambda(omega)` proves only a constituent.
2. **CP2—orders for the very same section (OPEN):** show `sectionOrd_v(c; J · 1) = delta_v` using the original global arithmetic surface and its nodal or lci cotangent complex, including thickness, residue degree, collisions of nodes over one prime, chart/gluing compatibility, and conductors outside semistable geometry. The repository computes local node cokernels, their determinant and finite boundary; it does **not** yet show that the canonical Mumford section has those orders.
3. **CP3—integral descent (CONDITIONAL, already substantial):** `Mumford/CriticalPathLocalGlobal` produces an actual integral-lattice trivialization when a **given** rational section has the right orders. `DRR/Noether/MumfordSectionBridge` separately proves the correct finite/infinite arithmetic-degree ledger. This iteration connects both consumers with *one identical scalar and one identical original fractional lattice*, and incorporates the actual node cotangent boundary.
4. **CP4/5—full algebraic DRR (PARTIAL):** extend horizontal presentation CUBE/relative RR to **every** invertible sheaf with canonical line maps, Serre duality, signs and base change; then compose CP3 to prove the frozen general algebraic DRR.
5. **CP6—metric isometry (OPEN):** true determinant-line GAGA, the actual Quillen and Deligne/Faltings metrics, Bott–Chern anomalies and archimedean constants. The one-generator metric model does not establish this.

Frozen target remains
`lambda(L)^12 ≃ O(Delta) ⊗ <omega,omega> ⊗ <L,L ⊗ omega^(-1)>^6`,
as a canonical metrized integral-line map with the required singular-fibre discriminant correction—not merely a Picard-class relation.

## New source and precise mathematical advance

* `RequestProject/Mumford/CriticalPathScalarRigidity.lean` establishes the **literal lattice/frame identity**
  `lineSpan J s = lineSpan (J * (c^(-1))) (c s)`
  and computes `coeffIdeal` and `sectionOrd` in the rescaled frame. For a fixed geometric divisor `delta`, preservation of every local order is **equivalent to** `(c^(-1)) = (1)` as a fractional ideal. Hence CP2 cannot eliminate the base-unit scalar ambiguity in CP1. Its consequences for the genuine infinite-place norm must not be suppressed.
* `RequestProject/DRR/Noether/MumfordIntegralNodeDescent.lean` takes the original `J = lambda.lattice^12 * kappa.lattice^(-1)` and *the same* nonzero scalar `c` as the number-field Noether ledger. It passes to `Jc = J*(c^(-1))` before invoking `correctedMumfordTrivialization`; otherwise the map would silently change the original lattice. **Conditional on the actual CP2 local-order theorem for `c`**, it yields a real `O_K`-linear equivalence of the corrected integral lattice to `O_K`.
* The specialized theorem uses actual `cotangentNodeMultiplicity = thickness × residueDegree` from `CotangentBoundaryDiscriminant` and `nodeDiscriminantDivisor`, not a freely prescribed discriminant class. The arithmetic-degree endpoint includes the **actual** `boundaryCorrection` and retains `infiniteDefect`. No metric-isometry or anomaly-cancellation hypothesis is hidden.
* Separate focused `#print axioms` modules cover each added producer/consumer.

## Geometric vs. fractional-line boundary (critical)

The parameters `lambda kappa : MetrizedFractionalLine K` in the new
Noether bridge are the existing **fractional-line ledger**, **not yet**
the canonically transported original `arithmeticLambdaLine C O` and
norm-defined geometric `<omega,omega>` of a particular
`LCIProjectiveFlatRelativeCurve K`. The latter comparison is an
additional genuinely open geometric/line-level dependency, not merely
a notation change. In particular,
`DRR/MumfordS4FractionBridge.lean` currently provides conditional
**class-level** links using principal factor transport; it does not
supply the required canonical comparison of the chosen actual lines,
their generic sections, and the Quillen/Deligne metrics.

Consequently the new linear equivalence is a **conditional
fixed-section lattice** milestone in CP3, not a geometric proof of
MUM-int. Its name `original_mumford_...` means that it keeps the
*original Noether input scalar* instead of replacing it by a free
comparison scalar; it does not certify the original arithmetic surface.

## Remaining explicit theorem parameters

* The **canonical generic section `c`** is still unconstructed. It must come from the real generic determinant/Deligne pairing, not an input labeled `MumfordIso`.
* `hOrders` expresses the **geometric comparison of that same section with the global nodal cotangent divisor**; it cannot be discharged by naming a structure containing the desired equation.
* `hTensor : finrank_K(K ⊗_K K^∨)=1` is elementary linear algebra left explicit pending a focused check with the pinned Mathlib dimension APIs. It has no Mumford-specific content.
* The given local node models have not yet been shown to form the original surface's entire global lci cotangent-discriminant packet. A line-level identification and its base-change coherence remain necessary.
* The constructed map is canonical **relative to the supplied original generic section**. Proving global canonical normalization and actual Quillen/Deligne isometry are distinct tasks.

## Validation gate and next iteration

Compile `RequestProject.Mumford.CriticalPathScalarRigidityAudit` first, then `RequestProject.DRR.Noether.MumfordIntegralNodeDescentAudit`, in a checkout with Lean 4.28.0 and the pinned Mathlib cache. No broad project rebuild or GitHub Actions reruns are needed just to inspect this source candidate. Check that no forbidden proof escapes or nonstandard axioms appear; `#print axioms` files are **requests for** kernel audits, not receipts.

**Next mathematical proof:** produce the original smooth generic-fibre determinant-to-norm-Deligne map with its scalar explicitly pinned, then show that its local image under the proved nodal cotangent exact sequences has the required order. Do not spend another round reproving the fractional-ideal descent or the thickness/residue-degree sum: those are already present.


## Iteration 2: coprime powered-map producer (2026-10-11)

New source:
- RequestProject/DRR/Noether/CriticalPathCoprimeProducer.lean
- RequestProject/DRR/Noether/CriticalPathCoprimeProducerAudit.lean

**Formalized source candidate, NOT kernel verified.** This is a focused
conditional way to eliminate both free CP1 scalar c and free CP2 hOrders.
Let I=lambda.lattice^12, H=kappa.lattice, B=the ORIGINAL
Noether.nodeBoundaryLine for an explicitly finite collection of nodes.
Suppose TWO real powered integral comparisons are provided:

    (a) I^m = (H B)^m,   (b) I^n = (H B)^n,
    gcd(m,n)=1, a,b≠0,

where (a) denotes the principal fractional ideal generated by a.
ArithCoh.Mumford.coprimeScalar_lattice constructs
q=a^(gcdA m n) b^(gcdB m n) and proves

    (q) I = H B.

The new orders_of_integral_scalar proves the precise inverse orientation:

    c=q^(-1),
    ord_v(c ; lineSpan (I H^(-1)) 1)
      = ord_v(Delta) = Σ_{z over v} thickness(z)*residueDegree(z).

No hOrders is supplied. The new node_integral_mumford_of_... gives
a genuine O_K-linear equivalence of the corrected fixed-section lattice,
and noether_degree_of_coprime_powered_node_comparisons gives the
arithmetic degree with the **same** q and its infinite-place defect
retained. There are also specialized endpoints whose actual node
multiplicities are the original quotient/cotangent-cokernel lengths
from CotangentBoundaryDiscriminant.

The new integral_comparison_scalar_unique_up_to_unit shows that any two
valid unpowered comparison scalars with the same integral source/target
have a principal quotient ideal equal to (1): they differ by a global
base unit. They are **not thereby canonical up to sign**, and the
Quillen/Deligne infinite-place normalization is untouched.

**Precisely what is still missing:** Neither powered comparison is
constructed from the original arithmetic curve. Deriving such maps
(e.g. via a functorial integral Adams-Riemann-Roch calculation or a
genuine geometric universal Mumford normalization) is a substantial
open input, and may be no easier than constructing the original
canonical generic Mumford section directly. The fractional-line
lambda/kappa are not yet identified by canonical line maps with the
original S4 determinant and geometric norm-Deligne pairing; neither
general lci discriminants nor actual Quillen isometry are proved.

**Validation:** the new source contains no admitted lemmas or user
axioms; the accompanying #print axioms file is a gate only. No Lean/Lake
toolchain was available locally, and neither focused compilation nor
transitive axioms were run. A separate symbolic valuation sign check
tested 10,000 integral-valuation inputs; it verifies the arithmetic
direction but does not replace the Lean compiler.

**Next direct mathematical target:** construct even ONE of the
powered maps as a geometrically defined map on the original determinant
complex, with its norm-Deligne/Delta target, and its generic-frame
normalization; otherwise resume the direct geometric CP1 section
construction. Do not mistake the conditional producer for global MUM.


## Iteration 3: actual affine Hodge-differential producer (2026-10-11)

The new focused source modules are:
- RequestProject/Mumford/WeierstrassAffineKahler.lean
- RequestProject/Mumford/WeierstrassAffineKahlerAudit.lean
- RequestProject/Mumford/WeierstrassAffineRegularity.lean
- RequestProject/Mumford/WeierstrassAffineRegularityAudit.lean

For the ACTUAL original quotient A=R[x,y]/(F) with
F=x^3+a2*x^2+a4*x+a6-y^2-a1*x*y-a3*y, they compute its genuine
polynomial/quotient derivatives:
F_x=3x^2+2a2*x+a4-a1*y=:G, F_y=-(2y+a1*x+a3)=:-J.

Under the visible formal-smoothness input on A, the repo's proven
PlaneSmoothAdjunction.residueEquiv on Ω[A/R] gives eta=residue^-1(1).
The following are actual identities IN Ω[A/R]:

    dx=-J*eta, dy=-G*eta.
    omega:=-eta, J*omega=dx, G*omega=dy.

No invertibility of either partial derivative is required separately;
this uses the full smooth affine plane curve rather than just D(J).
The normalization comes from the original Kähler/conormal/residue map.

The second module identifies F via MvPolynomial.finSuccEquiv R 1
with a monic cubic in x over R[y]. It uses
Polynomial.Monic.isRegular and the concrete algebra equivalence
to prove F is a non-zero-divisor even over non-domain bases R.
Consequently its actual smooth-affine differential has NO separate
regular-equation hypothesis. This is a genuine geometric
substep and not an assumed Hodge-line isomorphism.

Remaining geometry (in order):
1. Derive formal smoothness from a discriminant/smooth-locus input.
2. Build actual admissible quotient-ring coordinate isomorphisms and
   induced Kähler maps, then compare this SAME intrinsic omega using
   the previously proved weight-12 discriminant/Jacobian laws.
3. Extend the differential over the point at infinity and identify
   global sections with the original proper-curve Hodge line and
   S4/S6 cohomology determinant.
4. General genus: construct the canonical smooth generic Mumford
   comparison and compute its local orders against the original
   lci cotangent correction. The genus-one Weierstrass case is a
   normalization fixture, not a proof of the frozen global target.

Validation: source candidates only. No pinned Lean/Lake executable or
Mathlib cache is installed in the current container; neither kernel
compilation nor the audit modules' transitive axiom checks ran.
Symbolic algebra independently checks F_x, F_y, and the unit leading
coefficient. No GitHub Actions minutes were spent.


## Iteration 4: original Weierstrass Y-chart and overlap (2026-10-11)

New sources:
- RequestProject/Mumford/WeierstrassInfinityChart.lean
- RequestProject/Mumford/WeierstrassInfinityChartAudit.lean
- RequestProject/Mumford/WeierstrassInfinityModuliBridge.lean
- RequestProject/Mumford/WeierstrassInfinityModuliBridgeAudit.lean
- RequestProject/Mumford/WeierstrassProjectiveOverlapEquation.lean
- RequestProject/Mumford/WeierstrassProjectiveOverlapEquationAudit.lean

These work on the ORIGINAL Y≠0 chart of the projective Weierstrass
cubic using x=X/Y, z=Z/Y. The defining polynomial is

    G=x^3+a2*x^2*z+a4*x*z^2+a6*z^3-z-a1*x*z-a3*z^2.

The true MvPolynomial partials and exact Euler identity are explicit:

    Gx=3*x^2+2*a2*x*z+a4*z^2-a1*z
    Gz=a2*x^2+2*a4*x*z+3*a6*z^2-1-a1*x-2*a3*z
    x*Gx+z*Gz=3*G+z*(2+a1*x+a3*z).

Consequently the original quotient ring A=R[x,z]/(G) satisfies
x*Gx+z*Gz=z*(2+a1*x+a3*z). Direct differentiation of the actual
quotient's defining equation gives Gx*dx+Gz*dz=0 in Ω[A/R].
Combining the two yields the GENUINE Kähler-module identity

    Gz*(z*dx-x*dz)=z*(2+a1*x+a3*z)*dx.

This is the rational differential transition with denominators
cleared, not an abstract comparison theorem.

At x=z=0, G=0 and Gz=-1, independent of the residue
characteristic. Thus D(Gz) contains the point at infinity.
PlaneSmoothResidue.chartResidueEquiv on the ACTUAL localization
constructs a line equivalence

    Localization.Away(Gz) ≃ Ω[Localization.Away(Gz)/R]

whose distinguished generator eta_inf satisfies Gz*eta_inf=dx.
No formal smoothness premise is required for that derivative open.

The bridge source transports the ORIGINAL two-variable G by
finSuccEquiv and uniqueAlgEquiv into
Polynomial (Polynomial R). On the exact universal coefficient ring
RUniv of the Moduli code, this is the existing Moduli.WtildeY.
It constructs an ALGEBRA equivalence from the actual Y-chart
coordinate ring to AdjoinRoot WtildeY, thus connecting the new
differential to the project's pre-existing finite-free/flat chart
rather than a replacement family.

The projective overlap polynomial is also derived WITHOUT
denominators. For arbitrary commutative R and z*w=1:

    z^3 * F_Z(x*w,w) = G_Y(x,z).

This identifies the precise defining-equation condition that a
localization map must satisfy, without falsely asserting that this
map or a sheaf-gluing equivalence has been constructed.

**Remaining next arrows (priority):**
1. Construct the actual isomorphism between the original Z-chart
   localized at the Y-coordinate and the original Y-chart
   localized at z. Show its generator images are x_Z -> x_Y/z_Y,
   y_Z -> 1/z_Y, and conversely. The displayed overlap equation
   is the required ideal-membership proof.
2. Apply functorial Kähler differentials to that isomorphism and
   identify the two ACTUAL normalized frame generators using
   the proved cleared overlap relation, including the residue sign.
3. Glue the normalized generator across the infinity point of
   the proper Weierstrass cubic, then compare its H0 line with the
   ORIGINAL S4/S6 cohomological Hodge determinant.
4. This genus-one construction is a regression/normalization case;
   it still does NOT produce global Mumford for arbitrary genus.

**Verification classification:** source candidate only, NOT Lean
kernel verified. Six new files received basic static delimiter and
proof-escape scans; 22 #print axioms requests were committed but have
not run. The mathematical Euler identity and the projective overlap
polynomial were independently verified by symbolic expansion.
No GitHub Actions minutes were consumed.


## Iteration 5: actual overlap algebra equivalence and equality of Hodge frames

**Source milestones (NOT Lean-compiled):**
- RequestProject/Mumford/WeierstrassOverlapLocalHom.lean
- RequestProject/Mumford/WeierstrassOverlapAlgEquiv.lean
- RequestProject/Mumford/WeierstrassOverlapKaehler.lean
- RequestProject/Mumford/WeierstrassOverlapHodgeCompatibility.lean
- RequestProject/Mumford/WeierstrassOverlapInfinityFrame.lean
- Three focused *Audit.lean files for these milestones.

Let A = R[x,y]/(F) be the actual Z chart and B = R[u,z]/(G)
the actual Y chart of the SAME original Weierstrass plane cubic.
The first module constructs actual R-algebra maps A -> B_z and
B -> A_y from x->u/z, y->1/z and u->x/y, z->1/y. Well-definedness
is derived from the original projective equation. The next module
uses the localization universal property, original coordinate
generators and unique extension to produce a REAL R-algebra
equivalence A_y ≃ B_z; no equivalence or Mumford section input.

The Kaehler module computes the ACTUAL derivative formulas
  d(z^-1)=-z^-2 dz,
  d(u/z)=z^-2(z du-u dz),
and transports the original cotangent relation and Euler identity
from B to B_z.

Under the VISIBLE formal-smoothness assumption for the original
affine curve A, smooth-plane adjunction supplies ω_Z and the
original Jacobian Bezout coefficients. Mapping the two genuine
Kähler differential identities into B_z gives the source endpoint

  G_z * pullback(ω_Z) = du   in Ω[B_z/R].

The final source localizes B_z at the actual G_z, T=(B_z)_{G_z},
constructs η∞=G_z^-1 du in Ω[T/R], and derives

  pullback(ω_Z)|_T = η∞

as equality of ACTUAL Kähler elements in the same module.
Nothing uses an arbitrary rational Mumford scalar or a Picard class
identity; no cancellation by a possibly vanishing Jacobian J occurs.

**Remaining, without redoing this algebra:**
1. Identify T=(B_z)_{G_z} canonically with the localization
   (B_{G_z})_z, and relate it to the separately constructed
   infinityDerivativeOpen and its actual differential frame.
2. Glue the two sections over the *proper* Weierstrass cubic and
   establish its geometric global H0 differential line, base change,
   and the identification with the original arithmetic S4/S6
   determinant of cohomology.
3. This is still genus one. The canonical general-genus Mumford
   generic section, its integral node orders, and Quillen isometry
   remain OPEN.

**Verification classification:** source candidates with
honest conditional hypotheses. No Lean/Lake toolchain is present
in this runtime; no Lean kernel compilation or actual #print axioms
run has occurred, and no GitHub Actions build was started.
Static source checks and independent polynomial identities are
not substitutes for kernel verification.


## Iteration 6: canonical double localization and genuine Y-chart cover

**New source candidates, kernel NOT VERIFIED:**
- RequestProject/Mumford/WeierstrassDoubleLocalization.lean
- RequestProject/Mumford/WeierstrassDoubleLocalizationAudit.lean
- RequestProject/Mumford/WeierstrassInfinityCover.lean
- RequestProject/Mumford/WeierstrassInfinityCoverAudit.lean

**Localization-order comparison:** For the original Y-chart ring
B=R[x,z]/(G), q=G_z, the prior differential equality was on
T1=(B_z)_q, whereas the genuine independent regular-at-infinity
frame is constructed on B_q. The new source uses the ACTUAL pinned
Mathlib v4.28.0 theorems IsLocalization.Away.mul / mul' and
IsLocalization.algEquiv to construct the canonical B-algebra
equivalence

    (B_z)_q ≃_B (B_q)_z.

The maps agree on all elements of B, in particular x and q.
Mapping the SAME original smooth affine differential through this
canonical equivalence and independently restricting the ACTUAL
infinity frame from B_q yields, conditionally on smoothness of the
original affine Z chart,

    pullback(omega_Z) = eta_infinity
    inside Omega[(B_q)_z / R].

The second neighborhood is thus not replaced by a formal tangent
line or arbitrary local comparison.

**Coverage of infinity:** The original Y-chart has the exact
presentation
  G = x^3 + z*H,
  H = a2*x^2+a4*x*z+a6*z^2-1-a1*x-a3*z.
Its real vertical partial is
  q = G_z = -(1+b) + z*Q,
  b = a1*x - a2*x^2,
  Q = 2*a4*x+3*a6*z-2*a3.
Set
  E = 1-b+b^2,
  C = (a1-a2*x)^3.
Then the integral polynomial identity is

  (-q)*E + z*(C*H+Q*E) = 1 + C*G.

This was checked by exact symbolic expansion (including the FULL
a2*x^2 term). Therefore in B=R[x,z]/(G) the RHS is 1, proving the
UNCONDITIONAL original quotient-ring identity

    ideal(z, q) = B.

Consequently the actual prime spectrum of B is covered by D(z) and
D(q) over ANY commutative coefficient ring, including potentially
singular and nonreduced fibers. This supplies the missing
affine sheaf-cover premise rather than assuming it.

**Correction log:** An earlier version of this iteration
erroneously omitted a2*x^2 from the constant-in-z part of G_z.
The first candidate failed an independent SymPy exact polynomial
check. That error was corrected in commit 370ac048... before this
handoff: the current source contains b=a1*x-a2*x^2 and the VERIFIED
polynomial identity above. The corrected source also proves the
prime-spectrum open-cover consequence.

**Where this stops:** Given the actual principal cover of the Y
affine chart, the actual normalized equality of Kähler sections
on the overlap, and existing genuine residue frames, the remaining
global task is to instantiate the *sheaf gluing* on the actual
projective Weierstrass curve and identify its H0 with the genuine
proper-curve Hodge line/determinant of cohomology. The
unconditional general-genus canonical Mumford section and
its local node order still remain open. There is no Quillen
isometry or global DRR claim.

**Verification limits:** Both new implementation modules and
their focused axiom files are committed. The precise pinned
Mathlib v4.28.0 localization/prime-spectrum APIs were inspected.
No Lean or Lake executable is available in this runtime; no
kernel typecheck or transitive axiom report was run, and no
GitHub Actions minutes were used. Static source scans and the
independent exact symbolic certificate do NOT substitute for
Lean kernel verification.


## Iteration 7: true dualizing sheaves on BOTH original Weierstrass charts

**New source (Lean source candidates, NOT kernel verified):**
- RequestProject/Mumford/WeierstrassInfinityDualizingSheaf.lean
- RequestProject/Mumford/WeierstrassInfinityAdjunctionResidue.lean
- RequestProject/Mumford/WeierstrassAffineDualizingSheaf.lean
- RequestProject/Mumford/WeierstrassDualizingOverlapNormalization.lean
- Corresponding four focused *Audit.lean files.

**Crucial mathematical distinction.** Over singular Weierstrass
fibres, Omega_{X/S} may contain torsion and is NOT the integral
dualizing line needed for Mumford. We must glue the intrinsic
adjunction sheaf, not assume Omega is globally invertible.

The original infinity chart B=R[u,z]/(G), with G monic cubic in u
over R[z], has a genuine regular principal conormal. The new
source specializes the original PrincipalConormalFrame and
RelativeCanonical.determinantFrame to construct

  J_Y = det_B( B tensor_{R[u,z]} Omega_{R[u,z]/R})
           tensor_B Hom_B((G)/(G)^2, B).

A concrete B-linear equivalence J_Y ~= B (using the actual equation
and ambient determinant coordinates) constructs the canonical
adjunction generator of coordinate +1. Passing via the actual
Mathlib tilde functor constructs an honest quasi-coherent sheaf
on Spec B and its specific isomorphism to the structure sheaf.
All this is independent of smoothness or characteristic 2/3.

The original Z chart A=R[x,y]/(F) has the SAME direct construction:

  J_Z = det_A( A tensor_{R[x,y]} Omega_{R[x,y]/R})
           tensor_A Hom_A((F)/(F)^2, A).

The original F is already monic and regular, without base
domain/smoothness assumptions. The normalized conventional
Weierstrass generator is the coordinate -1 on J_Z, because the
original F was taken with the negative Weierstrass equation
orientation F_y=-(2y+a1*x+a3). Its affine sheaf is likewise
constructed by Mathlib tilde.

The actual smooth-plane residue comparison maps

  normalized J_Z generator -> dx/(2y+a1*x+a3),

under the VISIBLE formally-smooth input for the original Z chart.
Independently, the original PlaneChartAdjunction and the original
conormal/exterior base-change construction map

  J_Y generator |_D(G_z) -> du/G_z,

on the genuine original derivative open D(G_z), without
assuming global smoothness of the Y scheme. The preceding
double-localization comparison and original Kähler identities
then imply equality of the TWO actual normalized generator
images in Omega[(B_{G_z})_z/R], on the common smooth open.

**What is newly removed:** A global line-valued dualizing
generator no longer depends on treating singular-fibre
Kähler differentials as a line. The two independent original
affine adjunction sheaves have been constructed, and their
normalizations have been checked at the level of actual
Kähler elements on the smooth overlap.

**The precise remaining critical path:**
1. Construct the actual projective two-chart SCHEME and its
   open embeddings using the real Z/Y overlap algebra equivalence
   (either the Proj graded quotient route or Mathlib Scheme.GlueData).
2. Construct the actual overlap ISOMORPHISM OF THE TWO ADJUNCTION
   SHEAVES from equation/conormal and ambient-wedge coordinate
   transition. This MUST be verified integrally on any possibly
   singular overlap, not inferred from a smooth dense open.
   The candidate sign is already fixed by the independent
   normalized residues; the canonical map itself remains open.
3. Glue these actual sheaves along that map, obtain the
   relative dualizing sheaf of the proper cubic, and construct
   the original R-module of its global sections/Hodge line.
4. Compare that Hodge line and generator to the ORIGINAL
   S4/S6 determinant-of-cohomology maps, then tackle the
   full geometric Mumford comparison beyond genus one.
   Quillen metric normalization remains open.

**Verification:** Source static checks and pinned API inspection
only. There is no Lean/Lake executable in the working container;
the #print axioms audit files have not run. No GitHub Actions
minutes were consumed. These commits do NOT claim the frozen
MUM-global theorem, a global sheaf on a proper curve, or
kernel-verified proofs.
