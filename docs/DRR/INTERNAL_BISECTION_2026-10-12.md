# DRR-internal reverse-bisection log — 2026-10-12

**Repository:** `ChangweiZhou/arithmetic-cohomology`  
**Existing branch:** `codex/drr-branch` (no new branch)  
**Scope:** Algebraic/analytic DRR *internal* gaps after treating Mumford,
Faltings, Wentworth, Jorgenson and other separate workstreams as completed
external interfaces. Their proofs are **not** silently imported or claimed in
this source-only audit. **Lean/lake has not been run during these rounds.**

## Frozen endpoint and method

For every original invertible sheaf L on the projective flat lci arithmetic
curve, the target remains a *canonical integral, metrized* line isomorphism

```
lambda(L)^12 = O(Delta) tensor <omega,omega>
                 tensor <L,L tensor omega^-1>^6
```

with exact base-change and Koszul coherence. No Picard-class equality, freely
rescaled norm, scalar model, or conditional `MetrizedDRRInput` is this endpoint.

Reverse-bisect along these edges:

```
canonical metrized DRR
  = canonical integral algebraic DRR + GAGA + Quillen/BC metric + constants
canonical integral algebraic DRR
  = external canonical Mumford(O) + DRR-native arbitrary-L variation
DRR-native arbitrary-L class variation
  <= the two original determinant CUBE instances (Serre, inverse)
DRR-native arbitrary-L line variation
  = actual determinant pairing maps + signs + base-change compatibility
arithmetic Noether degree
  = fixed original generic scalar + finite lattice defect + infinite norm defect
```

CUBE notation: b(L,M) = lambda(L tensor M) lambda(O) /
(lambda(L) lambda(M)) in Pic(O_K). The isolated conditions are

```
b(L, omega tensor L^-1) = b(L,omega) * b(L,L^-1)
b(L, L tensor L^-1)     = b(L,L)     * b(L,L^-1).
```

These are **not** the DRR conclusion itself; they remain actual cubicity
identities to be constructed for general, especially vertical, L.

## Round 1: finite and infinite arithmetic-degree defects

Commits `29a2617`, `39b669c`.

- Added `RequestProject/DRR/Noether/NodeArithmeticDegree.lean` and an unrun
  transitive-axiom audit.
- Specializes `Noether.Comparison` to the already built
  `Noether.Boundary.boundaryCorrection` and its actual thickness/residue-degree
  formula. Retains a **fixed** comparison scalar and both defects.
- Separately derives the formulas after integral lattice identification and
  after actual isometry.
- Existing `Noether/NodeDiscriminantLine.lean` already supplied a finite node
  product and a conditional Mumford-section numerical formula. This new file
  fills the intermediate finite-vs-infinite-defect bookkeeping; it does NOT
  replace the scheme-global cotangent gluing or produce a canonical section.

**Gap list at Round 1 end:**
D1 arbitrary-L CUBE; D2 canonical integral line isomorphism and coherence;
D3 actual S4/S6-to-analytic GAGA and lattice; D4 true Quillen/Bott–Chern;
D5 normalization and original-map orientation; D6 impossible old degree bridge;
D7 kernel/CI certification.

## Round 2: relative variation bisected at two CUBE identities

Commits `82d858c`, `8505d5d`, `1cc0922`.

- `HorizontalCube/RelativeRR.lean` now has
  `relativeRR_of_two_cube_instances` and
  `relativeRR_tensor_of_two_cube_instances`. No presentation or final
  RR equality is a hypothesis.
- Both proven horizontal cases factor through these two precise missing
  cubicity statements. The background tensor factor is arbitrary.
- `HorizontalCube/TwoCubeReductionAudit.lean` contains unrun axiom checks.

**Gap list at Round 2 end:**
D1 the same two CUBE identities for non-horizontal L; D2 canonical lift/coherence;
D3 GAGA; D4 Quillen/BC; D5 constants; D6 retire inconsistent degree bridge;
D7 certification.

## Round 3: absolute Picard-class consequence after external Mumford

Commits `3986508`, `8bd4c4b`, `54ec1f4`.

- `absoluteRR_of_two_cube_instances_of_mumford` takes the *independent*
  structure-sheaf Pic normalization from Mumford and only the two CUBE
  identities on the DRR side. The conclusion is the full class-level twelfth
  power formula with exponent +6.
- Existing horizontal absolute and background-tensor theorems now consume
  the common two-CUBE reductions instead of duplicate algebra.
- Audit source expanded. No geometric Mumford producer, class-to-line
  upgrade or metric theorem is asserted.

**Gap list at Round 3 end:**
D1 prove two CUBE identities for every L; D2 class-to-canonical-line and
base change; D3 actual analytic GAGA; D4 Quillen/BC; D5 norm constants;
D6 impossible legacy degree bridge; D7 typecheck and transitive audit.

## Round 4: remove a vacuous success indicator and close presentation tensor

Commits `125ff3d`, `ae24262`.

- The existing `IsometryDegreeBridge` asks one fixed degree to equal
  arbitrary nonzero generator-scaled defects, which is impossible even for
  identical metrized lines and scalar 2; see the pre-existing theorem
  `Isometry.no_universal_isometryDegreeBridge`.
- Corrected the **dependency ledger**, so the theorem conditional on this
  impossible structure is no longer counted as a proved Noether endpoint.
  Existing `Noether.Comparison` supplies the legitimate fixed-map degree
  method; the new node-weighted assembly is still unverified source.
- `horizontalPresentationTransport` and `horizontalPresentationTensor`
  explicitly prove the horizontal-presentation class is stable under actual
  sheaf isomorphism and tensor: concatenated signed words and original
  sheaf-tensor isomorphism, no presentation-existence axiom.

**Gap list at Round 4 end:**
D1 two general-line CUBE instances outside the horizontally presented tensor
class; D2 original canonical integral determinant/Deligne maps, functorial
base change and Koszul signs; D3 genuine H0/H1 algebraic/analytic comparison
and S4/S6 lattice; D4 geometric Quillen/Bott–Chern; D5 constants and metric
orientation on the same geometric map; D6 **legacy indicator repaired**, but
all genuine original-line numerical Noether identifications still depend
on D2/D3/D4; D7 unrun typechecking, CI and transitive axiom audits.

## Round 5: sharpen D2 from the genuine integral insertion producers; quarantine degree bridge

Commits `3d6628c`, `cf84076`.

- An additional source audit confirms that `Divisor.CurveInsertionMaps.arithmeticInsertion`
  is **already** a concrete integral linear equivalence on original S6
  determinant lines for each finite-flat horizontal divisor, retaining full
  H1. `Divisor.CurveInsertionPairing.arithmeticNegativeInsertionCrossEffect`
  constructs the actual fixed-embedding cross-effect map, not only its Pic
  class.
- `Divisor.CurveInsertionKernelCoherence` gives source-/target-model
  coherence for that fixed geometry; `PairingMaps.InsertionCoherence` has
  ordinary tensor composition, and `InsertionMaps.Tensor` retains graded
  Koszul signs for the constructed finite-model tensor maps. Thus D2 must
  **not** be described as absence of all integral insertion maps.
- The **still open** D2 bridge is to assemble these existing original
  divisor-map producers into a *canonical global line-level CUBE/VAR for
  arbitrary invertible L*, retaining all graded symmetry, all choices of
  geometric presentation/embedding, and the required curve base change.
  Generic scalar extension of a supplied map is NOT the same as comparing
  the actual determinant of the base-changed curve.
- `ArithmeticDRRIsometry.no_legacy_universal_degree_bridge` explicitly
  invokes the pre-existing constructive counterexample in the assembly;
  the old Lemma5 file has a quarantine notice without signature changes.

**Gap list at Round 5 end:**
D1 non-horizontal/all-L two-CUBE geometry; D2 extend already genuine fixed
horizontal insertion maps to global canonical graded CUBE/VAR with actual
curve base change; D3 S4/S6↔Dolbeault GAGA, trace and lattice; D4 true Quillen
and Bott–Chern; D5 original-map constants/metric orientation; D6 legacy
universal bridge quarantined and contradiction directly recorded, while
fixed-map numerical Noether still relies on the original D2–D5 geometry;
D7 typecheck/CI/axiom audit still absent.

## Round 6: CUBE cancellation by two actual horizontal twist presentations

Commits `292a688`, `57c20e4`, `bb10f08`.

- `HorizontalCube/CofinalTwist.lean` proves (as an **uncompiled source
  candidate**) first-slot cross-effect additivity for a genuine signed
  horizontal word by induction on the original insertion and tensor
  associator. Transport across the actual sheaf isomorphism proves this
  for every horizontally presented H, not merely each one-step divisor.
- For arbitrary original L, two geometric presentation witnesses
  `hH : HorizontalPresentation H` and
  `hLH : HorizontalPresentation (L tensor H)` imply **full CUBE for L**.
  Cancellation uses actual Picard group equality, not an assumed cubicity
  field. The pre-existing two-CUBE bisection then proves both relative and
  (with external Mumford) absolute **Picard-class** RR for L.
- The trivial unit horizontal word and tensor closure supply the literal
  regression anchor for an already-horizontally-presented L.
- Critical qualification: the existence of a horizontal twist pair for
  *every* L is NOT proved. Algebraically the condition may amount to
  horizontal generation (since signed horizontal words should also be
  closed under inversion); it is a cleaner **geometric producer target**,
  not a claim that non-horizontal line classes have been covered.
  One must prove appropriate primitive/relative-ample section and
  finite-flat Cartier-divisor hypotheses, or treat vertical components.
- `CofinalTwistAudit.lean` contains six transitive axiom probes, unrun.
  No Lean compilation or CI has occurred.

**Gap list at Round 6 end:**
D1 prove cofinal horizontal presentations for **every** original invertible L,
or build genuine vertical CUBE directly (current proof only handles an
existing cofinal pair); D2 global canonical graded line-map CUBE/VAR and
geometric base-change; D3 real S4/S6↔Dolbeault GAGA and lattice; D4
Quillen/Bott–Chern on the real cohomological determinant; D5 full constant
orientation on the actual geometric map; D6 fixed-map arithmetic Noether
integration without the invalid bridge; D7 unrun typecheck/CI/axiom audit.

## Round 7: original S6 pairing map scalar extension, not abstract map algebra

Commits `867986a`, `4865d06`.

- `Divisor/CurveInsertionScalarExtension.lean` specializes the already
  proved `PairingMaps.crossEffect_baseChange` to the TWO genuine insertion
  maps `arithmeticInsertion C E N hN` and
  `arithmeticInsertion C E O_X`. It states an equality of actual
  determinant-line linear equivalences, not a Picard-class identity.
- The map retains the original finite-flat horizontal quotient lattice,
  its dual evaluation and the original S6 integral H0/H1 determinants. No
  generator or arbitrary scalar is selected.
- This removes a bounded D2 *scalar-extension naturality* subcase at a
  fixed original curve/divisor, conditional only on the compilation of the
  new specialized source.
- **Crucial nonclaim:** the theorem does NOT identify `RΓ(X_S,L_S)` with
  `S ⊗ RΓ(X,L)`; it is not cohomology-and-base-change for a geometric
  curve and is not the canonical global graded CUBE.
- `CurveInsertionScalarExtensionAudit.lean` contains an unrun axiom
  print; both are uncompiled candidates.

**Gap list at Round 7 end:**
D1 cofinal presentation/moving theorem or non-horizontal CUBE; D2 original
graded/global integral CUBE/VAR and the *geometric* base-change square
(scalar-extension subcase source added); D3 genuine S6 analytic GAGA,
Serre trace, lattice; D4 true geometric Quillen/Bott–Chern; D5 original
metric-map constants/conventions; D6 fixed-scalar Noether with original
data; D7 new sources remain uncompiled/unaudited.

## Round 8: inverse horizontal words and exact cofinal converse

Commits `803409f`, `ccb33b4`, `231fe7a`.

- `HorizontalCube/InverseWord.lean` constructs the original *sheaf-level*
  cancellation between each finite-flat signed horizontal Cartier step and
  its opposite sign, using `downFactorIso`, `downUpIso`, and the actual
  tensor commutor. A four-factor sheaf interchange glues those
  cancellations to entire finite signed horizontal words.
- `horizontalPresentationInverse` supplies a signed horizontal
  presentation of the actual inverse sheaf of an already presented
  original line, using `inverseLineIso` and inverse evaluation.
  This is stronger than merely negating the Picard class.
- `horizontalPresentationOfCofinal` proves the **converse** to Round 6:
  actual horizontal presentations of H and L tensor H construct an actual
  horizontal presentation of L by tensoring the given L tensor H word with
  the sign-flipped H word and cancelling via original sheaf isomorphisms.
- Therefore the Round 6 cofinal sufficient criterion is **not an extension
  of the horizontal class**. Its remaining geometric content is precisely
  to prove that every original L belongs to that class, for example via
  genuine relatively ample primitive horizontal sections plus control of
  vertical components. Do not count it as a solved arbitrary-L case.
- `InverseWordAudit.lean` added, NOT run. No local or CI Lean compiler was
  invoked. All source is unverified.

**Gap list at Round 8 end:**
D1 actual universal relative moving/primitive-section theorem sufficient
to express *every* locally rank-one sheaf by finite-flat signed
horizontal divisors, or genuinely separate vertical CUBE;
D2 canonical graded integral CUBE/VAR, presentation-independent signs
and **geometric** curve base change; D3 global identification of the already
constructed complementary holomorphic section carrier with H0 of the
original omegaAdj tensor L^-1, algebraic cup/residue trace naturality,
H0 algebraization and integral S4/S6 determinant base-change (local
cotangent/Jacobian frame transition is already constructed); D4 true Quillen
and Bott–Chern; D5 actual-map
normalization constants; D6 original fixed-scalar Noether integration;
D7 uncompiled/unaudited proof candidates and dependency reconciliation.

## Round 9: original geometric two-Cartier generators, no free CUBE data

Commits `6b183fd`, `3f6aa90`. Source-only, no Lean compilation or
kernel audit has been executed.

- New `HorizontalCube/TwoDivisorPresentation.lean` constructs the actual
  sheaf-level signed-word presentations of O(E) and O(-F) for two ORIGINAL
  effective relative Cartier divisors E,F finite flat over the base.
  Their tensor is the actual two-divisor line O(E-F), not a Picard-class
  representative chosen after the fact.
- `twoDivisor_cross` computes the **original** determinant cross-effect
  against any N as `Norm_E(N) * Norm_F(N)^-1`, using the existing proved
  finite-flat norm formula and the actual geometric sheaf tensor map.
- Given an ACTUAL isomorphism `O(E-F) ≅ L`, the module constructs L's
  signed horizontal presentation, proves this norm formula for L and
  specializes genuine CUBE and relative Picard-class RR. The absolute
  class identity consumes the separate Mumford input, as agreed.
- The unresolved geometric producer is now quite concrete: produce E,F
  and the sheaf isomorphism for every original invertible L. The two
  divisors are not postulated as arbitrary abstract CUBE data: they are
  actual finite-flat Cartier objects. The existence is **NOT PROVED**,
  and it may fail in a candidate construction if sections have vertical
  base components.
- **Vertical-divisor warning:** a vertical effective Cartier divisor
  has support that is a curve over a residue field, generally not finite
  flat over O_K. Its quotient can have H¹, so the existing finite-flat
  norm formula cannot simply be reused. One must use full supported
  derived determinant of cohomology, with H¹ and torsion retained,
  if a horizontal moving proof is unavailable.
- Companion `TwoDivisorPresentationAudit.lean` contains 9 UNRUN axiom
  print statements. Code is an UNVERIFIED source candidate.

**Gap list at Round 9 end:**
D1 prove universal geometric existence of E,F finite-flat Cartier with
O(E-F) ≅ L for every L, or prove supported vertical CUBE retaining
H¹; D2 canonical integral, *graded* determinant/Deligne pairing
coherence and geometric base-change (existing fixed-horizontal insertions
are proved); D3 original H0(omega L^-1) / GAGA / trace / lattice;
D4 cohomological Quillen and Bott–Chern; D5 actual normalized constants;
D6 original fixed-map Noether; D7 typechecking plus axiom and dependency
certification all pending.

## Round 10: two original S6 insertions and their source-kernel exchange

Commits:
- `47224b0`: `Divisor/OrderedArithmeticInsertion.lean`;
- `5db55de`: `Divisor/DoubleTwistCommutation.lean`;
- `8ab93ff`: `Divisor/DoubleTwistDeterminantTransport.lean`;
- `4d4dd79`, `f8cc2ee`: source-only transitive axiom audit files.
- `bde4130`: source-only namespace repair exposing the original `SerreLambda` integral determinant names in the two-stage insertion module.

Results (UNCOMPILED source candidates, not certified formal theorems):

1. `arithmeticTwoStageInsertion` constructs the original two-stage
   nonacyclic S6 determinant-line equivalence for genuine finite-flat
   Cartier E and F on original N, using the exact nonacyclic
   `arithmeticInsertion` maps. No H1 of N, N(-F), N(-F)(-E) is assumed
   to vanish. `arithmeticTwoStageInsertion_tmul` records the exact
   original value, not an arbitrary scalar.
2. `arithmeticThreeStageInsertionLeft/Right` give both parenthesizations
   for E,F,G; `arithmeticThreeStageInsertion_associator` specializes
   the already-proved ordinary tensor reassociation to the exact three
   geometric insertion maps, retaining their integral H1 carriers.
3. `doubleTwistDownCommutes` constructs the genuine sheaf-level
   isomorphism N(-F)(-E) ≅ N(-E)(-F), by tensoring the actual Cartier
   ideal sheaves, applying the existing sheaf tensor commutor, and
   transporting back through original kernel/tensor isomorphisms.
   It is not a Picard-class equality standing in for a map. **Uniqueness or
   compatibility with all independent presentation choices remains unproved.**
4. `arithmeticDoubleTwistLambdaEquiv` applies the existing
   `SerreLambda.arithmeticLambdaIsoMap` to that SAME constructed
   original sheaf isomorphism, producing an actual integral S6
   determinant-line equivalence between the two twist orders.
5. The exact remaining D2 **exchange square** is to identify
   the supported quotient determinant factors for E then F versus
   F then E, prove the canonical filtration comparison and original
   Koszul signs, and establish equality of the two composite
   insertion maps after applying that quotient comparison and the
   constructed S6 source-determinant map. Ordered associativity is
   *not* already commutativity of divisor insertion.
6. The source files and `#print axioms` audit files have NOT been
   compiled or executed. Some original import closures are large;
   no new whole-repository certification is asserted.

**Gap list at Round 10 end:**
D1 original universal two-finite-flat-divisor moving theorem, or
vertical supported determinant CUBE (retain H1); D2 finish the
ordered-to-reversed two-divisor S6 insertion **exchange square**
including quotient determinant filtration, Koszul signs, and
independence from embedding/presentation, then the global line-level
CUBE/VAR and geometric base change; D3 actual global dualizing
H0/Serre trace/GAGA/integral lattice; D4 actual Quillen and
Bott–Chern; D5 exact constants and original-map orientations;
D6 numerical Noether from fixed original geometric comparison;
D7 compilation and transitive axiom/source integration still open.

## Round 11: two exact quotient filtrations, integral determinant exchange

Source commits: `91903220334e6f7be25451e42211f8135e1c29fc`,
`bd2ad2ea8b5bca7e81e8f5d8e31fc56a388f345a`.
No Lean compilation, axiom execution or CI. These are SOURCE CANDIDATES.

Bisection target: the quotient-side E/F interchange from Round 10.

- The already existing `InsertionMaps.SubmoduleFiltration.quotientRow`
  constructs the genuine exact sequence `0 → B/J → M/J → M/B → 0`
  from any actual inclusion `J ≤ B`. Likewise `J ≤ C` gives the
  competing exact sequence `0 → C/J → M/J → M/C → 0`. They have the
  SAME literal middle quotient `M/J` and use the original inclusion,
  quotient and projection maps, not an assumed comparison.
- New `Divisor/DoubleQuotientFiltration.lean` applies the existing
  `rowDeterminantMap` (and its proved section-independence) to each of
  these exact rows. Its constructed `commonQuotientExchange` is an
  integral R-linear equivalence
  `Det(B/J) ⊗ Det(M/B) ≃ Det(C/J) ⊗ Det(M/C)`
  relative to the same specified integral determinant frames.
  It is not inferred from equal Picard classes or a chosen scalar.
- `commonQuotientExchange_triangle` records equality of the two
  original routes to the common determinant. Inverse and three-way
  cocycle candidates express strict compatibility when a third
  filtration is inserted. No independent exchange equation is a
  hypothesis.
- Precisely remaining: identify in the actual arithmetic curve
  `M=N`, `J=I_E I_F N`, `B=I_F N`, `C=I_E N` locally and globally;
  prove the inclusions and the resulting quotient/S6 finite-model
  isomorphisms, including H0 and H1 and any intersections. Then compare
  the actual `arithmeticTwoStageInsertion E F` and `F E` via
  `arithmeticDoubleTwistLambdaEquiv` and this particular quotient
  filtration exchange, with the geometric Koszul sign.
- Required data such as projectivity of each external quotient and
  original determinant frames are not arbitrarily supplied geometry:
  they must be instantiated by the existing finite-flat support and
  S6 original-model producers. The new generic lemma does NOT do that.
- The source is an uncompiled candidate and may require mechanical
  proof/API repairs. It does not certify full geometric DRR.

**Gap list at Round 11 end:**
D1 original finite-flat divisor moving/generation for all L, or true
vertical supported CUBE; D2 specialize constructed common-quotient
determinant exchange to the TWO ORIGINAL E/F supported quotient
filtrations and S6, prove two-stage insertion exchange including
Koszul signs; then global graded CUBE/VAR and geometric base change;
D3 original dualizing H0/trace + GAGA/S6 lattice; D4 Quillen/BC on
cohomological determinant; D5 exact constants/orientation on original
map; D6 fixed original comparison for numerical Noether; D7 proof
compilation, axiom and full branch integration.

## Round 12: actual affine ideal product, two quotient flags, and a finiteness obstruction

Source commits:
- `ef39a3ff944b18ce8f09a7c49c64d2190ad19115`: original ring-ideal producer;
- `38376377f1dcb3535625061ca7217cf871b6c145`: transitive axiom audit source, UNRUN;
- `b5b88352a6f562792a3505c7d469d2d6a3650907`: correct local-finiteness warning;
- `f1e1626129bd8f78e1d113c6494e2ac0c775aadb`: explicit inverse-map proof
  repair in the generic double-filtration source.

New source `Divisor/AffineIdealProductFiltration.lean` specializes the
generic Round 11 construction to ACTUAL ideals I,J in an R-algebra S
(the original surface's local affine ring), with the honest product I*J:

1. `affineIdealProduct_le_left/right` derive the two *original*
   submodule inclusions `IJ ≤ I` and `IJ ≤ J` over arithmetic base
   R using ring-ideal multiplication; no exactness premise is assumed.
2. `affineIdealProductRowLeft/Right` construct genuine exact R-linear
   quotient rows `0 → I/(IJ) → S/(IJ) → S/I → 0` and similarly J,
   via the repo's already-proved `SubmoduleFiltration.quotientRow`.
3. `affineIdealProductDetExchange` constructs the integral determinant
   exchange from both original quotient rows, using the same actual
   determinant of S/(IJ) and supplied genuine integral determinant
   models. Its triangle proof is a consequence of Round 11, not a
   separate exchange hypothesis.
4. **Critical arithmetic-base nuance:** `S/I` and `S/J` are
   generally **not projective over S**, so the needed projectivity is
   correctly stated over the base R. Even R-finiteness/projectivity
   is **NOT automatic on an arbitrary affine restriction** of a
   globally finite-flat divisor: over R=Z take S=Z[t] and divisor
   V(t)≅Spec Z; on the open D(p), the corresponding quotient is
   Z[1/p], NOT finite as a Z-module. Thus global finite-flatness
   cannot discharge the local determinant data/projectivity required
   by this affine chart lemma. A support-containing finite chart or
   original global pushforward/Čech/S6 descent must be constructed.
5. The actual map to the full geometric DRR quotient factors still
   needs the original sheaf ideal-product comparison, Čech model
   identification for B/A and C/A, trace/sign coherence, and the
   full two-stage E/F S6 insertion exchange square. No premature
   theorem completion is claimed.
6. NO Lean compilation, CI, or axiom audit was executed. Source
   correctness and transitive axioms remain to be certified.

**Gap list at Round 12 end:**
D1 arbitrary-line horizontal moving or genuine vertical supported
CUBE; D2 original sheaf product and support Čech/S6 comparison to
the concrete ideal-product quotient exchange, with crucial
affine-restriction nonfiniteness, graded Koszul sign, model/embedding
independence, full two-stage E/F exchange and global line-level
CUBE/VAR plus geometric base change; D3 genuine dualizing H0,
algebraic residue trace/GAGA/integral lattice; D4 original Quillen
and Bott–Chern metric; D5 exact original-map constants/orientation;
D6 fixed-map numerical arithmetic Noether; D7 unrun Lean typechecking,
transitive axioms and full-branch integration.

## Round 13: genuine affine ideal product on any coefficient module

Commits:
- `a90522b7ecf498a942243be87753829e65059894`:
  `Divisor/AffineCoefficientIdealProduct.lean` created;
- `34c5a992e6470f2b9ae59adabfad711981ec9206`:
  four explicit original-section quotient injection/projection formulas;
- `f8acbf2803c47f9329bfec9b47ede525220fb150`:
  focused transitive axiom probes, NOT executed.

Specific mathematical increment:

1. Round 12 treated only ideals I,J inside the affine chart
   ring S (i.e. the structure sheaf). The original DRR variation
   instead involves an arbitrary invertible coefficient sheaf N.
   `coefficientIdealBase` works over ANY S-module P, hence
   includes the genuine rank-one projective module of sections
   of N on an affine trivializing piece **without choosing a free
   generator**.
2. Using Mathlib's actual ideal-action associativity and inclusion,
   `coefficientIdealProduct_le_left/right` prove `(IJ)P ≤ IP`
   and `(IJ)P ≤ JP` as R-submodules; the original quotient
   rows
   `0 → IP/(IJ)P → P/(IJ)P → P/IP → 0` and
   `0 → JP/(IJ)P → P/(IJ)P → P/JP → 0`
   are built by `SubmoduleFiltration.quotientRow`, not assumed
   exact.
3. Four sectionwise theorem candidates prove that BOTH quotient
   projections and BOTH subquotient injections are literally the
   original maps induced by `P` and its ideal multiples,
   rather than unrelated determinant-module morphisms.
4. `coefficientIdealProductDetExchange` specializes the genuine
   integral `commonQuotientExchange` to these two coefficient
   quotient flags; its triangle identifies both routes through
   the SAME determinant of `P/(IJ)P`.
5. The important remaining geometric step is still to take these
   local algebraic maps to the ORIGINAL global
   `twistDown` / `restrictQuot` sheaf maps, push forward to
   the full curve and identify with the *unchanged*
   `commonCechTruncation` / S6 supported H0 determinant
   **without improperly assuming local R-finiteness**.
   After that, compare the actual two ordered S6 insertions,
   including Koszul sign, in one common global model.
6. NO Lean compilation, CI, or axiom printing was performed;
   all three commits are source-only candidates. This round does
   not assert D1 universal moving or global D2.

**Gap list at Round 13 end:**
D1 universal geometric finite-flat moving/presentation for every L
or true vertical supported CUBE; D2 globalize coefficient-ideal
product quotient maps to original Cartier sheaf sequences and S6
global finite-flat pushforward, avoiding the false affine-finiteness
premise; then prove determinant exchange with exact graded sign,
presentation/embedding independence, full canonical integral CUBE/VAR
and geometric base change; D3 identify original H0 of dualizing
coefficient, residue trace, GAGA and integral S6 lattice;
D4 original cohomological Quillen/Bott–Chern anomaly;
D5 exact normalization constants and sign on the same original map;
D6 fixed-map arithmetic Noether; D7 source typecheck, axiom audit and
full branch import/integration still unverified.

## Round 14: actual two-divisor S6 chain-map naturality and original coefficient inclusion square

Commits:
- `794826919dda503c70283526c4e2c39f9eaace12` — new
  `Divisor/DoubleInsertionCechNaturality.lean`;
- `3c7bbde8af750755da08145bfd6d1e3b60cd26af` — both
  original H0 supported-restriction zero consequences;
- `d1bed19c1ffe6773d761a8d68cacc0a1c6a68457` —
  actual two-path ideal-product coefficient inclusion commutativity;
- `10ddfcb700b210f9b6e3b377e1228b532447590f` —
  unrun focused transitive axiom probes.

1. `originalOrderedSheafInjection` is literally the composite
   of the TWO ORIGINAL Cartier kernel sheaf inclusions
   `N(-F)(-E) → N(-F) → N`, not a new comparison
   object or an abstract equality of Picard classes.
2. `originalOrderedCechInjection` maps that same geometric
   morphism into the unchanged two-term Čech smart truncations.
   `originalOrderedCechInjection_eq_twoStage` derives
   equality with the two geometric `curveInsertionExact`
   ambient injections using the existing established
   `commonCechTruncationMap_comp` and both original exact
   sequence map-identification theorems. In particular
   the original H1 cycle and torsion-carrying cokernel
   are not replaced by a fresh finite-dimensional model.
3. `originalOrderedCechInsertionH0` identifies the
   composite source H0 map with the composite of the
   original geometric cohomological inclusions.
   `originalOrderedCechFirstRestriction_zero`
   and `originalOrderedCechLastRestriction_zero`
   derive the two support-quotient annihilations from
   the EXISTING `acyclicInsertionRestriction_exact`;
   no acyclicity of N, N(-F) or N(-F)(-E) is assumed.
4. On the affine coefficient side, the two maps
   `(IJ)P → IP → P` and `(IJ)P → JP → P` are
   now constructed as ORIGINAL submodule inclusions.
   `coefficientProductInclusions_commute` proves
   strict equality on actual coefficient sections
   for every S-module P; this uses neither a chosen
   free generator of P nor any determinant assumption.
5. A precise bisection frontier is exposed by
   `originalOrderedCech_exchange_of_originalSheafSquare`:
   if the ONE CONCRETE diagram of the two original
   sheaf injection composites commutes under the
   already constructed `doubleTwistDownCommutes`,
   then the two actual S6 chain maps commute as
   well. The sheaf equality itself is NOT yet proved;
   local ideal inclusion commutativity needs comparison
   to the actual global kernel/pushforward morphisms.
6. Separately still needed: identify the two original
   supported quotient finite-flat S6 H0 determinants
   with the global ideal-product filtration, establish
   the correct determinant/Koszul sign of exchange,
   and prove equality of the corresponding
   `arithmeticTwoStageInsertion` maps. Ordinary
   chain-map commutativity is not the graded determinant
   exchange and is not a proof of global CUBE/VAR.
7. All four changes are UNCOMPILED Lean source
   candidates; the `#print axioms` source was NOT run.
   No D2 completion, H1 vanishing or analytic isometry
   is asserted.

**Gap list at Round 14 end:**
D1 universal horizontal two-Cartier moving/generation or genuine
vertical supported CUBE; D2 prove the ONE geometric original
double-kernel sheaf-inclusion square from the constructed
multiplication/tensor maps, identify both quotient filtrations
with the original finite-flat global S6 supported modules
without false affine finiteness, prove graded Koszul exchange
for actual two-stage insertions, then embedding/presentation
independence, global canonical integral CUBE/VAR and genuine
geometric base change; D3 global dualizing coefficient H0,
algebraic cup/residue trace, GAGA and S6 lattice; D4 actual
Quillen/Bott–Chern on the cohomological determinant; D5
exact constants and original-map orientation; D6 fixed-map
arithmetic Noether numerical assembly; D7 typecheck/
axiom audits/dependency integration outstanding.

## Round 15: original Cartier ideal multiplication commutes on the actual sheafified triple tensor

Commit series:
- `0251e88aba8d85ba3118febb8b1946a3704250ba`: new
  `Divisor/OriginalDoubleIdealMultiplication.lean`;
- `fc1dc70b3a8facc0d4798ba968b800ec30ec1a10`: actual
  sheafified equality with original coefficient sheaf target;
- `aaef367e4da7f0214dfcbe41d3f3dc4e90ff8978`: source-only
  audit;
- `ec037cbb7afc9495cf69a2aa6f08afdb4541ca47`:
  prove involutivity of the genuine tensor-factor swap;
- `8850c996babdbf478b10a38e3f05ce07d9419545`:
  add involutive-swap axiom probe, UNRUN.

Actual original mathematical producer:

1. The repository's `Divisor.TwistTensor.idealMulPresheaf` is
   the original morphism induced by multiplication of the
   **original** Cartier ideal sections with the **original**
   coefficient-sheaf section. Its target and domain are genuine
   presheaves of modules over the fixed `X.presheaf`.
2. `originalIdealPresheafSwap` is an independently constructed
   presheaf isomorphism built on every actual open from
   `TensorProduct.comm`. The naturality proof explicitly
   respects the ORIGINAL restriction maps; its square equals
   its inverse (`originalIdealPresheafSwap_symm`).
   This avoids silently identifying chart-frame commutors
   with canonical tensor symmetries.
3. `originalDoubleIdealAction` composes actual F and E
   multiplication in the genuine triple presheaf
   `(I_E ⊗ I_F) ⊗ N`. The competing
   `originalDoubleIdealActionSwapped` swaps the first
   two ORIGINAL ideals, then composes E and F in opposite
   order. `originalDoubleIdealAction_pure` proves equality
   on EVERY original open and original triple pure tensor
   by the intrinsic commutativity of `Γ(X,W)` acting on
   `Γ(N,W)`. The `originalDoubleIdealAction_exchange`
   proof extends it to equality of whole presheaf maps,
   not merely equal values on an invented free basis.
4. `originalDoubleIdealActionSheaf_exchange` passes the
   same specific two maps through genuine sheafification
   and the counit to the UNCHANGED original module
   sheaf N. It is an equality of source-sheaf morphisms,
   not a Picard-class identity and does not choose a
   scalar. Its source is expressly the sheafification of
   the **original raw triple tensor presheaf**; it is
   NOT assumed to be definitionally equal to either of
   the two iterated sheafTensor objects.
5. **Precisely remaining global double-kernel square:**
   identify the frame-built
   `HorizontalIteration.tensorCommLineIso` and
   `tensorAssocLineIso` used inside
   `doubleTwistDownCommutes` with the canonical
   multiplicative tensor symmetry and associativity,
   then prove that transporting the two iterated
   `twistDownTensorIso` maps through these coherences
   gives the original two kernel-inclusion composites
   of `originalOrderedSheafInjection`.
   The multiplication equality itself is now supplied
   as source, but the kernel/sheafification comparison
   is NOT done by this round.
6. Also still open: original supported quotient determinant
   filtration in global S6 models, graded/Koszul
   insertion exchange, canonicity/embedding/base change,
   and the independent D1 moving/vertical problem.
7. NO Lean compilation or executed kernel/axiom audit.
   These new Lean declarations are **unverified source
   candidates**. Pinned `mathlib4` SHA is
   `8f9d9cff6bd728b17a24e163c9402775d9e6a365`;
   no newer Mathlib API is assumed in the committed file.

**Round 15 convergence with other work on this SAME existing branch
(no duplicate reimplementation of that source):**

- Other committed original DRR sources now present:
  `Divisor/CanonicalTensorSymmetry.lean`,
  `Divisor/OriginalIdealMultiplicationSymmetry.lean`,
  `Divisor/DoubleTwistNormalizedSwap.lean` and their
  unrun `DoubleTwistNormalizedSwapAudit.lean`.
  These separately construct a normalized sheaf tensor commutor,
  a coefficient-module multiplication identity, and a normalized
  double Cartier kernel iso lifted to original S6 lines.
- `fbbf2fa4462563884373066d3620c3ab6c60abc1`
  trimmed this round's presheaf multiplication import to its
  direct original `TwistTensor` producer.
- `41625f92b817eff4eb6f29f7535aa40247d49971`:
  new `OriginalIdealCanonicalSwapAgreement.lean`,
  identifies the independently constructed
  `originalIdealPresheafSwap` with precisely the
  canonical presheaf braiding underlying
  `canonicalSheafTensorSwap`, on original pure
  sections. It also expresses the full original
  double multiplication exchange using THAT SAME
  normalized braiding as the newly committed
  `doubleTwistNormalizedSwapIso`, not a separate
  unspecified unit-valued swap.
- `7b4742b5debfd054d122d5ed0f1886ec31f8feb6`:
  unrun focused axiom probes for this agreement.
- **Sharper D2 residual:** multiplication plus its
  normalized braiding are now matched; what remains is
  to prove the ACTUAL double `twistDownTensorIso`
  map and the chart-constructed `tensorAssocLineIso`
  coherently realize this raw presheaf multiplication
  on the original kernel-inclusion morphisms.
  Do not count the `doubleTwistNormalizedSwapIso`
  as proof of its own inclusion-square naturality.
- The imported and new modules in both streams are
  **source-only**, with no Lean compilation or executed
  kernel audit.

**Gap list at Round 15 end:**
D1 prove arbitrary-original-L horizontal moving/generation
or vertical supported CUBE with its H1; D2 identify the original
frame-built double-kernel interchange with canonical
multiplication/braiding, derive the sheaf inclusion square
from the new actual sheafified multiplication equality,
then realize the quotient filtration in ORIGINAL S6 H0/H1,
finish signed actual insertion exchange, embedding/presentation
coherence, global integral CUBE/VAR and geometric base change;
D3 global actual dualizing H0, algebraic trace, GAGA
and integral determinant lattice; D4 cohomological Quillen
metric and Bott–Chern anomaly; D5 original-map constant
and 2π/Deligne orientation; D6 Noether arithmetic degree
for the same fixed integral geometric map; D7 unrun Lean
typecheck and transitive axiom/branch import audit.

## Round 16: original Cartier kernel inclusion IS sheafified ideal multiplication

Source commits on the EXISTING `codex/drr-branch`:
- `d70213c80dbfe2fc2947c01db8efd795ac68275f`:
  `Divisor/OriginalIdealSwapComparison.lean`, identifies the
  ACTUAL original Cartier-ideal presheaf `TensorProduct.comm`
  swap with precisely the canonical presheaf braiding, and
  their SHEAFIFIED maps;
- `e3521c4903aad7708b4ef20afbd0b59cdcea4767`:
  corresponding focused, UNRUN axiom probe;
- `d0a861ea2a5711d8a57faae8bbc70a0645e02c76`:
  `Divisor/OriginalKernelTensorMultiplication.lean`, moves
  from multiplication on raw original presheaf sections to
  the original geometric sheaf `twistDownTensorIso`;
- `281fae69f542baafc3a7e888c7d3c2cc10d42fc5`:
  focused, UNRUN axiom probe for that genuine kernel inclusion.

**Convergence / no duplicate credit:** another Round-15 producer
already established `originalDoubleIdealAction_exchange` and
`originalDoubleIdealActionSheaf_exchange`, including the original
presheaf product formula on every open, and integrated the
two independently produced tensor symmetry candidates in
`OriginalIdealCanonicalSwapAgreement`. This round consumes
that existing work instead of relabeling the already-proved
original double multiplication identity.

**Concrete new mathematical increment:**

1. `originalIdealActionSheaf` is defined as the ACTUAL
   `sheafTensorLift` of `idealMulPresheaf ι N`,
   the original sectionwise Cartier multiplication map.
   The target is the ORIGINAL coefficient sheaf N.
2. `twistDownTensorIso_homEquiv` identifies the actual
   repo `twistDownTensorIso ι N hN` with its original
   `idealMulKernel ι N` under the existing
   `sheafTensorHomEquiv` sheafification adjunction.
   The proof follows the actual source-normalization
   already used by `chartTensorIso_homEquiv`.
3. `originalIdealActionSheaf_tmul` proves the original
   pure-section rule
   `a ⊗ n ↦ (kernel.ι(η_O) a) • n`
   without a chosen trivializing generator.
4. Most importantly,
   `twistDownTensorIso_comp_originalKernelInclusion`
   is an EQUALITY OF ORIGINAL SHEAF MORPHISMS:
   `(twistDownTensorIso ι N hN).hom ≫
     (insertionSequence ι N).f =
     originalIdealActionSheaf ι N`.
   It consumes the ALREADY-PROVED
   `idealMulKernel_comp_ι` for the original presheaf,
   `sheafTensorSection_post`, and
   `sheafTensorSection_hom_ext`; it does not
   postulate desired CUBE, choose a determinant scalar or
   assume global pure tensor surjectivity.
5. This is the **single-step original kernel multiplication
   normalization** needed in the two-Cartier exchange.
   It must still be combined with the ORIGINAL
   iterated sheaf tensor associator normalization and
   the now-matched canonical symmetry to prove that the
   two FULL double-kernel inclusions commute under the
   constructed double-twist isomorphism. Subsequently
   compare the ORIGINAL supported quotient S6 determinant
   filtrations with graded Koszul signs and true
   embedding/presentation/base-change canonicity.
6. NO Lean compilation or executable axiom audit was run;
   all Round-16 theorems are explicitly UNVERIFIED
   source candidates, not certified kernel proofs.

**Gap list at Round 16 end:**
D1 P0 universal finite-flat horizontal divisor presentation/
moving theorem for arbitrary original L, or true vertical
supported CUBE retaining derived H1;
D2 P0 prove the *iterated associator / double-kernel*
sheaf inclusion exchange using the new original
single-kernel multiplication theorem, then identify both
original global finite-flat supported quotient determinant
filtrations and their S6 models (without erroneous affine
R-finiteness), prove Koszul-signed actual two-stage
insertion exchange and assemble global graded
canonical integral CUBE/VAR, embedding independence
and geometric base change;
D3 P1 geometric H0 of omegaAdj⊗L^-1, Serre residue
trace naturality, H0 GAGA and S6 integral lattice;
D4 P1 actual Quillen norm and Bott–Chern anomaly;
D5 P1 2π constants and original-map orientation;
D6 P1 fixed-scalar numerical Noether for the SAME
integral geometric comparison;
D7 P2 typechecking, transitive axioms and branch-wide
integration unrun.

## Round 17: original double-kernel inclusion reduced to two sheafified ideal actions

Commits on the EXISTING `codex/drr-branch`:
- `65797a401deb10b7decb5f5944991b1cba4ba073`: source
  `RequestProject/DRR/Divisor/DoubleKernelActionNaturality.lean`;
- `d2bf1a0ffe318fcddfdbec42b309422735509c09`: UNRUN
  focused transitive `#print axioms` source
  `DoubleKernelActionNaturalityAudit.lean`.
No Lean compilation, kernel certification or CI was run.

The Round 16 single-divisor conclusion was
`twistDownTensorIso(E,M) ≫ (N(-E)→N) =
  originalIdealActionSheaf(E,M)` on ACTUAL sheaf morphisms.
The new source proves the next, genuinely two-stage link:

1. `originalIdealActionSheaf_naturality` proves, for ANY original
   coefficient sheaf map `f:N→M`, equality of the two actual maps
   `I_E⊗N → M`:
   `sheafTensorMap(id,f) ≫ originalIdealActionSheaf(E,M)
      = originalIdealActionSheaf(E,N) ≫ f`.
   The proof uses existing `sheafTensorSection_map`,
   the exact pure-section normalization of the original multiplication,
   and `Scheme.Modules.Hom.app_smul`. No global trivialization
   or arbitrary scalar.
2. `originalOrderedSheafInjection_firstTensorFactor` uses the
   original Round 16 equality to identify the geometric
   composite `N(-F)(-E)→N(-F)→N` after its **first** original
   tensor-kernel iso with ideal action by E followed by the
   original inclusion of N(-F) into N.
3. `originalOrderedSheafInjection_asTensorAction` applies
   the actual new naturality equality to rewrite this composite
   as `sheafTensorMap(id, N(-F)→N) ≫
   originalIdealActionSheaf(E,N)`.
   This is the original sheaf-inclusion square, not a Picard
   class formula.
4. `originalOrderedSheafInjection_doubleTensorAction`
   precomposes with the **second** true original
   `twistDownTensorIso(F,N)`, then uses existing
   `sheafTensorMap_comp` and the single-Cartier
   normalization to identify the COMPLETE ordered
   original two-kernel inclusion with the genuine nested action:
   `I_E⊗(I_F⊗N)
       →[id⊗originalIdealActionSheaf(F,N)]
     I_E⊗N
       →[originalIdealActionSheaf(E,N)] N`.
   No assumption on kernel/middle H¹; the original
   modules and their maps are unchanged.
5. This construction also works in the REVERSED order by
   interchanging E,F in the same theorem. Together with the
   Round 15 true original raw-presheaf multiplication symmetry,
   it narrows the last source-side D2 obstruction to the
   *triple sheafification associator / two-ideal tensor swap*
   compatibility with the ORIGINAL iterated tensor
   line construction. The geometric two-kernel inclusion
   exchange itself is NOT yet claimed. The existing
   `doubleTwistDownCommutes` remains frame-constructed,
   and its equality with the intrinsically normalized
   `doubleTwistNormalizedSwapIso` is also unproved.
6. After this source-square, the original GLOBAL finite-flat
   supported quotient S6 models still need the filtration
   exchange, graded Koszul signs, two-stage determinant
   insertion naturality, embedding/presentation independence,
   and curve *geometric* base change. Class-level RR is not
   the same as these canonical integral maps.

**Gap list at Round 17 end:**
D1 P0 prove original universal finite-flat horizontal
two-Cartier presentation/moving for every L, or true
derived vertical supported CUBE retaining H¹;
D2 P0 normalize the triple-sheafification associator
and original tensor swap of the two now-identified
nested ideal actions, thereby prove the original
two-kernel inclusion exchange; then globalize both
supported quotient filtrations in genuine S6 models
without invalid affine base-finiteness, prove the graded
Koszul signed integral insertion square, assemble
globally canonical integral CUBE/VAR, and verify
embedding independence plus genuine geometric base change;
D3 P1 original geometric H⁰(ω⊗L⁻¹), algebraic
cup/residue trace, H⁰ GAGA and integral S6 lattice;
D4 P1 true cohomological Quillen metric and
Bott–Chern anomaly;
D5 P1 normalization constants (including 2π) and
the same original-map orientation;
D6 P1 fixed-map arithmetic numerical Noether;
D7 P2 all source candidates from this round still
uncompiled, transitive kernel axioms and entire branch
integration unverified.

## Round 18: original frame tensor commutor equals intrinsic symmetry

Commits on the SAME existing `codex/drr-branch`:
- `db5dd02be7a9ede975e5dc967738ae7c9500070f`:
  `Divisor/ChartTensorSwapNormalization.lean`,
  plus `1d89cd788401736ad62a1aebed28586d6b3d6c3e`
  categorical isomorphism-injectivity source repair;
- `31fa9db9fc2fcc3afaf6dbd3410413eca4bf3568`:
  `Divisor/FrameTensorSwapCoherence.lean`;
- `40887e04715a85e7036b1e232af9f671d4d43f79`:
  `Divisor/OriginalDoubleTwistSwapAgreement.lean`;
- `77bb42a49ca858053cd0130369bc8b66b48681da`:
  `Divisor/ChartTensorAssociativity.lean`;
- `a802aae3e811bc8ee174b6add070d301eb1b7c62`:
  focused `FrameTensorCoherenceAudit.lean` containing
  transitive `#print axioms` probes, **NOT EXECUTED**.

Mathematical results proposed as UNCOMPILED Lean source candidates:

1. `chartTensorProductSections_comm` compares two genuinely
   original `chartSecMul` maps on every original open. It
   proves the componentwise multiplication identity
   `x_i*y_i=y_i*x_i`, with SAME product cocycle.
2. `originalChartSwapIso` is the EXACT middle
   `chartTensorIso forward ≪≫ chartTensorIso(reverse).symm`
   used in the original common-frame
   `HorizontalIteration.tensorCommLineIso`.
   `originalChartSwapIso_eq_canonical` derives
   equality with `canonicalSheafTensorSwap`
   as an actual original sheaf morphism, using BOTH existing
   `chartTensorIso_section` normalizations and the genuine
   `sheafTensorSection_hom_ext` sheafification adjunction.
   It never assumes that every global tensor-sheaf section is
   an unsheafified pure tensor.
3. `tensorCommLineIso_eq_canonical` then transports this
   identification across the TWO original common-frame
   `lineFrameIso` maps and cancels the changes using
   the previously constructed genuine
   `canonicalSheafTensorSwap_naturality`.
   Thus the frame-derived commutor and intrinsic symmetric
   sheafification braiding are proposed to be the SAME
   original source morphism, not just isomorphic lines.
4. `doubleTwistDownCommutes_eq_normalized` substitutes that
   commutor equality into the original double Cartier kernel
   twist, preserving both original `twistDownTensorIso`
   maps and frame-built associators. It identifies the
   older original sheaf iso with
   `doubleTwistNormalizedSwapIso`, rather than treating
   them as two free maps differing by an unknown unit.
   `arithmeticDoubleTwistLambdaEquiv_eq_normalized`
   carries the same comparison to the original *integral*
   S6 determinant-line transport using the EXISTING
   `arithmeticLambdaIsoMap`. This is NOT yet the
   double-insertion comparison square.
5. `chartTensorProductSections_assoc` proves the ORIGINAL
   threefold multiplication `(x*y)*z=x*(y*z)`
   on every genuine original chart. Both parenthesizations
   land in the SAME cocycle target
   `productChartCocycle (productChartCocycle g h) k`,
   using the explicit `mul_assoc` transition in
   the alternate parenthesization. This is the exact
   **local algebraic producer** needed for the remaining
   global frame-built `tensorAssocLineIso` normalization.
6. **Precise remaining D2 source problem:** prove that the
   frame-built `tensorAssocLineIso` maps a double
   sheafified pure section tensor
   `(e⊗f)⊗n` to `e⊗(f⊗n)` under the original
   `sheafTensorSection` units. This requires the
   sheafification/counit plus chart-coordinate coherence,
   NOT only the local algebraic associativity above.
   Combine it with the NOW-COMPARED commutor and the Round 17
   `originalOrderedSheafInjection_doubleTensorAction`
   to establish the full original double-kernel sheaf
   injection square. Then carry it to S6.
7. **Not proved:** genuine original global supported quotient
   S6 determinant-line filtration exchange, Koszul signs,
   complete ordered `arithmeticTwoStageInsertion`
   comparison, arbitrary original-L moving/vertical CUBE,
   embedding/presentation or geometric base change,
   Quillen anomaly and final DRR isometry.
   No compilation, CI or transitive kernel audit was run.
   The new source may need mechanical API/proof repairs.

**Gap list at Round 18 end:**
D1 P0 universal true two-finite-flat-Cartier moving/
presentation for every original L, or derived vertical
supported CUBE with H1;
D2 P0 normalize original FRAME-BUILT THREE-FACTOR
`tensorAssocLineIso` using the new local chart
multiplication associativity and real sheafification
units; combine with now-compared commutor and actual
double-kernel multiplication to prove the original sheaf
inclusion exchange; then global S6 supported-quotient
filtration, graded/Koszul signed two-stage integral
insertion, global canonical integral CUBE/VAR,
embedding/presentation independence and genuine
geometric base change;
D3 P1 actual dualizing-coefficient H0, algebraic
Serre residue trace naturality, genuine H0 GAGA and
integral S6 determinant lattice comparison;
D4 P1 cohomological Quillen metric/Bott–Chern anomaly;
D5 P1 actual-map 2π and Deligne/Faltings normalization;
D6 P1 original fixed-map numerical arithmetic Noether;
D7 P2 unrun typechecking, transitive axioms and full
branch integration.

## Round 19: original threefold sheaf associator through the real S6 source exchange

All changes are on the SAME pre-existing `codex/drr-branch`; NO Lean
compilation, kernel verification, CI or axiom printing was run.
Every new theorem is an **UNCOMPILED SOURCE CANDIDATE**, and may need
mechanical Lean API/elaboration repairs before the conclusion is certified.

**Committed source sequence** (each step uses actual original objects):
- `a15faf8813`, `a2e37ea109`:
  `Divisor/ChartTensorTripleAssociator.lean` constructs the two genuine
  nested chartTensor sheaf paths to one product-cocycle chart line,
  and proves their original nested-pure-section normalization,
  using the already written triple chart multiplication identity.
- `dbc53198e4`:
  `Divisor/FramedTensorTripleAssociator.lean` transports both actual
  chart paths through arbitrary original line-bundle frame
  isomorphisms and gives the nested-pure normalization for the
  resulting actual frame associator.
- `fd29fa7ee3`:
  `Divisor/OriginalTensorAssociatorNormalization.lean` specializes
  those frame computations to the EXACT common-frame choices
  in the PRE-EXISTING `HorizontalIteration.tensorAssocLineIso`.
  The proposed `tensorAssocLineIso_section` says that its genuine
  module-sheaf morphism sends
  `(x⊗y)⊗z` to `x⊗(y⊗z)` under the TWO
  original sheafification units.
- `926e326cae`:
  `Divisor/OriginalNestedTensorSwap.lean` combines that
  original frame-built associator with the Round-18 matched
  canonical/frame commutor to construct the ACTUAL
  `F⊗(G⊗H) ≅ G⊗(F⊗H)` sheaf iso. It proves the precise
  nested pure-section law
  `x⊗(y⊗z) ↦ y⊗(x⊗z)`.
- `d935d27796`:
  `Divisor/OriginalDoubleKernelPureExchange.lean` forms the
  actual nested Cartier ideal multiplication sheaf maps and
  proves `a⋅(b⋅n)=b⋅(a⋅n)` on EVERY original nested pure
  section using true `idealMulPresheaf` multiplication.
- `6c6fc58711`:
  `Divisor/NestedTensorLocalSections.lean` derives from the
  ALREADY-PROVED
  `sheafTensorSection_surjective_on_frame` that every
  original section of `G⊗H` is **locally** representable by
  a sectionwise tensor after restriction to a common rank-one
  frame. It does **NOT** assert the generally FALSE
  global surjectivity `Γ(G)⊗Γ(H)→Γ(G⊗H)`.
- `588ff6a49a`:
  `Divisor/SheafTensorSectionRestriction.lean` states the
  genuine section restriction square for the original
  sheafification unit (from naturality of that same
  adjunction unit) and for original O-module sheaf maps.
- `e7cd5fe0b3`:
  `Divisor/NestedSheafTensorHomExt.lean` upgrades the
  nested-pure test to a true ORIGINAL SHEAF-MORPHISM
  extensionality theorem for locally rank-one inner factors,
  using local tensor-section surjectivity and
  `TopCat.Sheaf.eq_of_locally_eq'` to glue the pointwise-open
  equalities. No false global tensor-section hypothesis.
- `0c4137a9a8`:
  `Divisor/NestedIdealActionSheafExchange.lean` applies
  that sheaf locality theorem to the earlier exact
  original two-Cartier multiplication law, yielding an
  equality of the ENTIRE nested ideal-action sheaf
  morphisms under the matched intrinsic swap.
- `4c47968515`:
  `Divisor/OriginalDoubleKernelExchange.lean` constructs
  `originalDoubleKernelTensorIso`, the two unchanged
  original `twistDownTensorIso` maps, and uses Round 17's
  `originalOrderedSheafInjection_doubleTensorAction`
  plus new nested-action exchange to derive:
  `originalDoubleKernelSheafInsertion_exchange`,
  an equality of the TWO original geometric Cartier
  kernel-inclusion composites (with the normalized swap);
  and `originalDoubleKernelS6Cech_exchange`, the precise
  exchange equality for the unchanged ORIGINAL S6
  `commonCechTruncation` chain maps, via the existing
  `originalOrderedCech_exchange_of_originalSheafSquare`
  and Round-18 equality of the old and normalized swaps.
- `e8207760dc`: new
  `OriginalDoubleKernelExchangeAudit.lean`, 18 named
  `#print axioms` commands, ALL **UNEXECUTED**.

**Crucial bisection conclusion (not full D2 completion):**
the original double-Cartier kernel SHEAF and original S6 SOURCE CHAIN
exchange now have an end-to-end proposed source proof through
actual tensor/ideal multiplication and correct sheaf gluing,
with NO freely assumed CUBE, DRR or H¹-acyclicity.
This does **NOT** give an isomorphism of the two supported-quotient
INTEGRAL DETERMINANT LINES, the graded/Koszul scalar/sign,
or equality of the TWO ORIGINAL `arithmeticTwoStageInsertion`
integral linear equivalences. Source-only proofs are not
certified until Lean typechecks and audits their dependencies.

**Gap list at Round 19 end:**
- **D1 P0**: actual universal moving/primitive-section theorem giving
  finite-flat horizontal `E,F` with `O(E-F)≅L` for EVERY original
  invertible `L`, or a genuinely supported VERTICAL derived
  determinant CUBE retaining H¹ and torsion.
- **D2 P0**: realize the true two-Cartier supported-quotient
  filtration in the ORIGINAL global finite-flat H⁰/S6 models
  (no assumption of arbitrary affine R-finiteness); construct the
  corresponding two integral quotient determinant comparison maps,
  prove Koszul sign, and establish equality of the actual
  `arithmeticTwoStageInsertion E F` and `F E`
  after the source chain square. Then upgrade to
  canonical globally graded integral CUBE/VAR for arbitrary L,
  presentation/embedding independence, and GENUINE geometric
  curve base-change. The new source sheaf/S6 exchange is
  **UNCOMPILED**, not accepted certification.
- **D3 P1**: genuine global original H⁰(omegaAdj⊗L⁻¹),
  algebraic cup/residue trace, H⁰ GAGA and ORIGINAL S6
  integral determinant-lattice comparison.
- **D4 P1**: true cohomological Quillen determinant norms and
  Bott–Chern anomaly on the same actual geometric map.
- **D5 P1**: normalized original map constants, signs,
  2π factors and Deligne/Faltings/Jorgenson/Wentworth comparisons.
- **D6 P1**: fixed-original-comparison scalar Noether arithmetic
  degree, without the impossible universal isometry degree bridge.
- **D7 P2**: typecheck/repair all new sources, run transitive
  axiom probes, whole-branch dependency and CI certification
  (user-requested NO compilation maintained this round).

## Round 20: ACTUAL global common double-Cartier supported quotient and S6 quotient filtrations

Commits, all to the SAME EXISTING `codex/drr-branch` (NO compilation):
- `b1350a1d24aeb335667c192acda8ee3462fc999a`:
  `Divisor/OriginalDoubleSupportedQuotient.lean`;
- `14f4a88d7c696fa4a02cfd556128efdb884466f0`:
  `Divisor/OriginalDoubleSupportedCech.lean`;
- `2f3d33ed74b89063dfe3f7e0de43f1e2e0f2fcb0`:
  `Divisor/OriginalDoubleSupportedExactSequence.lean`;
- `3b4229fea8cbc1bbaf43ceccb9c7c345ebcdbbcb`:
  `Divisor/OriginalDoubleSupportedFiltration.lean`;
- `56896a5a24acafc39f98c5ef5b0ff019190a0ed4`:
  `Divisor/OriginalDoubleSupportedCechFiltration.lean`;
- `4b6cd3f72be61c5cc7c93ff4c176b59cf26ef700`:
  `Divisor/OriginalDoubleSupportedDiamond.lean`;
- `d947e740dec0e57cbf039d74a3d7618d161353da`:
  26 focused `#print axioms` probes in
  `OriginalDoubleSupportedGeometryAudit.lean`, ALL UNEXECUTED.

**Bisection problem attacked:** previous rounds had actual two-stage
kernel sheaf/S6 map exchange, but NO GLOBAL common supported quotient
whose TWO finite-flat quotient filtrations could be compared.
The previously proposed affine ideal-product quotient lattice is
not automatically R-finite on arbitrary affine restrictions.

**New genuine original geometry, as UNCOMPILED SOURCE CANDIDATES:**

1. `originalDoubleSupportedQuotient C E F N` is the ACTUAL
   category-of-O_X-module-sheaves cokernel of
   `originalOrderedSheafInjection C E F N :
     N(-F)(-E) → N`.
   It is NOT a quotient of global H⁰(N), a fabricated Picard
   class, or a claim that an arbitrary affine restriction is
   R-finite.
2. `originalDoubleSupportedQuotientSwap` is the actual
   `cokernel.mapIso` of the previously constructed
   E/F original double-kernel source isomorphism
   OVER THE IDENTITY OF N.
   `originalDoubleSupportedQuotientSwap_projection`
   asserts compatibility with the SAME geometric quotient
   map out of N. This gives one global total quotient
   Q_{E,F}(N) independent of insertion order up to the
   explicitly constructed isomorphism.
3. The ACTUAL original F- and E-restriction sheaf maps
   `N → restrictQuot F N` and `N → restrictQuot E N`
   factor through the SAME original total quotient, by
   the cokernel universal property and the actual quotient
   order swap. Both factorization identities are included.
4. `OriginalDoubleSupportedExactSequence.lean`
   specializes the PINNED Mathlib
   `kernelCokernelCompSequence_exact` snake-lemma result to
   the two ACTUAL original Cartier kernel embeddings
   `N(-F)(-E)→N(-F)→N`. It proves source candidates
   that both inclusions and their composite are
   monomorphisms using ORIGINAL
   `insertionSequence_shortExact`.
   The resulting canonical long exact original SHEAF
   sequence relates
   `coker(N(-F)(-E)→N(-F))`,
   `coker(N(-F)(-E)→N)`,
   and `coker(N(-F)→N)`.
   It does not postulate quotient exactness as a free field.
5. `originalInnerCokernelIsoSupport` identifies the first
   cokernel with the **ACTUAL original finite-flat E-supported
   quotient sheaf of N(-F)**, using uniqueness of cokernels
   and the already proved `ShortExact.gIsCokernel`.
   `originalInnerSupportToDoubleQuotient` is the genuine
   map of that E-supported quotient into the SAME global
   total quotient. Its projection identity is proved from
   original categorical cokernel maps.
6. The concrete supported sheaf sequence
   `Q_E(N(-F)) → Q_{E,F}(N) → Q_F(N)`
   has zero composite by original sheaf exactness, not a
   separately assumed determinant equation. The opposite
   order `Q_F(N(-E)) → Q_{E,F}(N) → Q_E(N)`
   is transported through the ACTUAL E/F cokernel isomorphism
   and its zero composite is also proved as source.
   Thus both original finite-flat quotient filtrations
   now have LITERALLY THE SAME middle geometric sheaf.
7. `OriginalDoubleSupportedCech.lean` and
   `OriginalDoubleSupportedCechFiltration.lean`
   pass the same sheaf maps to unchanged
   `commonCechTruncation` and prove chain-map equalities
   with BOTH genuine original `curveInsertionExact`
   ambient restrictions and inclusions. Full original
   degree-one cycle terms are preserved.
   In particular the E-support→Q_total square with
   `N(-F)→N` is an explicit ORIGINAL S6 chain-map square,
   not an equality asserted only after scalar extension.
8. Scope/certification boundary: these are ALL UNCOMPILED Lean
   source candidates. The kernel-cokernel long exact source
   and one-step monos imply the expected short exact
   quotient filtration mathematically, but a separately
   named explicit `ShortExact` theorem for the particular
   E/F supported pair is NOT YET formalized. Likewise NO
   globally finite-projective H⁰ producer for Q_total is
   proved in this round; the actual determinant lattice,
   Koszul signed quotient exchange and equality of the
   TWO ORIGINAL `arithmeticTwoStageInsertion` maps remain
   open. The global projectivity must be obtained from
   genuine finite-flat E/F supported cohomology, not
   arbitrary affine section modules.
9. No Lean compilation, transitive axiom printing, CI
   or whole-branch import check was run. The new source
   is NOT accepted kernel-certified formalization.

**Gap list at Round 20 end:**
- **D1 P0**: prove original universal finite-flat horizontal
  moving/presentation E,F for every line L, or a genuine
  vertical supported derived CUBE retaining all H¹/torsion.
- **D2 P0**: finish explicitly named original SHEAF
  `ShortExact` for each of the two global supported
  filtrations; derive H¹(Q_total)=0 and finite
  projectivity of original H⁰(Q_total), using genuine
  finite-flat support plus long exact cohomology. Produce
  ORIGINAL S6 integral determinant data for Q_total,
  identify its lattice under both filtration maps and
  prove their graded Koszul-signed exchange, then equality
  of the original `arithmeticTwoStageInsertion E F`
  vs `F E` after original source/S6 swap. Finally
  globally canonical graded integral CUBE/VAR,
  embedding/presentation independence and genuine
  geometric curve base change.
- **D3 P1**: global original H⁰(ω⊗L⁻¹), algebraic
  cup/residue Serre trace, genuine GAGA and S6
  integral determinant-lattice comparison.
- **D4 P1**: attach true cohomological Quillen
  determinant norms and Bott–Chern anomaly.
- **D5 P1**: original-map exact constants, Koszul signs,
  2π and Deligne/Faltings/Jorgenson/Wentworth normalization.
- **D6 P1**: fixed-map arithmetic numerical Noether,
  without the impossible universal isometry-degree bridge.
- **D7 P2**: typechecking and repair of all uncompiled
  sources, transitive `#print axioms`, and branch
  integration/dependency certification, all deferred.

## Round 21: BOTH original global finite-flat supported filtrations are genuine ShortExact diagrams

**Opening gap status before this iteration:** D1 (universal moving or vertical
CUBE), D2 (the ACTUAL two E/F global supported SHEAF filtrations from
Round 20 were only complexes with zero composite, not yet proven
short exact; hence no canonical H0 exact rows or determinant
exchange), D3 (Serre/GAGA), D4 (Quillen/Bott–Chern), D5
(constants), D6 (Noether), D7 (all new source uncompiled).

**New source commits on the SAME existing `codex/drr-branch`,
without running Lean compilation:**

- `8154da7c4a6b6cef890a544908ead81a52ad7424` — creates
  `Divisor/OriginalDoubleSupportedShortExact.lean`.
- `48b68973a3ab84e346bae37914216af699d281a7` —
  repairs the literal original cokernel isomorphism square
  in that file by inverse cancellation.
- `bdd8f2fef9eea89c608514023c99360787d2390a` —
  creates `Divisor/OriginalDoubleSupportedBothShortExact.lean`.
- `0d375686f078d73c321239046ff37416e3d71e6a` —
  creates `Divisor/OriginalDoubleSupportedH0Transport.lean`.
- `0a96bc4c2e22e13bcb6407d0e333c40d958f7feb` —
  creates `Divisor/OriginalDoubleSupportedShortExactAudit.lean`,
  17 targeted transitive `#print axioms` probes, ALL UNEXECUTED.

**Mathematical work written as UNCOMPILED Lean proof candidates:**

1. The old Round-20 original maps were
   `Q_E(N(-F)) → Q_{E,F}(N) → Q_F(N)` with
   zero composite. **Zero composite alone does NOT prove exactness.**
   We therefore use the PINNED actual
   `kernelCokernelCompSequence_exact` at the exact
   original inclusion pair `N(-F)(-E)→N(-F)→N`.
   The resulting canonical 3-term cokernel sequence
   `coker(f)→coker(fg)→coker(g)` is exact.
2. To prove the first arrow is MONO, not assume it,
   `originalDoubleRawCokernel_mono` constructs the
   specific pullback square of the ORIGINAL inclusion
   `f : N(-F)(-E)→N(-F)` over the genuine monomorphism
   `g : N(-F)→N`. It applies
   `IsPullback.of_vert_isIso_mono` and PINNED
   `Abelian.mono_cokernel_map_of_isPullback`.
   The last map is EPI by the genuine
   kernel-cokernel sequence endpoint instance.
   `originalDoubleRawCokernel_shortExact` packages
   this genuine raw cokernel triple as `ShortExact`.
3. The ALREADY CONSTRUCTED original one-step Cartier
   `ShortExact` sequences identify
   `coker(f) ≅ restrictQuot E.ι (twistDown F.ι N)`
   and
   `coker(g) ≅ restrictQuot F.ι N`
   by uniqueness of the cokernel, with explicit
   original restriction-map normalizations.
   `originalDoubleSupportedShortComplexIso` is an
   isomorphism of entire original short-complex DIAGRAMS,
   not unrelated object isomorphisms.
   `originalDoubleSupportedShortExact` transports raw
   `ShortExact` across that isomorphism, producing
   an explicit SOURCE CANDIDATE for the true sheaf-level
   sequence
   `0→Q_E(N(-F))→Q_{E,F}(N)→Q_F(N)→0`.
4. The other order `F,E` is independently short
   exact by interchanging E,F. Its middle sheaf is
   `Q_{F,E}(N)`; the EXISTING original
   `originalDoubleSupportedQuotientSwap` identifies
   it with the literal original
   `Q_{E,F}(N)`.
   `originalDoubleSupportedOtherShortComplexIso`
   transports the entire second diagram, preserving
   the two genuine supported endpoint maps.
   `originalDoubleSupportedOtherShortExact`
   is the proposed second genuine original sheaf
   short-exact row
   `0→Q_F(N(-E))→Q_{E,F}(N)→Q_E(N)→0`.
   Thus the two rows have the SAME actual middle
   original module sheaf; no abstract class or
   arbitrary comparison scalar has been supplied.
5. `OriginalDoubleSupportedH0Transport.lean`
   identifies ALL FOUR original supported inclusion/
   projection morphisms on `H0` with their native
   `commonCechTruncation` S6 degree-zero cycle
   maps, via the previously established
   `commonCechTruncationH0_naturality`. No new finite
   model is invented. This is the real interface
   needed for passing from the two sheaf-level
   short-exact filtrations to integral S6 determinants.
6. **Precise remaining D2 producer:** convert the two
   original sheaf `ShortExact` rows to actual
   cohomology long exact sequences; use
   finite-flat support `H^q=0` for q>0 to
   prove exactness of the two GLOBAL H0 rows,
   `H¹(Q_{E,F})=0`, finite/projective
   `H0(Q_{E,F})`, and construct its ACTUAL
   integral determinant data. Then compare the TWO
   genuine determinant filtrations with their graded
   Koszul sign and show the ORIGINAL
   `arithmeticTwoStageInsertion E F` and `F E`
   maps agree after the sheaf/S6 source swap.
   The earlier generic `commonQuotientExchange` is
   NOT a substitute for this geometric/S6 attachment.
7. **Verification boundary:** all newly committed proofs
   are SOURCE CANDIDATES and may need Lean API repairs.
   Neither compilation, transitive `#print axioms`,
   whole-branch integration nor CI was run.
   DO NOT count the actual supported ShortExact rows
   as kernel-certified until those checks are performed.

**Remaining gap list at Round 21 end:**

- **D1 / P0:** prove genuine universal horizontal
  two-finite-flat-Cartier moving/presentation for
  arbitrary original L, or derived vertical supported
  CUBE preserving H¹/torsion; no free existence assumption.
- **D2 / P0:** promote both original global supported
  SHEAF `ShortExact` candidates to proved cohomological
  short exact H0 rows; establish total-quotient
  H¹=0, finite/projective H0, and original S6
  integral determinant data; then derive graded/Koszul
  quotient exchange, original two-stage insertion-map
  equality, globally canonical graded integral CUBE/VAR,
  presentation/embedding independence and actual curve
  geometric base change. The two SHEAF-level rows and four
  H0 naturality maps now have explicit uncompiled sources.
- **D3 / P1:** original geometric global dualizing H0,
  residue/cup Serre trace, H0 GAGA and full integral S6
  determinant-lattice comparison.
- **D4 / P1:** cohomological Quillen determinant norm
  and Bott–Chern metric anomaly.
- **D5 / P1:** 2π, signs, orientations and original
  Faltings/Deligne/Jorgenson/Wentworth normalization.
- **D6 / P1:** numerical arithmetic Noether degree for
  the SAME fixed original geometric integral map.
- **D7 / P2:** source typechecking, transitive
  kernel/axiom audits, CI and whole-branch integration,
  still deferred by no-compilation instruction.

**Round 21 source-only audit amendment:** commit
`5a77b32aeb25ba97b73b8112fdb68720f314a1f2` corrects the
ORIENTATION of the second comparison square in
`originalDoubleSupportedShortComplexIso`:
`target.g = raw.g ≫ outerIso.hom`.
The equality is proved in the symmetric orientation after
precomposition by the genuine epi
`cokernel.π (originalOrderedSheafInjection ...)`.
This is a static source repair, not Lean typechecking;
D7 remains OPEN and no ShortExact proof is kernel-certified.

## Round 22: ORIGINAL cohomological H0 rows, H1 vanishing and integral supported-quotient H0 exchange

**Starting gaps (from Round 21):** The two original E/F and F/E supported
sheaf `ShortExact` candidates share the literal global total quotient
`Q_{E,F}(N)`, and all four original S6 H0 map naturalities were available.
Still MISSING were: actual O_K-linear H0 exact rows, vanishing of
H1(Q_total), global finite/projective H0(Q_total), its SAME original
S6 integral determinant lattice, and the comparison of the two
genuine supported quotient H0 determinant lines.

**Source commits (on EXISTING `codex/drr-branch`, no Lean compilation):**

- `327dcc29157456eb44d4545c4758a6e61141036b` —
  `Divisor/OriginalSupportedCohomologyExact.lean`;
- `380d667dc2f82462bd0896aceb166146e25c3c48` —
  `Divisor/OriginalDoubleSupportedH0Projective.lean`;
- `b3a3576a4ffa56b0ba988afb47c5657a7b809223` —
  `Divisor/OriginalDoubleSupportedS6Determinant.lean`;
- `c1b42e07f169b1be04d3536e038dc24e82baa334` —
  `Divisor/OriginalDoubleSupportedBothH0Rows.lean`;
- `e358dd3510ef162272ac9a1f29b1b6fb1bfc89f9` —
  `Divisor/OriginalSupportedH0DeterminantExchange.lean`;
- `3e503adc5b6c6021304355cdb6bee2993ce346f2` —
  `Divisor/OriginalSupportedH0DeterminantExchangeAudit.lean`;
  28 named `#print axioms` checks, ALL **UNRUN**.

**What was mathematically produced as Lean SOURCE CANDIDATES:**

1. `originalDoubleSupportedAbelianShortExact` passes the ACTUAL
   original E/F supported sheaf `ShortExact` through the repository's
   already proved exact functor `moduleSheafToAb` (which preserves
   both finite limits and colimits). It retains the SAME geometric
   quotient sheaves. Two explicit `baseComm` theorems identify the
   ACTUAL original sheaf maps with their canonical O_K actions.
2. `middleH1_subsingleton_of_supportedEnds` uses the ORIGINAL
   R-linear Ext long exact sequence `range_H'mapR_f_eq_ker_H'mapR_g`
   to prove H1 of a middle sheaf vanishes when both supported
   END sheaves have H1=0.
   `supportedH0ExactRowOfAcyclicFirst` proves an actual
   `ExactRow R` on H0 of any such original sheaf
   `ShortExact`, using the already existing original
   `H'mapR_f_zero_injective`,
   `range_H'mapR_f_eq_ker_H'mapR_g`, and
   `range_H'mapR_g_eq_ker_extConnR` to obtain injection,
   exactness and surjection. NO ambient H1 of N is set to zero.
3. `originalDoubleSupportedH1_subsingleton` specializes this to
   the genuine `Q_{E,F}(N)`, using the already PROVED
   finite-flat E/F support `restrictQuot_H_subsingleton`
   on the two ORIGINAL supported end sheaves.
   `originalDoubleSupportedH0Row` is the genuine resulting
   short exact O_K-linear H0 row
   `0→H0(Q_E(N(-F)))→H0(Q_total)→H0(Q_F(N))→0`,
   with theorem candidates identifying its literal injection
   and quotient as the ORIGINAL `cohomologyLinearMap` of
   those two supported sheaf morphisms.
4. `originalDoubleSupportedH0_finite` derives total quotient
   H0 finiteness from the original Noetherian-O_K
   `module_finite_of_exact` and geometric finite-flat
   finiteness of both END supported H0 modules.
   `originalDoubleSupportedH0_projective` uses geometric
   projectivity of both finite-flat supported H0 ends and
   the original exact-row integral splitting:
   `(H0 Q_E)×(H0 Q_F) ≃ₗ[O_K] H0 Q_total`.
   This is a genuine global extension of projective modules,
   NOT a claim of finite/projective affine restriction sections.
5. `originalDoubleSupportedS6H0_finite/projective`
   pull these original properties through the EXISTING
   `commonCechTruncationH0 C Q_total` equivalence,
   which does not assume Q_total is a line sheaf.
   `originalDoubleSupportedS6H0DetData` is the
   geometric total determinant DATA pulled back along
   that original S6 equivalence;
   `originalDoubleSupportedS6H0DetData_lattice`
   identifies the two ACTUAL integral lattice submodules
   of K by definition, not by a separate Picard-class argument.
6. `originalDoubleOtherSupportedH0Row` applies the SAME Ext LES
   to the original F-before-E sheaf `ShortExact`, with
   the SAME literal middle `H0(Q_{E,F}(N))`.
   Its injection and quotient also equal the original
   supported sheaf H0 maps previously transported to S6.
   Thus BOTH original exact H0 rows are now written.
7. `originalInnerSupportedH0DetData` and
   `originalOuterSupportedH0DetData` pull back the PREEXISTING
   finite-flat `curveAcyclicQuotientData` along the ACTUAL
   original closed-immersion `restrictQuot_linearEquiv`.
   The pulled-back H0 integral lattices are literally the
   ORIGINAL divisor lattices used by
   `arithmeticInsertion`; no new scalar or independent
   divisor lattice is selected.
8. `originalSupportedH0DeterminantEF` and
   `originalSupportedH0DeterminantFE` use the already proved
   original `rowDeterminantMap` and
   `ExactRow.chooseSection`, for the two true O_K exact
   H0 rows with one COMMON global total determinant data.
   Their composition
   `originalSupportedH0DeterminantExchange` is an
   ACTUAL integral O_K-linear quotient H0 determinant exchange
   between the E/F and F/E original supported factors.
   `originalSupportedH0DeterminantExchange_triangle`
   is equality of the full integral determinant maps
   after composition through the SAME geometric total
   quotient line, not only equality of classes.

**NEW D2 bisection frontier (mathematics still missing):**
The geometric supported quotient H0 determinant exchange is now
written with original finite-flat lattices. It must be transported
to the UNCHANGED original S6 exact complex/finite-projective model,
and compared to the independently constructed **NONACYCLIC**
`arithmeticInsertion` maps for the two orders.
This requires a genuine compatible graded filtration square
including degree-one determinant factors and the actual Koszul sign;
the degree-zero H0 row comparison ALONE is NOT a proof of
the full two-stage `arithmeticTwoStageInsertion` equality.
Presentation/embedding independence, genuine geometric base change,
and global canonical integral CUBE/VAR remain open, as does D1.

**Certification / trust boundary:** Every new Round-22 Lean theorem
is UNCOMPILED and NOT kernel certified. No transitive axiom probes,
Lean builds, tests, or CI were executed, by user instruction.
Some source API/elaboration repairs may be required.
Do not infer D2 completeness from these source-only declarations.

**Remaining gap list at Round 22 end:**

- **D1 / P0:** universal horizontal finite-flat two-Cartier moving
  for EVERY original L, or true derived vertical supported CUBE
  preserving H¹/torsion, still OPEN.
- **D2 / P0:** compare both ACTUAL geometric supported H0 exact rows
  and the `originalSupportedH0DeterminantExchange`
  with the unchanged original S6 finite-projective
  *NONACYCLIC* insertion models, including the full degree-one
  blocks and Koszul sign; prove equality of both original
  `arithmeticTwoStageInsertion` maps after the original double
  kernel source swap, then canonical graded integral CUBE/VAR,
  embedding/presentation independence, and real geometric base change.
  Geometric global H0 short exactness, total H1 vanishing,
  finite projectivity of H0, S6 total H0 determinant data,
  and an integral quotient H0 exchange are NOW WRITTEN
  (source-only / uncompiled).
- **D3 / P1:** original geometric dualizing H0,
  Serre cup/residue trace, GAGA and original integral
  S6 determinant-lattice comparison.
- **D4 / P1:** true cohomological Quillen determinant norm,
  Bott–Chern anomaly.
- **D5 / P1:** 2π, orientations, analytic/Faltings/Deligne/
  Jorgenson/Wentworth constant normalized on the SAME
  original integral comparison.
- **D6 / P1:** numerical Noether for the FIXED ORIGINAL
  geometric map, not the impossible legacy isometry bridge.
- **D7 / P2:** compile/repair all new Lean sources, execute
  transitive kernel/axiom audits and certify whole-branch
  imports/CI when no-compilation constraint is lifted.

## Round 23: ACTUAL graded S6 exact rows, source-image 3x3 diamond and finite-quotient determinant normalization

**Opening bisection / gaps inherited from Round 22**

- D2-P0 remained blocked AFTER genuine sheaf/derived H0 work at the full
  **nonacyclic original S6 two-term** level. The existing
  `originalSupportedH0DeterminantExchange` was ONLY the exact
  geometric H0 quotient-row exchange: it was NOT proved compatible
  with original `arithmeticTwoStageInsertion` or the degree-one
  extension blocks/Koszul sign.
- The genuine original sheaf `ShortExact`s alone did not yet
  imply exactness of the raw S6 Cech degree-one cycle rows.
- The common total quotient `Q_{E,F}(N)` did not yet have a
  chosen actual finite-projective original S6 model; this sheaf
  is NOT generally an invertible `N`, and the ordinary
  `commonCechFiniteModel` requiring `LocallyRankOne`
  cannot be applied to it.
- Raw original S6 ambient Cech cochains need not be
  finite projective over O_K, so directly feeding their
  submodules into `canonicalInsertionMap_filtration`
  with arbitrary finite determinant frames would be INVALID.

**Committed source candidates — all on existing `codex/drr-branch`; no Lean compilation or CI**

1. `3f891f25a2d742876ab33eb023695191c1fe49a8`
   `Divisor/OriginalDoubleSupportedS6Exact.lean`.
   Constructs BOTH ACTUAL `ExactTwoTerm` original ambient
   supported quotient complexes
   `Q_E(N(-F)) → Q_total → Q_F(N)` and
   `Q_F(N(-E)) → Q_total → Q_E(N)` with
   the LITERAL SAME total quotient middle complex. It uses
   `ProjectiveCech.smartExact`, checks quasicoherence
   of the initial original finite-flat supported sheaf by
   `curveInsertionQuotient_isQuasicoherent`, and uses
   E/F original supported H² vanishing and
   `arithmeticCurve_sheafH_linearEquiv`. The named
   injection/projection theorems identify BOTH degree-zero
   and degree-one source maps with the ORIGINAL
   `commonCechTruncationMap` of actual supported sheaf maps.
2. `800fa8a7e68bbdfce473c4273cf316631040aa55`
   `Divisor/OriginalDoubleSupportedS6H1.lean`.
   New generic `exactTwoTerm_middleH1_subsingleton`
   proves by a degree-one element chase that H1 of an
   ACTUAL `ExactTwoTerm` middle complex vanishes when
   both end H1s vanish, preserving any integral torsion
   until the end hypotheses force its disappearance.
   Applies it to BOTH original supported S6 exact rows
   using the PREEXISTING finite-flat quotient
   `curveInsertionQuotientH1_subsingleton`. Importantly,
   it does NOT infer S6 H1 from a falsely available
   locally-rank-one structure on `Q_total`.
3. `6b0162f73d9393a202e22259053b6c008253e84d`
   `Divisor/OriginalDoubleSupportedS6FiniteModel.lean`.
   Builds `exists_originalDoubleSupportedS6FiniteModel`
   from original finite-projective total S6 H0, Dedekind
   torsion-freeness of that projective H0, and actual
   zero total S6 H1, by the ALREADY CONSTRUCTED
   `exists_finiteProjectiveModel`.
   Chooses the SAME true S6 finite-projective model for
   both E/F and F/E quotient paths.
4. `3c7ed386ce04c8f4b1a3e350ba5e4d88418b9572`
   `Divisor/OriginalDoubleSupportedS6ModelDeterminant.lean`.
   Uses the EXISTING
   `AcyclicModel.modelToH0` normalized integral
   two-term CONE determinant comparison (including its
   degree-one normalization) to attach the genuine
   total S6 finite model to the SAME global geometric
   `originalDoubleSupportedH0DetData` lattice.
   `originalDoubleSupportedS6ModelToH0_modelChange`
   consumes the preexisting normalized
   `AcyclicModel.modelToH0_modelChange`. BOTH actual
   supported H0 determinant-row routes are then
   attached to the SAME total S6 determinant target,
   with a literal integral triangle. This is the
   TOTAL SUPPORTED quotient cone normalization, not
   the full nonacyclic ambient N insertion equality.
5. `134dcea79d00da6efc459cbdc5fc85fbdb4be160`
   `Divisor/OriginalDoubleS6ImageDiamond.lean`.
   Defines J0/J1 as the ACTUAL images of original
   double-kernel S6 inclusion into N, and B0/B1,
   D0/D1 as the genuine original F and E single-kernel
   S6 images. General image stability of an ACTUAL
   `TwoTermHom` under the original differential is
   proved, then the original Round-19 S6 source
   exchange is used to prove both original flags
   `J ≤ B` and `J ≤ D` in EACH of the two degrees.
   This does not assume those submodules are finite
   projective over O_K.
6. `48363064145d3bdd63cfce239a1c880b9ae698e7`
   `Divisor/OriginalDoubleS6ImageFiltrations.lean`.
   Feeds those SPECIFIC original image flags/stable
   differentials into the existing PROVED
   `SubcomplexFiltration`, producing source candidates
   for BOTH genuine 3x3 `FiltrationSquare`s
   (`originalS6FlagF_square0/square1` and
   `originalS6FlagE_square0/square1`).
   Degree-one original Cech cycle modules are retained.
   The raw original Cech terms are generally not
   finite projective; this is source geometry, not
   an illicit application of finite determinant functors.
7. `823e9e96d91c70f31c980acfe4fabe909b8693d4`
   `Divisor/OriginalSupportedKoszulRank.lean`.
   The TRUE exact geometric H0 rows imply both
   `rank Q_E(N(-F)) + rank Q_F(N) = rank Q_total`
   and the reversed rank identity through the SAME
   middle determinant. Uses the genuine
   `rowRankEquality` after original projective-quotient
   splitting, then proves that the published
   `ExtensionModel.compatibleInsertion_coordinate`
   degree-one factors combine to
   `(-1)^(r * rank Q_total)` for a COMMON degree-one
   finite-model rank r in E/F OR F/E order.
   This is explicitly only the common-compatible-model
   degree-one SIGN LEDGER, not the remaining quotient
   permutation or proof that the two separately chosen
   original S6 models have that common rank.
8. `3538ec402dd372f06201959c5962d37cb8d17e93`
   `Divisor/OriginalDoubleKernelTotalS6Exact.lean`.
   Constructs the THIRD actual original sheaf/S6 short
   exact sequence
   `N(-F)(-E) → N → Q_{E,F}(N)`:
   geometric mono is already proved by the original
   two Cartier injections; exactness is the true
   `ShortComplex.exact_cokernel`, and ambient
   `ProjectiveCech.smartExact` follows because this
   actual double-kernel LINE SHEAF is quasicoherent
   and has H²=0.
   The `ExactTwoTerm` inclusion and quotient are
   identified with the ORIGINAL published
   `originalOrderedCechInjection` and
   `originalDoubleQuotientCechProjection`, not new maps.
9. `240862b345409a6735aeb21dde9bd0cd3d749ffd`
   `Divisor/OriginalDoubleS6ImageQuotientComparison.lean`,
   with source-only orientation repair
   `afd8725661e27037b9e3ef4f107153ad29b5c869`.
   Constructs generic
   `ExactRow.imageQuotientEquiv` from the genuine
   `range i = ker q` and Mathlib's pinned
   `LinearMap.quotKerEquivOfSurjective`.
   The two exact row equivalences form a TRUE
   two-term `ExactTwoTerm.imageQuotientChainMap`;
   termwise bijectivity gives a genuine quasi-iso,
   including the whole original degree-one cokernel.
   Specializes to the actual original N modulo
   its F, E or double-kernel S6 image, identifying
   all three raw quotient complexes with the true
   `restrictQuot F.ι N`,
   `restrictQuot E.ι N` and
   `Q_{E,F}(N)` original S6 complexes.
10. `2d052e894c0daceae385c7494edcaafa2f1ada80`
    `Divisor/OriginalDoubleS6GradedDiagramAudit.lean`
    supplies focused unrun `#print axioms` for this
    complete source chain, and DOES NOT certify it.

**Concurrent branch note:** another commit
`2e6281f88bf09` modified scoped DRR degree-interface
sources outside this D2 stream during Round 23. It is
independent and was NOT counted as proof of D6
or of the original Quillen/Noether fixed-map identity.

**Crucial STOP line:** A genuine 3x3 ORIGINAL S6 IMAGE
DIAGRAM and the complete E/F TOTAL quotient source/exact
sequences are now written as Lean source. The total quotient
has a finite-projective S6 model and a normalized
model-to-geometric-H0 determinant comparison.
It would be FALSE to say that `canonicalInsertionMap_filtration`
can already be applied directly to all RAW Cech image
submodules: those raw modules are generally
NOT finite projective and may not have finite-dimensional
generic fibres, and the existing published two-stage
`arithmeticInsertion` maps are on chosen finite
projective models with genuine extension blocks.
A compatible strictified finite-projective 3x3 model,
natural augmentation/comparison to ALL original S6 maps,
and the actual quotient-permutation graded sign are
STILL required. The generic Koszul rank identity
proved here does NOT subsume those requirements.

**Remaining gaps, end of Round 23:**

- **D1 / P0:** no universal original horizontal finite-flat
  effective Cartier two-divisor moving/presentation for
  EVERY invertible L, nor a true vertical derived
  supported CUBE with H¹/torsion.
- **D2 / P0:** strictify the ACTUAL three original
  S6 `ExactTwoTerm` sequences and both genuine
  image-subcomplex 3x3 filtration squares onto a
  COMPATIBLE diagram of finite-projective two-term
  models, preserving the original degree-one/extension
  classes. Identify the induced signed
  `canonicalInsertionMap_filtration` with BOTH
  independently normalized original
  `arithmeticTwoStageInsertion` maps via genuine
  model homotopies and the already proved source
  change comparisons. Prove the remaining
  quotient-factor Koszul permutation and actual
  integral equality, then original globally canonical
  graded CUBE/VAR, embedding/presentation independence
  and geometric curve base change.
  The new exact S6 quotient diagrams, quotient finite
  model, degreewise image flags, quotient-image
  comparison and compatible-model degree-one rank
  correction are source-only / UNCOMPILED.
- **D3 / P1:** original global geometric dualizing
  H0, algebraic cup/residue Serre trace, genuine
  GAGA and integral S6 determinant-lattice comparison.
- **D4 / P1:** actual cohomological Quillen norms
  and Bott–Chern anomaly.
- **D5 / P1:** exact original-map constant, 2π
  factors, orientation and Faltings/Deligne/
  Jorgenson/Wentworth normalizations.
- **D6 / P1:** derive fixed-original-map numerical
  arithmetic Noether identity, avoiding the
  impossible general isometry-degree bridge;
  independent scoped-interface changes are not closure.
- **D7 / P2:** user-requested NO compilation persists;
  ALL current-round Lean source candidates are
  untypechecked and transitive axiom probes/CI
  unexecuted. Source/API defects may remain.

## Round 24: original compatible finite-projective two-stage insertion towers and PUBLISHED map normalization

**Opening gap list (post-R23):**
D1 universal horizontal moving/vertical supported CUBE OPEN;
D2 actual original S6 source diamond, quotient sheaf/complex comparisons,
finite-projective total-supported quotient and Koszul rank ledger existed
as UNCOMPILED source, but NO *compatible finite-projective tower*
had yet been built from the original double kernel through the
individual nonacyclic E/F insertions. There was also no direct
finite-model comparison relative to the original kernel, no E/F
versus F/E comparison of the INDEPENDENT finite kernel models
over the genuine source swap, and no equality identifying the
compatible tower determinant with the ALREADY PUBLISHED
`arithmeticTwoStageInsertion` definition. D3–D7 remained OPEN.

**Round 24 source commits, ALL to existing `codex/drr-branch`,
NO Lean compilation or transitive axiom audit executed:**

- `69dda6c5fc6bc5e73e3f7e434094f7acaf6bd9aa`:
  `Divisor/OriginalTwoStageFiniteTower.lean`;
- `d563bc09ce76e9f4a32cc0b0339a89173253bc52`:
  `Divisor/OriginalTwoStageFiniteAugmentations.lean`;
- `75be5a3f1259109f3f916909c7489fcd142dce59`:
  `Divisor/OriginalTwoStageFiniteComparison.lean`;
- `67afdad3c2a5b58125261e25bc5de3d62953c2d4`:
  `Divisor/OriginalTwoOrderFiniteKernelComparison.lean`;
- `9ffa332a6a3b4ca961358a482c2c02efd8c1d00c`:
  `Divisor/OriginalTwoOrderFiniteTowerComparison.lean`;
- `af63f01d29ded7d0c1b2a2da1872b09c9e447144`:
  `Divisor/OriginalTwoStageFiniteInsertionDeterminant.lean`;
- `cff39d4b7fbb5540108b1c1c0cfea5624614a81f`:
  `Divisor/OriginalTwoStageFinitePublishedComparison.lean`;
- `1958e1826b6f0b726294775f86f9a92bf7913cba`:
  `Divisor/OriginalTwoOrderFinitePublishedTriangle.lean`;
- `8e566c84b8ec2dbee822893d9402cb0911fb268c`:
  `Divisor/OriginalTwoStageFiniteStrictificationAudit.lean`,
  focused transitive `#print axioms` probes, ALL UNRUN.

**Bisection results written in SOURCE (uncompiled, not certified):**

1. **TRUE projective staged E/F models without fake Čech finiteness.**
   Starting with the preexisting actual
   `commonCechFiniteModel` of the original
   `N(-F)(-E)`, `originalTwoStageIntermediateFiniteModel`
   uses the existing `curveInsertionMiddleModel` for the
   REAL E insertion into `N(-F)`. Then
   `originalTwoStageAmbientFiniteModel` applies it a
   SECOND time for the genuine F insertion into N.
   Both extension blocks are computed by
   `ExtensionModel.finiteExtension` and retain the
   original integral H¹ connecting classes, with no H¹(N)
   or H¹(kernel) vanishing assumption.
   A separate `originalTotalDirectAmbientFiniteModel`
   applies the SAME existing extension constructor to
   the R23 original TOTAL quotient
   `Q_{E,F}(N)`, starting from the SAME kernel model.
   In all THREE finite models the degree-one carrier is
   literally the same kernel-model `P1` by definition;
   no original raw Čech term was declared finite projective.
2. **Actual original S6 finite augmentation diagrams.**
   `originalTwoStageFiniteFirstInjection` and
   `originalTwoStageFiniteSecondInjection` are the
   PREEXISTING `ExtensionModel.finiteInjection` on the
   actual E/F exact S6 sequences. Two actual
   `ExtensionModel.augmentation_injection` theorems
   yield commuting original S6 finite-model squares.
   Their composite
   `originalTwoStageFiniteCompositeAugmentation`
   identifies the staged finite injection with the
   EXACT original `originalOrderedCechInjection` after
   augmentation, in BOTH S6 degrees.
   `originalTotalDirectFiniteAugmentation` shows the
   independent total-quotient finite extension augments
   to that SAME original double-Cartier kernel map.
   `originalTwoStageAndTotalFiniteAugmentations_agree`
   is a literal ORIGINAL S6 chain-map equality, not a
   class comparison.
3. **Staged versus direct finite extension, over the ORIGINAL kernel.**
   The existing `projectiveModel_comparison` supplies
   `originalTwoStageToTotalFiniteComparison` as an
   integral two-term quasi-isomorphism. The old
   `projectiveModel_comparison_spec` plus actual equality
   of both augmented original kernel injections and
   `homotopy_of_comp_homotopy` produce
   `originalTwoStageToTotalFiniteComparison_kernelHomotopy`:
   the staged and direct finite injections agree up
   to a TRUE integral chain homotopy after the canonical
   original model comparison. The normalized
   `modelDeterminantComparison` supplies its original
   two-term determinant map; no arbitrary scalar.
4. **Source comparison across the TWO geometric orders.**
   The original `doubleTwistDownCommutes` sheaf
   isomorphism induces the actual integral
   `commonCechTruncationMap` quasi-isomorphism
   from the E/F double kernel to the F/E double kernel.
   `originalTwoOrderKernelFiniteComparison` uses the
   PREEXISTING `exists_lift_of_quasiIso` to lift it
   between the genuinely independent finite source
   models; it has an ACTUAL augmentation homotopy and
   is a TRUE quasi-isomorphism, not a rank identity.
   Thus the two source models are NOT silently
   identified or assumed equal by choice.
5. **The two-order finite-model KERNEL SQUARE.**
   The true ambient finite comparison
   `originalTwoOrderAmbientFiniteComparison` and
   source lift above give
   `originalTwoOrderFiniteKernelSquareHomotopy`
   between the two finite composite inclusions.
   Its proof uses BOTH actual staged augmentations,
   the original R19
   `originalDoubleKernelS6Cech_exchange` and the old
   projective model comparison augmentation homotopies.
   The correct compatibility is homotopy, NOT strict
   equality of independently chosen projective models.
   This preserves the original full H¹ extension data.
6. **Actual two-stage finite DETerminant insertion.**
   `originalTwoStageFirstFiniteInsertion` and
   `originalTwoStageSecondFiniteInsertion` are the
   PREEXISTING geometric `curveInsertionToModel`
   with the ACTUAL newly constructed kernel,
   intermediate and ambient finite models and the
   PREEXISTING finite-flat quotient determinant lattices.
   Their composite
   `originalTwoStageFiniteInsertion` is formed by
   the PREEXISTING `PairingMaps.composeInsertion`,
   with no auxiliary determinant map or comparison scalar.
   Its stagewise source and target model changes are
   the existing `curveInsertionToModel_targetChange`
   and `curveInsertionToModel_sourceChange`.
7. **Identification with the ORIGINAL published map
   IN EACH ORDER (source candidate).**
   `PairingMaps.composeInsertion_modelsChange` is an
   algebraic full-tensor theorem: the intermediate
   model comparison in the first insertion cancels
   the inverse/source comparison in the second, while
   the normalized final comparison remains. It
   is proved on the full tensor via pure-tensor ext.
   `originalTwoStageFiniteInsertion_eq_published`
   instantiates this with ACTUAL original
   `curveInsertionToModel_modelsChange` inputs and
   asserts the equality
   `originalTwoStageFiniteInsertion(E,F) ≫
     modelDeterminantComparison(T_EF,publishedN)
     = arithmeticTwoStageInsertion(E,F)`
   as an integral O_K-linear equivalence. The
   parametrized theorem applies to F,E by argument
   reversal; it does NOT assert that the resulting
   TWO ORDERS are equal before quotient interchange.
8. **One ambient published determinant target.**
   `originalTwoOrderFinitePublishedDeterminant_triangle`
   specializes the original normalized S4/S6
   `modelDeterminantComparison_trans` to the two
   actual E/F, F/E tower ambient finite models and
   ONE originally chosen published S6 model of N.
   Therefore any remaining E/F-versus-F/E defect
   cannot be an additional freely chosen ambient
   determinant model unit: the genuine finite-model
   comparison triangle to the original published
   `arithmeticLambdaLine(C,N)` is sourced.

**Precise residual D2 / STOP LINE AFTER R24:**

A compatible original finite tower now exists for EACH ordered
insertion, with original kernel-square homotopy and model-change
normalization to that order's PUBLISHED insertion map in source.
But the TWO staged towers are not yet identified through a
compatible *filtered quotient* square on their actual finite
projective modules. The original supported quotient
`originalSupportedH0DeterminantExchange` from R22 and
the raw-S6 degreewise 3x3 image filtration from R23
must be lifted as a genuinely compatible quotient model
comparison with the original extension/off-diagonal blocks.
Its graded quotient-factor permutation and exact Koszul sign
must be calculated on those SAME integral modules.
Only then can one prove the E/F-vs-F/E equality of the
two ORIGINAL `arithmeticTwoStageInsertion` maps after
the original double-kernel source swap; finally CUBE/VAR,
moving/universal line presentation and geometric base change.
Do NOT call the full DRR complete here.

**Verification boundary:** Every R24 theorem is only
COMMITTED LEAN SOURCE. No Lean elaboration, compilation,
transitive `#print axioms` run, CI, or kernel acceptance
was executed, at the user's no-compilation instruction.
All named claims require later typecheck/audit and may
need source-level API repairs.

**Remaining gap list, end of R24:**

- **D1 / P0:** universal horizontal two-finite-flat-
  Cartier moving/presentation for every original line L,
  or a true vertical derived supported CUBE with integral
  H¹/torsion, still OPEN.
- **D2 / P0:** build the actual finite-projective
  FILTERED QUOTIENT 3x3 between the new two ordered
  extension towers, transporting the genuine R22
  supported H0 determinant exchange and R23 raw S6
  degree-one filtration through original cone/homotopies;
  prove the precise quotient-factor graded permutation
  sign and equality of the two originally PUBLISHED
  `arithmeticTwoStageInsertion` maps after source swap;
  complete canonical graded integral CUBE/VAR,
  presentation/embedding independence, genuine
  geometric curve base-change. The compatible towers,
  original E/F-vs-F/E KERNEL homotopy, and published
  normalization for each order now have UNCOMPILED
  source candidates; these are NOT certification.
- **D3 / P1:** global dualizing H0, Serre trace/
  GAGA/integral determinant-lattice comparison.
- **D4 / P1:** genuine Quillen determinant norms
  and Bott–Chern anomaly on the SAME original map.
- **D5 / P1:** Deligne/Faltings/Jorgenson/Wentworth
  constants, 2π and orientations.
- **D6 / P1:** fixed-original-comparison numerical
  arithmetic Noether without the disproved
  universal isometry-degree bridge.
- **D7 / P2:** uncompiled R24 source may still
  contain elaboration defects. Typecheck/repair,
  transitive axiom probes, CI and full branch
  integration remain deferred.

## Round 25: original two-order finite TOTAL quotient projection and supported H0 diamond

**Starting mathematical gaps / bisection target.** Round 24 had genuine
E/F and F/E original finite-projective insertion towers, an actual
kernel-square chain homotopy between them, and separate per-order
identifications with the PUBLISHED nonacyclic
`arithmeticTwoStageInsertion` maps. But it had NO constructed common
*finite quotient projection* of both tower ambients to the genuine
total-supported quotient `Q_{E,F}(N)`, NO comparison of these two
quotient projections relative to the original ambient S6 model, and
NO factorization of BOTH final finite-flat quotient projections through
that SAME total geometric quotient. Consequently no supported
quotient side of the finite two-order 3x3 diagram was available.
D1 universal moving/vertical support and D3–D7 remained open.

**Round 25 source commits** (existing `codex/drr-branch` only;
NO Lean compilation or axiom execution performed in this stream):

- `0acef325b6842fd42b5a17bf655d1e0b0df2f1e9`:
  `Divisor/OriginalFiniteTotalQuotientProjection.lean`;
- `93925319e643574240e7d3645eebe30a4f25b6d9`:
  `Divisor/OriginalTwoOrderFiniteQuotientSquare.lean`;
- `41a2e89d8a4fc8a77b092212f7ab28630f17c3a1`:
  `Divisor/OriginalFiniteSupportedQuotientFactorization.lean`;
- `c70241f162b1ba62e9ba28195a36ef6f3e521c94`:
  `Divisor/OriginalFiniteOtherSupportedQuotientFactorization.lean`;
- `92355e0b2d5b9adf1683f1b05e199858438d81f9`:
  `Divisor/OriginalTwoOrderFiniteSupportedH0Diamond.lean`;
- `255a5edc88578135a7e560847644c0535d7711db`:
  `Divisor/OriginalTwoOrderFiniteQuotientDiamondAudit.lean`,
  19 named `#print axioms` probes, all UNEXECUTED.

**Concrete noncircular new D2 source producers:**

1. **Total quotient projection from ANY original finite ambient model.**
   The original direct double-kernel extension `D` of
   `N(-F)(-E) → N → Q_EF(N)`, previously constructed using the
   true `ExtensionModel.middleModel`, has a genuine
   `ExtensionModel.finiteProjection` to the ORIGINAL concentrated
   `H0(commonCechTruncation C Q_EF)`.
   `originalDirectFiniteTotalQuotientProjection_augmentation`
   identifies this map with the actual original
   `commonCechTruncationMap C (N→Q_EF)` by the PREEXISTING
   `ExtensionModel.augmentation_projection`, in BOTH original
   S6 degrees. No new determinant scalar or zero ambient H1.
   For any finite projective original N model `T`,
   `originalFiniteTotalQuotientProjection` constructs
   `T → D → H0(Q_EF)` with the genuine old
   `projectiveModel_comparison T D`.
   Its geometric augmentation commutes UP TO THE REAL integral
   `projectiveModel_comparison_spec` homotopy.
2. **Actual two-order TOTAL quotient square.**
   The old `projectiveModel_cmp_trans` supplies an integral
   homotopy of the two paths
   `T_EF → T_FE → H0(Q_EF)` and
   `T_EF → H0(Q_EF)`. The same proof works for arbitrary
   original finite ambient models T and U. The strict
   `originalTwoOrderFiniteTotalQuotientSquare_H0`
   is an equality of FULL O_K-linear H0 maps, derived
   from that homotopy, not a generic-fibre rank claim.
   The quotient target is literally the SAME original
   `Q_EF` complex in both original orders, not independent
   models identified by a free scalar.
3. **True E/F final F-support projection via common total quotient.**
   The original geometric restriction
   `Q_EF(N) → Q_F(N)` already factors
   `N → Q_EF → Q_F` as the ACTUAL S6 chain map by
   Round-20's
   `originalDoubleQuotientCechToLast_factorization`.
   `originalTotalToLastConcentratedH0` is precisely
   the induced original H0 map, as a true concentrated
   two-term chain map; it commutes STRICTLY with both
   quotient-to-original-S6 augmentations.
   The E-then-F staged finite tower's final F-supported
   quotient is the ORIGINAL
   `ExtensionModel.finiteProjection` of its second stage.
   `originalTwoStageFiniteOuterViaTotal_augmentationHomotopy`
   proves this finite projection and the
   total-then-F projection agree after the actual
   S6 quotient inclusion up to an integral chain homotopy.
   `originalTwoStageFiniteOuterViaTotal_H0`
   is the STRICT full O_K-linear H0 map equality, using the
   LITERAL injectivity of the kernel-section inclusion,
   not an assumed global pure tensor surjectivity.
4. **True opposite F/E final E-support projection via SAME Q_EF.**
   The old original geometric
   `originalDoubleQuotientCechToFirst_factorization`
   uses the source-side original total quotient order
   interchange to make `Q_EF(N) → Q_E(N)`
   compatible with the unchanged N→Q_E restriction.
   `originalTotalToFirstConcentratedH0` and its
   actual augmentation square implement that map on the
   true finite concentrated models. The original
   F-then-E final `ExtensionModel.finiteProjection`
   is proved homotopic to the common-total-then-E
   projection after the original S6 inclusion, and
   `originalOtherTwoStageFiniteOuterViaTotal_H0`
   gives the strict integral H0 square.
5. **Actual finite two-order supported H0 quotient DIAMOND.**
   `originalTwoOrderFiniteSupportedH0Diamond` combines
   the actual three comparison squares above as TWO
   full O_K-linear-map identities on the SAME original
   E/F ambient finite H0:
     - E/F final F-support map =
       total-support projection then Q_EF→Q_F;
     - F/E final E-support map transported back through
       the original E/F→F/E finite ambient comparison =
       the SAME total-support projection then Q_EF→Q_E.
   The chain-level input retains actual nonacyclic
   source/middle extension blocks; homotopy invariance,
   not false raw-Čech projectivity, gives H0 equality.

**Narrow verification / concurrent work boundary:** A separate
commit `c000bf887cb0` landed mid-round, extracting the
previously constructed original `ExactRow` image/cokernel
map API to `InsertionMaps/ExactRowQuotientCore.lean`.
Its accompanying note reports a NARROW standalone check of
that core; it DOES NOT typecheck any of the new Round-25
finite quotient modules or close the graded D2 insertion
exchange. We did not execute Lean or modify that concurrent
code, and did not count it as D2 completion.

**Residual D2 critical path / STOP line.**
The original two-order finite-projective towers now possess
a concrete common total-quotient projection, a kernel-side
chain homotopy, and BOTH outer finite-flat quotient
factorizations relative to one total quotient, with an
actual strict O_K-linear H0 diamond. BUT no **FULL FINITE
FILTERED TWO-TERM 3×3 DETERMINANT COMPARISON** is proved
for those maps. The generic
`FiltrationTwoTerm.canonicalInsertionMap_filtration`
still cannot be applied directly to raw Cech submodule
flags. Need to lift/strictify the original R23
`SubcomplexFiltration` on actual compatible projective
models including both quotient projection maps and their
OFF-DIAGONAL EXTENSION blocks; transport the R22 supported
H0 quotient determinant exchange through that filtered
model, compute the remaining genuine quotient-factor
graded Koszul PERMUTATION, then compare both PUBLISHED
`arithmeticTwoStageInsertion` maps after source swap.
None of those is implied by the new H0 diamond.
Canonical integral CUBE/VAR, universal D1 moving, model/
embedding/presentation independence and curve base-change
remain open.

**All current new Lean results are UNCOMPILED SOURCE CANDIDATES.**
The Round-25 audit file is not executed; possible
API/elaboration/proof errors remain. No kernel-certified
claim is made.

**Remaining gap register at end of Round 25:**

- **D1 / P0:** universal original horizontal finite-flat
  E,F presentation of every invertible L, or genuine
  vertical supported derived CUBE preserving H1/torsion.
- **D2 / P0:** upgrade the NEW original finite
  E/F-versus-F/E KERNEL and common TOTAL QUOTIENT
  homotopy/strict H0 diamonds to an actual
  compatible FINITE-PROJECTIVE FILTERED 3×3 graded
  diagram, with both original supported subquotients,
  off-diagonal differential blocks and model homotopies.
  Compute the precise original quotient-factor
  Koszul permutation and prove compatibility of the R22
  supported determinant exchange with BOTH ORIGINAL
  published nonacyclic `arithmeticTwoStageInsertion`
  maps after genuine source/ambient swap. Then canonical
  graded integral CUBE/VAR, presentation/embedding
  independence and true geometric curve base change.
- **D3 / P1:** original global geometric dualizing H0,
  cup/residue Serre trace, actual H0 GAGA and original
  integral S6 determinant lattice.
- **D4 / P1:** genuine cohomological Quillen norms and
  Bott–Chern anomaly on the original determinant map.
- **D5 / P1:** original-map Faltings/Deligne/Jorgenson/
  Wentworth normalization, 2π and orientation.
- **D6 / P1:** fixed-original-map arithmetic Noether degree,
  not the invalid universal isometry-degree bridge.
- **D7 / P2:** compile/typecheck all source,
  execute transitive axiom audits and integrate the
  full branch when the no-compilation constraint is
  lifted; new R25 sources remain unverified.

## Round 26: actual ORIGINAL finite-projective graded 3×3 E/F filtration and geometric H0 normalization

**Opening bisection / gaps inherited from Round 25.**
D1 still required a universal horizontal finite-flat Cartier presentation or
genuine vertical derived supported CUBE. D2 already had source-written
E/F and F/E nonacyclic finite-projective insertion towers, their
original kernel-source swap homotopy, a single original total-supported
quotient Q_EF, R22 supported H0 determinant exchange, and R25 true
finite-model total-quotient/outer-support HOMOTOPIES and strict H0 diamond.
But the project still lacked an ACTUAL FINITE-PROJECTIVE degreewise
3×3 `ExactTwoTerm` filtration combining an ordered tower with the
common original supported H0 quotient. In particular, applying the
generic graded `canonicalInsertionMap_filtration` directly to
the original RAW Čech image subcomplexes would be invalid: they
need not be finite projective over O_K.
The quotient-factor permutation comparing E/F to F/E,
the original two published two-stage insertion map exchange, and
global canonical CUBE/VAR had NOT been proved. D3–D7 remained open.

**Source commits on EXISTING `codex/drr-branch`; NO Lean compilation:**

- `b123dd6a0d6ba23b8d4d4390cf8471a5ab4b3026`:
  `Divisor/OriginalSupportedS6H0Splitting.lean`;
- `9c7c0f57af573efb2202261e7daad0292fe0216a`:
  `Divisor/OriginalFiniteSplitTotalRow.lean`;
- `f70b36fbd1cd24abba8dac33230a9cf8a567fc4e`:
  `Divisor/OriginalFiniteStageGradedFiltration.lean`;
- `809b60f69312b3e85fad2ed5f1450084a935d845`:
  `Divisor/OriginalFiniteStageGradedDeterminant.lean`;
- `d6c324f9cd5090a32b26e79d96e0b5b22df495a5`:
  `Divisor/OriginalFiniteStageGeometricRowAgreement.lean`;
- `9d3d3329e1f22577e4b9675cf58fd7142161826b`:
  `Divisor/OriginalFiniteStageGradedFiltrationAudit.lean`,
  **28 targeted `#print axioms` probes, ALL UNEXECUTED**.

**Actual mathematical producers WRITTEN AS UNCOMPILED SOURCE CANDIDATES:**

1. **Both real global O_K-linear supported H0 splittings.**
   `originalSupportedS6H0SplitEF` and
   `originalSupportedS6H0SplitFE` are constructed from the
   ALREADY-PROVED original global sheaf supported H0 exact
   rows, integral projectivity of the actual finite-flat
   outer quotient, and the unchanged S6
   `commonCechTruncationH0` equivalences:
   `H0_S6(Q_E(N(-F)))×H0_S6(Q_F(N)) ≃ H0_S6(Q_EF(N))`
   and
   `H0_S6(Q_F(N(-E)))×H0_S6(Q_E(N)) ≃ H0_S6(Q_EF(N))`.
   There is literally ONE original total quotient H0 on
   the right, not independently invented E/F and F/E
   Picard-class intermediates.
   `originalSupportedS6H0ProductExchange` compares these
   genuine integral product coordinates; its total-quotient
   triangle is an actual equality of linear maps.
   The split FIRST and LAST components are explicitly
   identified with the ORIGINAL sheaf-induced S6
   supported injection/projection maps through the
   existing R22 cohomological naturality.
   **The chosen splittings themselves are not canonical**;
   section-independence holds at the already proved
   determinant-row level.
2. **One strict total-supported quotient of the actual
   E-then-F finite two-stage tower.**
   `originalFiniteStageQuotientCoordinates` extracts the
   two REAL finite-flat quotient factors from the R24
   actual finite ambient module
   `((M_A.P0 × H0_S6 Q_E) × H0_S6 Q_F)`.
   The real original E/F geometric H0 splitting
   gives `originalFiniteStageTotalQuotientMap`
   into concentrated H0(Q_EF).
   `originalFiniteStageTotalRow0` proves the resulting
   O_K-linear map is SURJECTIVE and its kernel is
   EXACTLY the true composite finite kernel injection
   `M_A.P0 → M_D.P0`, by genuine product-coordinate
   exactness, not an assumed determinant result.
   Its degree-one row is IDENTITY on the SAME original
   finite projective `M_A.P1` with zero quotient;
   `originalFiniteStageTotalExact` is consequently
   an ACTUAL degreewise short exact `ExactTwoTerm`
   retaining the original nonacyclic staged differential
   and both extension blocks.
   This is a genuine finite-projective strictification,
   not unsupported raw Čech cochain projectivity.
3. **An ACTUAL original finite graded 3×3 producer.**
   `originalFiniteStageFirstExact` and
   `originalFiniteStageSecondExact` are precisely the
   preexisting genuine `ExtensionModel.finiteSequence`
   constructions of the E and F Cartier stages.
   `originalFiniteStageSupportedRow0` is the
   original *geometric* H0 supported quotient short exact
   row, expressed through the integral splitting above.
   `originalFiniteStageSupportedExact` makes it a
   TWO-TERM exact row with true empty degree-one
   quotient (PUnit), not a fabricated H1.
   Together with `originalFiniteStageTotalExact`,
   these four real sequences produce
   `originalFiniteStageFiltrationSquare0` and
   `originalFiniteStageFiltrationSquare1`,
   proved as explicit finite-module map identities.
   The original first/second finite injection maps
   are identified with those in this 3×3 diagram.
4. **A concrete FULL graded/Koszul determinant theorem
   ON THAT ACTUAL E/F FINITE TOWER.**
   `originalFiniteStageCanonicalGradedFiltration`
   directly instantiates the repository's already proved
   `canonicalInsertionMap_filtration` on the four
   original finite-projective `ExactTwoTerm` rows
   and their true two filtration squares. All needed
   quotient projectivity comes from the real finite-flat
   support or total-supported H0, and the original
   stage modules are the actual R24 finite projective
   extensions. The theorem therefore gives a
   SOURCE-LEVEL equality of the TWO FULL integral
   two-term determinant insertion compositions within
   this ONE ordered filtration, with the original
   degree-one inverse determinant and Koszul sign
   computed by the generic existing producer.
   It does NOT supply the two-order permutation
   equality as an additional premise.
   As it is parametrized by E,F, the same source
   expression can be instantiated in F,E order,
   but the two total quotients Q_EF vs Q_FE and
   their finite-model comparison still require
   the actual geometric order-change attachment.
5. **Original geometric normalization of the finite
   filtration quotient legs.**
   `originalFiniteStageSupportedRow0_injection`
   and `..._projection` identify the finite
   supported row's injection/quotient precisely
   with the ORIGINAL `commonCechTruncationMap`
   H0 of the true Q_E(N(-F))→Q_EF and
   Q_EF→Q_F sheaf maps. The resulting
   `originalFiniteStageTotal_innerFactor` and
   `..._outerFactor` identify the two
   actual finite-stage quotient legs (on the FULL
   finite degree-zero modules) with their original
   supported geometric factorization through the
   chosen split total quotient.
   Thus the new finite 3×3 H0 maps are not arbitrary
   class-level lines. Still, this does not yet
   identify the CHOSEN split-total finite projection
   as a chain map up to homotopy with the independently
   constructed original GEOMETRIC total projection
   `originalFiniteTotalQuotientProjection` from R25.

**CRITICAL STOP LINE / what Round 26 does NOT prove:**
The one-order E/F finite-projective graded 3×3 determinant
filtration has now been written, and its finite H0 supported
legs agree with actual original geometric S6 maps.
But the total quotient map was constructed from a
CHOSEN integral splitting; source-only exactness of
that map does not imply it is homotopic to R25's
independently constructed ACTUAL original sheaf-induced
finite total quotient map. In the presence of nonzero
integral ambient H1/torsion such a homotopy must NOT
be inferred merely from equality on H0. The comparison
of the E/F vs F/E source-model and total-quotient
order swaps, the graded QUOTIENT-FACTOR PERMUTATION
and its precise Koszul sign, and the final equality of
the TWO PUBLISHED nonacyclic
`arithmeticTwoStageInsertion` maps are all STILL OPEN.
So are integral canonical CUBE/VAR, universal D1 moving
or vertical support, presentation/embedding independence
and genuine geometric base change.

**Certification / no-compilation requirement.**
All Round-26 new Lean declarations are COMMITTED SOURCE
CANDIDATES, NOT Lean kernel-certified proofs. No
compilation, CI or transitive axiom probe was executed.
Even proofs with no `sorry` may have API/elaboration
defects. The 28 new axiom probes remain unrun.

**Remaining gap list at end of Round 26:**

- **D1 / P0:** universal horizontal two finite-flat
  Cartier presentation of every invertible L or a
  true integral derived vertical supported CUBE
  retaining H0/H1 and torsion.
- **D2 / P0:** identify the new E/F chosen-split
  finite total-quotient chain map with the R25
  independently constructed ORIGINAL geometric
  total finite-quotient projection, with an actual
  extension-block/H1 compatible chain homotopy or
  stronger commutative filtered comparison.
  Transport the resulting FINITE 3×3 source/quotient
  diagram through the original E/F vs F/E
  double-kernel source isomorphism and the genuine
  Q_EF↔Q_FE cokernel-order isomorphism. Prove
  the exact supported quotient-factor graded
  permutation/Koszul sign and consequently the
  E/F-vs-F/E equality of BOTH PUBLISHED
  `arithmeticTwoStageInsertion` maps;
  complete canonical graded integral CUBE/VAR,
  model/presentation/embedding independence and
  real geometric curve base change.
  The R26 one-order FULL finite-projective 3×3
  graded determinant coherence is WRITTEN,
  but source-only / UNCOMPILED.
- **D3 / P1:** original geometric dualizing
  H0, Serre cup/residue trace, true GAGA
  and integral S4/S6 determinant-lattice comparison.
- **D4 / P1:** original cohomological Quillen norm
  and Bott–Chern anomaly.
- **D5 / P1:** original-map Deligne/Faltings/
  Jorgenson/Wentworth normalization, 2π/signs.
- **D6 / P1:** fixed-original-map numerical
  arithmetic Noether, never the invalid
  universal isometry-degree bridge.
- **D7 / P2:** typecheck/repair all new Lean
  sources and audit transitive kernel axioms,
  imports, CI and whole branch integration
  when compilation is permitted.

## Round 27: TRUE integral geometric-vs-split total quotient automorphism and normalized graded 3×3

**Opening gap register at R26 frontier.** D2 had an ACTUAL finite-projective
E/F 3×3 exact two-term model and the full graded
`originalFiniteStageCanonicalGradedFiltration`, but its original TOTAL
quotient arrow was obtained from a CHOSEN integral splitting of the
supported H0 exact row. The independent R25 geometric quotient
`originalFiniteTotalQuotientProjection` was sourced through the
actual original N→Q_EF sheaf map and a projective-model homotopy.
It was mathematically INVALID to infer that these two quotient
projections are equal/homotopic solely from their H0 restrictions:
the original ambient H1 and off-diagonal extension blocks may be
nonzero. The required reconciliation, the E/F-vs-F/E graded
quotient-factor permutation, published two-order insertion equality,
global CUBE/VAR, D1 and D3–D7 remained OPEN.

**New original source commits, ALL on `codex/drr-branch` with NO
Lean compilation, axiom execution or CI:**

- `2ac54313b814cf4cb97d301bbbd285a4bdaf0494` —
  `Divisor/OriginalTwoStageStrictKernelComparison.lean`;
- `f87f8d4e7cae111fea8e29ff4af12e7f9cfe18c4` —
  `Divisor/OriginalTwoStageStrictTotalQuotient.lean`;
- `7d299a7cb270665b3a8763804e41cb6fec1ef6bd`,
  with static source repairs `b948d0d19502157bcf6a701e280d9b0377c6328a`
  and `d07d6736155242b209bc6b2750a2a021d2340635` —
  `Divisor/OriginalTwoStageIntegralQuotientDefectEquiv.lean`;
- `b8775aaeba90ff33f44631e97983e37706b6ef60` —
  `Divisor/OriginalFiniteGeometricQuotientFiltration.lean`;
- `68ca2fa12f6abd6b05fe783bba450edbbb0e69b0` —
  `Divisor/OriginalFiniteGeometricGradedDeterminant.lean`;
- `9d40c52e595795e324b069c798c64bad264d33c1`,
  with coordinate theorem `a5964f5dbda84112ae26070af5247a159f39fc74` —
  `Divisor/OriginalFiniteGeometricDeterminantDefect.lean`;
- `db4fd20ecb02ed4d6b33b3b215f81dbc24476ce2` —
  `Divisor/OriginalFiniteGeometricQuotientDefectAudit.lean`,
  36 named `#print axioms` probes, ALL UNEXECUTED.

**New noncircular mathematical producers written as UNCOMPILED Lean source:**

1. **Homotopy STRICTIFICATION over the ORIGINAL kernel.**
   The generic `TwoTermHom.strictifyByHomotopy` changes a
   true integral two-term comparison `u:T→D` by an ACTUAL
   homotopy `h:T¹→D⁰`:
   `u_strict⁰=u⁰-h∘d_T`,
   `u_strict¹=u¹-d_D∘h`.
   `strictifyByHomotopy_homotopy` proves the real chain
   homotopy. The new generic
   `strictifyByHomotopy_kernel` shows that when the ORIGINAL
   finite kernel inclusion is IDENTITY in degree one, the
   R24 relative kernel homotopy makes the source kernel
   square STRICTLY commute after this correction.
   `originalTwoStageToTotalStrictFiniteComparison_kernelSquare`
   specializes to the TRUE R24 double-Cartier
   E/F staged/direct finite models. The corrected comparison
   remains a genuine H0/H1 quasi-isomorphism including torsion,
   since it is homotopic to the old original model comparison.
2. **The REAL original geometric quotient map factors through
   the R26 chosen split with a FORCED correction.**
   Postcompose this strictified comparison with the PREEXISTING
   `originalDirectFiniteTotalQuotientProjection`. The resulting
   `originalTwoStageStrictTotalProjection` is integrally
   CHAIN-HOMOTOPIC to R25's separately constructed true
   `originalFiniteTotalQuotientProjection`, retains the
   nonacyclic original degree-one model, and annihilates
   the original finite double-kernel inclusion STRICTLY.
   Using the already proved ORIGINAL finite exact
   total-quotient row and its integral section,
   `originalTwoStageTotalQuotientDefect` constructs an
   O_K-linear endomorphism θ of the LITERAL original
   `H0_S6(Q_EF(N))`, with the exact FULL finite-degree-zero
   equation
   `q_strict = θ ∘ q_split`.
   `originalTwoStageGeometricVsSplitTotalProjection`
   records the ACTUAL integral chain homotopy
   `q_geometric ≃ θ ∘ q_split`.
   THIS IS NOT THE FALSE assertion `q_geometric=q_split`.
3. **θ is a genuine INTEGRAL AUTOMORPHISM, not a rational
   unit or arbitrary Picard equivalence.**
   New generic
   `TwoTermHom.bijective_f0_of_quasiIso_and_bijective_f1`
   proves from the COMPLETE integral H0/H1 quasi-isomorphism
   that bijectivity in degree one forces bijectivity in
   degree zero, by an element chase using both the
   original kernel and original full cokernel.
   For the ACTUAL R27 strict model comparison, degree one
   is LITERALLY identity by the strict original double-kernel
   square; its degree-zero map is therefore bijective
   over O_K. Its actual kernel-preserving property and the
   original total quotient short exact row then prove
   θ injective and surjective over O_K.
   `originalTwoStageTotalQuotientDefectEquiv` is the resulting
   genuine original integral `LinearEquiv`; its value is
   NOT assumed to be identity, and its determinant is
   NOT set to 1.
4. **The full finite-projective graded 3×3 can be transported
   to the TRUE corrected geometric quotient.**
   Generic
   `ExactRow.transportQuotient` and
   `ExactRow.transportMiddle` prove actual exactness after
   transporting the total quotient arrow by θ and conjugating
   BOTH supported quotient arrows by the SAME θ.
   `FiltrationSquare.transportTotalQuotient` proves all
   three map equalities continue to hold. The new
   `originalFiniteStageGeometricTotalExact` is an ACTUAL
   finite-projective exact two-term row whose quotient
   morphism is LITERALLY the homotopy-corrected original
   geometric total quotient projection, while its original
   degree-one differential, extension block and kernel
   injection are UNCHANGED.
   `originalFiniteStageGeometricSupportedExact`
   is the necessarily transported supported quotient row.
   The original E/F four-row 3×3 still has BOTH
   `originalFiniteStageGeometricFiltrationSquare0/1`.
   Changing the total quotient arrow WITHOUT conjugating
   the supported row would be an invalid shortcut.
5. **Full GRADED integral determinant coherence for this
   corrected E/F filtration.**
   `originalFiniteGeometricCanonicalGradedFiltration`
   instantiates the repository's already proved
   `canonicalInsertionMap_filtration` at the NEW actual
   corrected finite-projective 3×3 rows and both
   filtration squares. The resulting equality of
   two-term integral insertion determinant maps contains
   the full inverse degree-one determinant, unchanged
   nonacyclic off-diagonal block and Koszul sign. This
   is a ONE-ORDER geometric-corrected graded comparison,
   NOT equality of the E/F and F/E published maps.
6. **EXPLICIT integral determinant-line correction / scalar.**
   The original chosen E/F supported short exact H0 row
   and its θ-transported true corrected row have the
   SAME actual original three finite-projective modules
   and original total quotient determinant lattice.
   `originalFiniteGeometricSupportedDeterminantDefect`
   is the ACTUAL automorphism of that original
   determinant lattice obtained as the RATIO of the
   two real `rowDeterminantMap` equivalences.
   Its integral triangle is an exact equality of O_K-linear
   maps; the preexisting row determinant construction is
   section-independent, so no new independent scalar is
   chosen. `originalFiniteGeometricSupportedDefectScalar`
   is the explicit nonzero field-coordinate ratio
   `rowScalar(corrected) / rowScalar(split)`.
   `originalFiniteGeometricSupportedDefect_coordinate`
   gives the pointwise action of the ACTUAL determinant-line
   automorphism as this concrete ratio times the original
   integral lattice element. The ratio is nonzero and
   corresponds to an integral line automorphism, but
   **NO equality to 1 or predetermined Koszul sign
   has been proved**.

**Concurrent branch note.** A separate mid-round commit
`59bf6cc6906ba` extracted and reportedly narrowly checked
the original exact-row SPLIT core. This is independent and
does NOT certify any newly written Round-27 geometric
quotient/graded determinant modules. It is not counted as
D2 closure.

**STOP LINE / precise residual mathematics:**

- The forced integral correction θ_EF between the
  independently constructed original geometric total
  quotient and the chosen-split E/F projective model is
  now CONSTRUCTED, proved (as source) to be an integral
  automorphism, and its ACTUAL determinant-line scalar
  is explicitly isolated. But it need not be identity.
- Repeat/compare with θ_FE for the opposite original
  F/E finite tower and transport the REAL original
  total cokernel order-change `Q_EF ≅ Q_FE`;
  identify the geometric compatibility of their
  quotient-correction determinants on the SAME original
  supported factor lattices.
- Compute the actual ORIGINAL E/F↔F/E
  **quotient-factor graded permutation/Koszul sign**
  on the two finite-projective 3×3 diagrams. The
  R23 compatible-degree-one rank ledger and the
  one-order R27 graded filtration theorem do NOT
  discharge this two-order comparison by themselves.
- Then prove the original
  `arithmeticTwoStageInsertion(E,F) =
  arithmeticTwoStageInsertion(F,E)`
  after the REAL double-kernel source isomorphism
  and the real signed quotient-factor identification
  (this equation is schematic until original source
  tensor factor transports are included).
- Universal original finite-flat moving or vertical
  derived support, canonical global graded integral
  CUBE/VAR, presentation/embedding independence and
  genuine geometric curve base change remain OPEN.
  D3–D6 analytic/trace/metric/constants/Noether remain OPEN.

**Certification boundary:** No Round-27 Lean typechecking,
compilation, `#print axioms` execution or CI was performed.
All new source theorems are UNVERIFIED proof candidates
which may need mechanical API/elaboration repairs.
An explicit proof term without `sorry` is not kernel
certification. The focused 36-probe audit file is
UNEXECUTED.

**Remaining gap register, END of ROUND 27:**

- **D1 / P0:** actual universal horizontal finite-flat
  two-Cartier presentation for EVERY original invertible L,
  or true vertical integral supported derived CUBE
  preserving H0/H1/torsion.
- **D2 / P0:** relate the REAL integral geometric-versus-
  chosen-split total quotient correction automorphisms
  θ_EF and θ_FE under the genuine original double-kernel
  and total-cokernel order swaps; compute the relative
  determinant-line scalar(s), supported quotient-factor
  graded Koszul permutation and TWO-ORDER equality of the
  original published nonacyclic
  `arithmeticTwoStageInsertion` maps. The R27 corrected
  one-order finite-projective graded 3×3 theorem and
  explicit correction scalar are now source-written,
  NOT compiled. Then original integral canonical
  CUBE/VAR, presentation/embedding independence and
  genuine curve geometric base change.
- **D3 / P1:** global original dualizing H0, Serre
  cup/residue trace, genuine H0 GAGA and full original
  integral S4/S6 determinant lattice comparison.
- **D4 / P1:** true original cohomological Quillen
  determinant norm and Bott–Chern anomaly.
- **D5 / P1:** exact Deligne/Faltings/Jorgenson/
  Wentworth 2π, orientation and constants on same map.
- **D6 / P1:** original fixed-map arithmetic Noether
  numerical degree, NOT the invalid isometry-degree bridge.
- **D7 / P2:** complete new-source typechecking,
  transitive axioms, imports, CI, integration once
  compilation is allowed.

## Round 28: bisect two-order θ corrections into original quotient symmetry, finite H0 naturality, and exact H1 connecting obstruction

**Starting critical-path gap after Round 27.** The old source constructed
the *single-order* true integral geometric total-quotient correction
automorphism
`theta_EF : H0_S6(Q_EF) ≃ₗ[O_K] H0_S6(Q_EF)` and its determinant-line
scalar `s_geo(E,F) / s_split(E,F)`. The same definitions with E,F
reversed give an INDEPENDENT theta_FE and Q_FE. The original
cokernel E/F↔F/E order swap, and independent finite ambient
model comparisons, had not been tied to these two correction
automorphisms. A naive cancellation of
`H0(N)→H0(Q_EF)` would be INVALID when the original
double kernel has nonzero H1. Thus R27 did NOT prove
relative θ conjugacy on all Q, the quotient-factor
Koszul permutation or equality of the two published
`arithmeticTwoStageInsertion` maps. D1 moving/vertical
support and D3–D7 remained independently open.

**R28 bisected D2 into exact mathematical leaves:**

| Leaf | Prior status | R28 outcome (SOURCE ONLY, UNCOMPILED) |
|---|---|---|
| D2.28a — geometric total cokernel order map | H0 integrality and true quotient-source normalization not attached in a single producer | **Written:** genuine `Q_EF≅Q_FE` fixed-S6 H0 linear equivalence and concentrated quotient chain map, both over O_K |
| D2.28b — ambient H0 naturality | E/F vs F/E finite projective quotient diagram over the *geometric* cokernel order map missing | **Written:** actual original finite-model H0 naturality using geometric S6 augmentation homotopies and quotient-cycle inclusion |
| D2.28c — θ relation | Two independent integral corrections θ_EF, θ_FE not related | **Written ON REAL AMBIENT H0 IMAGE:** `swap ∘ θ_EF ∘ qsplit_EF = θ_FE ∘ qsplit_FE ∘ u`, with the actual original two-order finite ambient comparison u |
| D2.28d — forced chosen-coordinate map | No canonical correction-aware O_K coordinate transition E/F→F/E | **Written:** `θ_EF ≫ geometric_swap ≫ θ_FE⁻¹` as an integral equivalence, with its strict finite ambient H0-square |
| D2.28e — cancellation obstruction | Possible invalid assumption H0(N)→H0(Q_EF) surjective | **Written:** precise `range(H0(B)→H0(Q)) = ker(δ:H0(Q)→H1(A))` from PINNED SnakeLemma, specializing to original finite two-Cartier sequence |
| D2.28f — reverse symmetry | Independently constructed reverse total cokernel swap not compared with forward inverse | **Written:** original geometric sheaf S6/H0 swaps are involutions by epic cokernel universality; corresponding forced chosen-coordinate transitions are exact reverse inverses |
| D2.28g — extend across H1 obstruction | OPEN | Build degreewise integral filtered/model comparison (or an exact chain homotopy) on all quotient coordinates, not just image of ambient H0; preserve actual connecting/extension class and torsion |
| D2.28h — true signed determinant permutation | OPEN | Compute determinant of the real forced quotient transition relative to both original E/F and F/E supported row determinant maps and the full graded/Koszul factor permutation |
| D2.28i — original published insertion equality | OPEN | Use the actual source swap, both individual-order published normalizations and the signed quotient transition to prove the full ORIGINAL two-order `arithmeticTwoStageInsertion` equality |
| D2.28j — global integral CUBE/VAR | OPEN | Finish original presentation and embedding independence, universal D1 moving or vertical supported derived extension and genuine curve geometric base change |

**Source commits made on the EXISTING `codex/drr-branch` this round
(NO Lean compilation, new branch, axiom execution or CI):**

- `6ef6c3f7250684bbb0973f6ed208781e71b1307c`:
  `Divisor/OriginalDoubleQuotientOrderH0.lean`.
  Produces the actual original `Q_EF→Q_FE` O_K-linear
  H0 equivalence from `commonCechTruncationMap_isQuasiIso`,
  the true original `N→Q` H0 projection square, and the
  concentration-to-S6 augmentation identity for the SAME
  genuine geometric cokernel swap.
- `dfdcb6736da5bfa812d544fe87ac8f756dcb300e`,
  static source repair `c2bae1af1334797292b3c7c041fae83deb6094d2`:
  `Divisor/OriginalTwoOrderGeometricTotalH0.lean`.
  Proves in source the actual E/F→F/E original total quotient
  H0 square for two independently chosen finite projective
  ambient models. The proof works by chasing original S6
  quotient augmentations and the REAL original
  `projectiveModel_comparison_spec` homotopy, then
  cancelling the *injective* genuine quotient-cycle
  inclusion on H0. It does NOT falsely claim equality of
  arbitrary degree-zero finite model maps.
- `abc8f950ee01c419482f2cec6dd4bbcd43d1ae9c`:
  `Divisor/OriginalTwoOrderThetaIntertwining.lean`.
  Turns the R27 ACTUAL integral chain homotopy
  `q_geo ≃ θ∘qsplit` into a genuine H0 map equality
  for each order, then combines with the preceding
  original geometric order square to obtain
  `swap∘θ_EF∘qsplit_EF = θ_FE∘qsplit_FE∘u`
  on ALL integral H0 cycles of the nonacyclic
  finite-projective original N model. NO theta is
  assumed to be identity or a field-only scalar.
- `1e07afcfed2c1b63396efc40bd16f54036589a29`:
  `Divisor/OriginalTwoOrderSplitQuotientTransition.lean`.
  Constructs the honest O_K-linear equivalence
  `transition_EF→FE = θ_EF ≫ original_Qswap ≫ θ_FE.symm`.
  Its defining comparison with theta and the true
  order swap is an identity of COMPLETE original
  total-quotient H0 modules. The finite ambient H0
  square, however, is proved on its TRUE image, not
  extrapolated by a nonexistent surjectivity.
- `71047b544c507fc46dfb0cffff60c4118919cb78`,
  static import repair `62e555b003125b486dc54125876ed165276615ea`:
  `Divisor/OriginalFiniteTotalH0ConnectingObstruction.lean`.
  Specializes the PINNED genuine
  `SnakeLemma.exact_δ'_right` to the project's ACTUAL
  `ExactTwoTerm` original S6 filtration:
  `range(H0 ambient→H0 total quotient) = ker(connecting)`.
  This preserves H1 of the original double kernel and
  its integral torsion. It makes the missing
  surjectivity a PRECISE connecting-class obstruction,
  not a vague potential problem. One cannot cancel
  qsplit_H0 globally unless that boundary vanishes.
- `2c21ca5f445f19e42c75a1fd235ab51a0bbd4f08`:
  `Divisor/OriginalDoubleQuotientOrderInvolution.lean`.
  The two independent geometric cokernel order maps
  preserve the same epi projection N→Q. Cokernel
  universality therefore forces their composition
  to be identity on the original SHEAVES, then on
  the true S6 two-term complexes including degree one,
  then on the genuine integral H0 quotient modules.
  This avoids assuming separate tensor-frame
  involutivity of the source-line comparison.
- `09111c624a854ee31c9b0eb3ee21714535f59fab`:
  `Divisor/OriginalTwoOrderSplitTransitionInvolution.lean`.
  Uses that GEOMETRIC involution to prove the
  forced E/F→F/E chosen-quotient transition and its
  independently constructed reverse are actual inverse
  O_K-linear equivalences, with no θ=1 assumption.
- `31fe0189f9b3d469cc7bb1fc26d0e03d047da140`:
  `Divisor/OriginalTwoOrderQuotientBisectionAudit.lean`,
  26 focused `#print axioms` probes, all UNEXECUTED.

**Critical math stop line.** A global relation between θ_EF and θ_FE
CANNOT be inferred merely from their equality after
precomposition with `H0(N)→H0(Q_EF)`. The original Snake exact
sequence shows that map's image is the kernel of the genuine
connecting `δ:H0(Q_EF)→H1(N(-F)(-E))`; δ can be nonzero
for an ORIGINAL nonacyclic arithmetic line bundle.
The forced integral quotient-coordinate transition is now
CONSTRUCTED and proved to intertwine the two orders on the
actual ambient H0 image and to be reversible. But extending
its compatibility to ALL degree-zero quotient coordinates
and calculating its signed determinant remains a REAL open
D2 geometric/extension-class proof obligation.
The new source does NOT prove canonical CUBE/VAR or the
two original published nonacyclic insertion maps equal.

**Verification boundary.** All R28 declarations are committed
UNCOMPILED SOURCE CANDIDATES. The focused 26-probe audit is
not executed. No Lean kernel certification, builds or CI,
and no assertion that `sorry`-free files typecheck.
Concurrent unrelated narrow checked cores are not
certification of these R28 leaves.

**Remaining D1–D7 gaps at END of Round 28:**

- **D1 / P0:** universal original finite-flat two-Cartier
  horizontal moving/presentation for arbitrary L, or
  genuine vertical integral derived supported CUBE
  retaining the original H0/H1/torsion.
- **D2 / P0:** extend the NEW forced reversible integral
  `transition_EF→FE` beyond the ambient H0-image into an
  actual compatible original finite-projective
  DEGREEWISE filtered quotient comparison respecting
  the genuine `δ:H0(Q)→H1(double kernel)` and both
  nonacyclic extension/off-diagonal blocks. The original
  geometric total cokernel order-swap and its involution,
  the theta intertwinement on true ambient H0 and exact
  Snake obstruction are now SOURCE-WRITTEN, not compiled.
  Compute the integral determinant of the forced
  transition against the TWO original supported
  row determinants, including the true quotient-factor
  Koszul permutation; deduce the full signed equality
  of the TWO PUBLISHED `arithmeticTwoStageInsertion`
  maps after original source/ambient order swaps.
  Then canonical integral CUBE/VAR, presentation/
  embedding independence and geometric curve base change.
- **D3 / P1:** original global geometric dualizing
  H0, residue/cup Serre trace, genuine GAGA and
  integral original S4/S6 determinant lattice.
- **D4 / P1:** genuine original Quillen determinant
  norm and Bott–Chern metric anomaly.
- **D5 / P1:** Deligne/Faltings/Jorgenson/Wentworth
  constants, orientation, sign and 2π on same map.
- **D6 / P1:** fixed-original-map arithmetic Noether
  numerical identity, excluding invalid universal
  isometry-degree bridge.
- **D7 / P2:** compilation/repair of current-source
  declarations, transitive axiom printing, full-branch
  imports, CI and integration once user permits.

## Round 29: STRICT finite two-order kernel/quotient square, Snake naturality and the EXACT remaining H1-image defect

**Starting gap / bisection:** R28 had an ACTUAL O_K-linear
geometric total-cokernel E/F↔F/E swap, its involution and
a forced `theta_EF ≫ geometric_swap ≫ theta_FE.symm`
chosen-coordinate transition. Its commutation with the two
independently chosen ambient S6 finite towers was known ONLY
on the image of genuine ambient H0. A global quotient comparison
could NOT be inferred by canceling that H0 map: the original
Snake LES gives `im(H0 N→H0 Q_EF)=ker δ_EF`, with
`δ_EF : H0(Q_EF)→H1(N(-F)(-E))` potentially nonzero.
The outstanding D2 mathematical task was to make a
degreewise finite-projective order comparison preserving
this original extension class, then compute the full
signed quotient determinant and compare the two PUBLISHED
nonacyclic `arithmeticTwoStageInsertion` maps.
D1 and D3–D7 remained independently open.

**Round 29 source commits — all on EXISTING `codex/drr-branch`;
user-requested NO compilation, no executed axiom printing, no CI:**

- `13819948c9b616230ef6620571b47194058179fe`:
  `Divisor/OriginalTwoOrderStrictFiniteQuotient.lean`.
- `c7a870ab78017ee43e42241402cc119b58c37047`
  and source repair `7f1e5fbbf54c5f1270a0d9fb514b639143415a03`:
  `Divisor/OriginalTwoOrderConnectingNaturality.lean`.
- `8abe0e9251bbb4a078ca1bf55cc79afe5e214a73`:
  `Divisor/OriginalTwoOrderConnectingObstructionFactor.lean`.
- `511fa9c450270136eb5036670dc4d6f730a46fcd`:
  `Divisor/OriginalTwoOrderConnectingImageDefect.lean`.
- `6ccca0b41b6245728e2d8ceadd31030fbbed2772`:
  `Divisor/OriginalTwoOrderConnectingTorsionReduction.lean`.
- `db990929d93cd8f13d3e3d2fce1419ee841f7dfd`:
  `Divisor/OriginalTwoOrderStrictConnectingBisectionAudit.lean`,
  22 focused `#print axioms` probes, ALL **UNEXECUTED**.

**Exact leaf-by-leaf R29 bisection results — SOURCE LEVEL ONLY:**

| Leaf | Specific original-mathematical producer | Status |
|---|---|---|
| **D2.29a** | Strictify the ACTUAL original E/F→F/E finite ambient model comparison over the real double-Cartier kernel injection, using its existing R24 relative integral homotopy | **WRITTEN:** `originalTwoOrderStrictAmbientFiniteComparison` is homotopic to the original integral quasi-iso and its complete double-kernel inclusion square commutes STRICTLY in degrees zero and one |
| **D2.29b** | Descend the strict source square to ALL finite total-supported quotient degree-zero coordinates without assuming global H0(N)→H0(Q) surjective | **WRITTEN:** `originalTwoOrderStrictSplitQuotientMap`, constructed from actual `ExactRow.chooseSection`; `originalTwoOrderStrictSplitQuotientMap_square` is an equality of FULL original O_K-linear degree-zero maps; quotient is not freely chosen by Picard class |
| **D2.29c** | Preserve the TRUE original Snake connecting extension map on ALL quotient H0 classes, including those missed by ambient H0 | **WRITTEN:** generic `ExactTwoTerm.connecting_natural_of_strict_squares` derived directly from PINNED `SnakeLemma.δ'_eq` and original real row witnesses; `originalTwoOrderStrictFiniteTotalConnecting_naturality` specializes it to E/F and F/E original finite towers. Nonzero H1 and integral torsion are retained |
| **D2.29d** | Compare new STRICT quotient transition with R28 FORCED theta/geometric transition; do not overcancel H0 | **WRITTEN:** original full strict quotient chain square; difference Δ annihilates `ker δ_EF = image(original ambient H0 projection)`, not asserted to vanish everywhere |
| **D2.29e** | Identify EXACT domain of remaining geometric/order discrepancy rather than calling it generic “coherence” | **WRITTEN:** unique integral descent `Δ : H0(Q_EF)/ker δ_EF → H0(Q_FE)` and actual O_K-linear equivalence `H0(Q_EF)/ker δ_EF ≃ im δ_EF ⊆ H1(double kernel)`. `originalTwoOrderConnectingImageDefect` is a SPECIFIC map `Ω:im δ_EF→H0(Q_FE)`, with pointwise `Δ(x)=Ω(δ_EF(x))` and proved exact criterion `Ω=0 ⇔ T_strict=T_forced` on all quotient classes |
| **D2.29f** | Determine whether integral connecting **torsion** can cause nonzero discrepancy | **WRITTEN:** target H0(Q_FE) is projective, hence torsion-free over O_K; every torsion class z∈im δ_EF is killed by Ω. Conditional theorem: if ALL of im δ_EF is torsion, then Ω=0 and the two total quotient order transitions agree on ALL original integral H0 classes. No unsupported global H1 torsion assumption |
| **D2.29g** | Compute Ω on possible NON-TORSION connecting image using actual off-diagonal finite extension blocks, or prove Ω=0 generally | **OPEN** — current leaf; nonzero/free image may occur, cannot be discarded |
| **D2.29h** | Prove strict quotient map is the correct geometric filtered map of BOTH finite-flat supported rows and compute its integral determinant relative to the R22 supported exchange and R27 theta defects, with exact quotient-factor Koszul permutation | **OPEN** — a strict kernel/total quotient square and Snake naturality do not themselves supply the signed determinant |
| **D2.29i** | Equality of original E/F and F/E **PUBLISHED** nonacyclic `arithmeticTwoStageInsertion` maps under actual source/cokernel swaps | **OPEN** — do not infer it from the separately sourced per-order normalization or R29 obstruction factorization |
| **D2.29j** | Global canonical graded integral CUBE/VAR, genuine curve base change, presentation/embedding independence, plus D1 universal moving/vertical support | **OPEN** |

**Important mathematical caution.** The original `H1`
connecting image need not be torsion. The new
`originalTwoOrderConnectingTorsionReduction` proves that
Ω kills its torsion elements, NOT that Ω=0 on every
possible non-torsion class, and NOT that the geometric
theta-corrected quotient map has determinant 1.
Thus R29 narrows but does NOT solve the original
two-order graded determinant / CUBE comparison.

**Certification boundary:** These are committed
UNCOMPILED Lean SOURCE CANDIDATES. Even statements with
explicit proofs and no `sorry` are not kernel accepted.
Static review led to one source repair to a generic
finite-map type; 22 focused axiom probes are UNRUN.
Concurrent checked independent cores on the same branch
do NOT certify this R29 proof chain.

**Remaining D1–D7 gaps at END of Round 29:**

- **D1 / P0:** original universal horizontal finite-flat
  two-effective-Cartier presentation for all invertible L,
  or genuinely integral vertical supported derived CUBE
  retaining H0/H1/torsion.
- **D2 / P0:** compute or annihilate the R29 precise
  **non-torsion** connecting-image defect
  `Ω_EF : im δ_EF→H0(Q_FE)` using the original
  off-diagonal extension class (torsion part now proved
  irrelevant), and ensure the resulting strict quotient
  transition preserves BOTH original E/F and F/E
  finite-flat supported 3×3 filtrations. Determine its
  actual integral determinant correction and exact
  graded quotient-factor Koszul permutation against
  the geometric supported H0 determinant exchange,
  then derive the two ORIGINAL published nonacyclic
  `arithmeticTwoStageInsertion` order-equality.
  Finish canonical graded integral CUBE/VAR,
  model/presentation/embedding independence and real
  geometric curve base change. R29 strict finite-model
  and full connecting naturality are UNCOMPILED.
- **D3 / P1:** original global geometric dualizing H0,
  Serre cup/residue trace, genuine GAGA and original
  integral S4/S6 determinant lattice comparisons.
- **D4 / P1:** actual cohomological Quillen determinant
  norm and Bott–Chern anomaly on the same map.
- **D5 / P1:** same-map Faltings/Deligne/Jorgenson/
  Wentworth constants, orientation and 2π.
- **D6 / P1:** numerical arithmetic Noether on the fixed
  ORIGINAL comparison, not invalid isometry-degree bridge.
- **D7 / P2:** defer Lean typechecking/repairs,
  transitive axiom audit, full-branch import/CI
  integration per no-compilation instruction.


## Round 30: TRUE original geometric Snake naturality forces a SQUARE-ZERO integral quotient shear

**Opening D1–D7 bisection / starting frontier (after Round 29).**

D2 had TWO maps on the original finite-projective total Cartier
quotient `H0_S6(Q_EF(N))`:
- `T_strict`, descended from the ACTUAL finite E/F→F/E ambient
  S6 comparison corrected by the original double-kernel
  inclusion homotopy;
- `T_forced = theta_EF ≫ geometric_cokernel_swap ≫ theta_FE.symm`,
  the REAL integral geometric quotient order transition.

They agreed on `ker δ_EF = im(H0 original ambient→H0 Q_EF)`
but their difference
`Δ=T_strict-T_forced` could be nonzero on non-torsion
connecting classes. The R29 remainder was an actual map
`Ω:im δ_EF⊆H1(original double kernel)→H0(Q_FE)`,
known to kill torsion. It was NOT justified to assume Ω=0,
or `H1(doublekernel)=0`, or global surjectivity of
`H0(N)→H0(Q_EF)`.
The two-order integral determinant/Koszul permutation and
the TWO original published insertion map equality were OPEN.
D1 and D3–D7 remain separately open.

**New source commits, all on EXISTING `codex/drr-branch`; NO Lean
compilation, transitive axiom execution, or CI:**

- `f2b41cecab00e01cbe20353472c5583b15f53127`:
  `Divisor/OriginalGeometricDoubleKernelConnectingNaturality.lean`;
- `e8f232b37915151003bf310bf226e539e29b9a61`:
  `Divisor/OriginalFiniteGeometricConnectingComparison.lean`;
- `4b19aa211f8960955bf3ef5a88e2ec83fe70237f`,
  followed by static source repair
  `a212ff5a1850805fed55aacd526fd31ad5c1a14d`:
  `Divisor/OriginalForcedQuotientConnectingNaturality.lean`;
- `e1e5027fafa0e20b6686ff53de9b3600490e4fee`:
  `Divisor/OriginalTwoOrderConnectingReverseKernelDefect.lean`;
- `c4a1157864b21a2bcfbb9bff198da5f918cd68e2`:
  `Divisor/OriginalTwoOrderSquareZeroQuotientShear.lean`;
- `c50e82bbf6dcbe32f7c179c2b5f8f765725bafdf`:
  `Divisor/OriginalTwoOrderIntegralQuotientShearEquiv.lean`;
- `715a7ea4a9205c7c43ed5789c19667a78b64b412`:
  `docs/DRR/ROUND30_SQUARE_ZERO_DETERMINANT_NOTE.md`,
  a concrete ordinary-algebra proof of the remaining
  determinant-one reduction, explicitly NOT Lean certified;
- `af0d90d6e9fbf81cbeec17ef4c3bf5e7b5d607c0`:
  `Divisor/OriginalTwoOrderSquareZeroShearAudit.lean`,
  **22 focused `#print axioms` probes, ALL UNEXECUTED**.

**R30 D2 leaf bisection — source results and remaining gaps:**

| Leaf | Actual original mathematical statement | Round 30 status |
|---|---|---|
| **D2.30a** | The ORIGINAL sheaf-induced E/F/F/E total-kernel `ExactTwoTerm` Snake boundaries commute with the TRUE source double-twist S6 map and geometric total cokernel S6 order swap | **SOURCE WRITTEN** via the original degreewise exact S6 sequences and R29 generic Snake naturality; H1 NOT assumed zero |
| **D2.30b** | The ORIGINAL staged finite connecting map, after the TRUE theta_EF correction, is the geometric S6 Snake connecting map under the original finite-model H1 augmentation | **SOURCE WRITTEN** through the original R27 homotopy-strict staged/direct short-exact row and exact ExtensionModel augmentation |
| **D2.30c** | The original finite double-kernel projective lifting carries its H1 map to the genuine geometric E/F source-order H1 map | **SOURCE WRITTEN** using the PREEXISTING projective kernel comparison augmentation homotopy, keeping all H1 torsion |
| **D2.30d** | The R28 FORCED theta/geometric quotient transition preserves the full original nonacyclic Snake connecting class, including quotient elements outside the image of ambient H0 | **SOURCE WRITTEN** by combining 30a–30c; independent of R29 strict connecting naturality |
| **D2.30e** | The concrete R29 defect `Ω_EF:im δ_EF→H0(Q_FE)` actually lands in **`ker δ_FE`** | **SOURCE WRITTEN** by subtracting the actual strict and forced connecting naturality equations. Thus its target is the image of reverse ambient H0, not all H0(Q_FE) |
| **D2.30f** | Let `S = T_forced.symm ∘ (T_strict-T_forced)` on the original integral supported quotient H0. It maps into `ker δ_EF`, kills `ker δ_EF`, and satisfies **`S²=0`** | **SOURCE WRITTEN** as exact O_K-linear map equality on ALL quotient H0 classes. **Ω=0 is NOT assumed** |
| **D2.30g** | `T_strict = T_forced ∘ (id+S)`, and `id+S` has the explicit O_K-linear inverse `id-S` | **SOURCE WRITTEN** as an integral equivalence, so the REAL strict finite quotient transition is invertible even if the non-torsion Ω is nonzero |
| **D2.30h** | Over a characteristic-zero fraction field, nilpotence of S gives `det(id+S)=1`; for finite-projective modules over the integral domain O_K the equality descends integrally | **ORDINARY MATHEMATICAL PROOF WRITTEN**, see `docs/DRR/ROUND30_SQUARE_ZERO_DETERMINANT_NOTE.md`; **NOT YET LEAN FORMALIZED** in the ACTUAL integral determinant functor |
| **D2.30i** | Transfer the determinant-one shear statement through BOTH original geometrically corrected finite-projective E/F and F/E 3×3 filtrations, compute the true supported quotient-factor graded/Koszul permutation and compare BOTH published nonacyclic insertion maps | **OPEN** — these are the next genuine D2 formalization leaves |
| **D2.30j** | Universal horizontal moving/vertical derived support, integral CUBE/VAR, presentation/embedding independence and true geometric curve base change | **OPEN** together with D1 and D3–D7 |

**Critical NEW mathematical conclusion, and what it does NOT prove.**

The remaining R29 non-torsion connecting-image map Ω does
**NOT** have to be identically zero merely to obtain determinant
coherence. The R30 full original connecting naturality shows that
the actual discrepancy is a SQUARE-ZERO shear on the original
finite-projective total quotient. Its integral quotient-model
inverse is explicit: `(id+S)^{-1}=id-S`.
The ordinary finite-dimensional characteristic-zero argument
shows mathematically that `det(id+S)=1`, even if Ω≠0:
base change to the number field, choose a basis adapted to
`im S⊆ker S`, and descend the determinant scalar to O_K.
But the project STILL needs a **LEAN CHECKED ORIGINAL
DETERMINANT-LINE FORMALIZATION** of that lemma using the existing
`IntegralDeterminantData`/`LambdaLine` API,
and proof that it matches BOTH ORIGINAL finite-flat supported
quotient rows with their graded/Koszul factor permutation.
The full original published `arithmeticTwoStageInsertion`
E/F-versus-F/E equality is NOT YET established.
Neither CUBE/VAR nor full DRR is complete.

**Verification / concurrent work.** All R30 new source
declarations are UNCOMPILED and may need Lean elaboration
repairs. The 22 axiom probes have NOT been run. Concurrent
narrow verification of unrelated projective twist/core
results on the same branch is not certification of this R30
geometric/finite model proof chain. No new branch was made.

**Remaining D1–D7 gaps at END of Round 30:**

- **D1 / P0:** original universal horizontal two finite-flat
  Cartier presentation for EVERY invertible line L,
  OR true integral vertical derived supported CUBE
  retaining H0/H1/torsion.
- **D2 / P0:** formally prove **`det_{O_K}(id+S)=1`**
  on the EXACT original integral determinant line of
  `H0_S6(Q_EF)` for the R30 square-zero quotient
  shear `S`; compare the resulting forced-versus-strict
  quotient determinant equivalence with BOTH original
  E/F and F/E supported quotient row determinants and
  their true graded/Koszul permutation, retaining all
  original nonacyclic extension blocks and independent
  finite-model homotopies. Then prove equality of the
  TWO PUBLISHED `arithmeticTwoStageInsertion` maps
  under actual double-kernel and total quotient swaps,
  then canonical integral CUBE/VAR, presentation/
  embedding independence and genuine geometric
  curve base change.
  **Ω=0 is no longer a prerequisite for the determinant
  equality** (its effect is square-zero), though actual
  chain-map equality Tstrict=Tgeom would require Ω=0.
- **D3 / P1:** global original dualizing H0, residue/cup
  Serre trace, genuine GAGA and original S4/S6
  integral determinant-lattice comparison.
- **D4 / P1:** genuine cohomological Quillen norms and
  Bott–Chern anomaly on the original determinant map.
- **D5 / P1:** same-map Faltings/Deligne/Jorgenson/
  Wentworth normalization, 2π, signs, orientations.
- **D6 / P1:** numerical arithmetic Noether for the
  FIXED original geometric comparison, never the invalid
  universal isometry-degree bridge.
- **D7 / P2:** current sources are uncompiled; typecheck,
  repair elaboration/API issues, run transitive axioms,
  branch import/CI certification and integration when
  permitted.


## Round 31: actual original finite-projective square-zero determinant LATTICE and strict-versus-forced quotient map equality

**Opening bisection, post R30:** The original E/F-to-F/E
finite-projective total-supported quotient comparison
`T_strict` was shown in uncompiled source to factor as
`T_forced ∘ (id+S)` with an actual integral square-zero
shear `S²=0`. An ordinary mathematical proof showed
`det_K(id+S_K)=1`. What was **NOT** Lean-formalized
was this exact scalar in the ORIGINAL
`IntegralDeterminantData.basis`, its action on the
genuine `O_K` determinant LATTICE (not just a Picard
class), or equality of the strict and forced
E/F↔F/E quotient determinant maps in the same
normalization. The independent original F/E target
basis/row graded comparison and published insertion
equality remained open. D1 and D3–D7 separately open.

**New source commits (same existing `codex/drr-branch`,
NO compilation, no executed axiom check, no CI):**

- `acdbefc5e54d23cb4f5eb2f10d3e9ce7702765ae`:
  `SerreLambda/SquareZeroDeterminantCore.lean`.
- `6793939bb68c554eb76b43894dc7a245af46b6de`:
  `SerreLambda/SquareZeroIntegralDeterminantScalar.lean`.
- `2c972a0db04c981f071c718786aa8ba935d1c392`:
  `DRR/Divisor/OriginalTwoOrderSquareZeroDeterminantLattice.lean`.
- `271e9b1e2085d3d595ea2bb36980fe4681e46b2c`:
  `DRR/Divisor/OriginalTwoOrderStrictForcedDeterminantScalar.lean`.
- `66d569b5e5aed5ee54322f613aac1a526422b41d`:
  `DRR/Divisor/OriginalTwoOrderStrictForcedDeterminantLattice.lean`.
- `d38d74a341057c2960e5823cef15a029e6c91ec7`:
  `DRR/Divisor/OriginalTwoOrderSquareZeroDeterminantAudit.lean`,
  **17 targeted `#print axioms` probes, ALL UNEXECUTED**.

**Genuine original mathematical source producers in R31:**

| D2 leaf | Exact source result | Status |
|---|---|---|
| **31a** A finite-dimensional field square-zero endomorphism has determinant 1 | **SOURCE WRITTEN:** factor `s : V→V` through its ACTUAL range I. Original `inc:I→V` and `core:V→I` satisfy `inc∘core=s` and `core∘inc=0` from `s²=0`. Mathlib PINNED `Matrix.det_one_add_mul_comm` yields `det(1+s)=det(1+0)=1`. No diagonalizability or global integral basis assumption |
| **31b** Base change preserves the square-zero shear and its exact determinant coordinate | **SOURCE WRITTEN:** `baseChange_squareZero`, `baseChangeEquiv_one_add_shear`, `determinantScalar_one_add_squareZero`. Use the ACTUAL original Steinitz `baseChangeEquiv` and SAME original `IntegralDeterminantData.basis` on the finite-dimensional fraction-field fibre; scalar exactly 1, not chosen by a class identity |
| **31c** Original concentrated double-Cartier total quotient has the SAME determinant lattice as earlier S6 H0 | **SOURCE WRITTEN:** canonical O_K-linear equivalence from concentrated `H0([H0(Q_EF)→0])` to the true original S6 H0, then `IntegralDeterminantData.pullback`. Literal equality of original integral invertible determinant lattices by `pullback_lattice` |
| **31d** The actual R30 integral square-zero shear acts trivially on the original TOTAL QUOTIENT determinant lattice | **SOURCE WRITTEN:** specialized scalar-one theorem and actual `integralDeterminantEquiv` with original `canLattice_map_baseChangeEquiv`; `originalTwoOrderSquareZeroDeterminantLatticeMap_refl` asserts equality of genuine O_K-linear maps, not only Picard classes |
| **31e** Compare the independently sourced STRICT and FORCED quotient-order determinant scalars without falsely equating their target bases | **SOURCE WRITTEN:** construct `originalTwoOrderForcedTargetDetData` by pulling the original E/F determinant data to the F/E quotient via the genuine forced geometric/theta equivalence; `determinantScalar_trans` and the square-zero scalar-one theorem prove strict and forced have the SAME scalar in this normalized target basis (indeed both equal 1) |
| **31f** Equality of the corresponding true O_K determinant lattice maps | **SOURCE WRITTEN:** `originalTwoOrderStrictForcedDeterminantLattice_agree` uses the two actual `integralDeterminantEquiv`s and source scalar equality, yielding a literal equality of integral lattice maps on every element. The nonzero Snake obstruction Ω may persist as a map; its square-zero shear is determinant-invisible |
| **31g** Compare forced-transported target determinant datum to INDEPENDENT original F/E datum | **OPEN:** prove and instantiate original same-object determinant BASIS change (ranks/casts) into `originalDoubleSupportedConcentratedDetData C F E...`. No free identification of two basis choices |
| **31h** Attach the normalized quotient determinant result to BOTH original E/F and F/E finite-flat supported 3×3 row determinant morphisms with the correct graded/Koszul factor permutation and complete degree-one extension-model comparisons | **OPEN** — the quotient determinant equality alone does NOT give signed two-stage insertion equality |
| **31i** Derive exact equality of BOTH PUBLISHED original `arithmeticTwoStageInsertion` maps under genuine source/quotient order swaps | **OPEN** |
| **31j** Universal moving/vertical derived support, canonical integral CUBE/VAR, presentation/embedding independence and genuine curve base change | **OPEN**, as well as D3–D7 |

**CRITICAL verification and mathematical distinction:** All new R31
declarations are **UNCOMPILED Lean source candidates**, even
where their proof terms have no `sorry`. Source-level
matrix/API elaboration and transitive axiom issues may
remain. The actual R31 mathematics shows WHY a square-zero
quotient shear has determinant 1 on the original finite
projective generic fibre, and writes the corresponding
lattice transport; it does NOT certify the Lean files.
The true two-order quotient-factor GRADED/Koszul
permutation and original PUBLISHED insertion-map equality
remain OPEN. A concurrent checked two-omega/Archimedean
source integration and endpoint review on this branch
are independent and not counted as verification here.

**Remaining D1–D7 gaps at END of Round 31:**

- **D1 / P0:** original universal horizontal finite-flat
  two-effective-Cartier presentation for EVERY line L
  OR genuine vertical supported derived CUBE retaining
  integral H0/H1 and torsion.
- **D2 / P0:** complete the ORIGINAL same-object
  determinant basis transport from the forced-normalized
  F/E target data to the INDEPENDENT original F/E total
  quotient data; compare BOTH original E/F and F/E
  supported finite-flat `rowDeterminantMap`s under
  this order swap and the R31 determinant-one strict/
  forced quotient equality; prove the exact
  quotient-factor **graded/Koszul permutation** with
  original nonacyclic extension blocks and source/model
  homotopies. Then derive equality of the TWO
  PUBLISHED `arithmeticTwoStageInsertion` maps,
  global canonical integral CUBE/VAR, presentation/
  embedding independence and true geometric curve
  base change. The determinant-one ORIGINAL lattice
  and normalized quotient comparison are now
  SOURCE WRITTEN, **UNCOMPILED**.
- **D3 / P1:** original global dualizing H0,
  Serre residue/cup trace, honest GAGA and original
  integral S4/S6 determinant-lattice comparison.
- **D4 / P1:** actual cohomological Quillen norm
  and Bott–Chern metric anomaly.
- **D5 / P1:** exact original Deligne/Faltings/
  Jorgenson/Wentworth constants, 2π, orientation/sign.
- **D6 / P1:** original fixed-map numerical arithmetic
  Noether; exclude invalid universal isometry-degree.
- **D7 / P2:** deferred new-source typechecking,
  transitive `#print axioms`, complete imports,
  CI and whole-branch integration.


## Round 32: close independent F/E total-quotient determinant BASIS transport (source only)

**Opening gap:** Round 31 source-wrote the original integral square-zero
shear determinant-one theorem and actual equality of strict versus
forced geometric E/F→F/E quotient determinant LINE maps, but only
in a target basis TRANSPORTED along the forced original quotient
equivalence. It explicitly left open comparison to the independently
chosen original F/E `IntegralDeterminantData` basis/lattice.
The supported exact-row determinant comparison, graded/Koszul
quotient factor swap and BOTH PUBLISHED nonacyclic insertion maps
also remained open.

**New commits** on existing `codex/drr-branch`, without compilation:
- `9c478dc160228f2dc8160cf487f4467e5ea97b9a`:
  `Divisor/OriginalTwoOrderIndependentTargetDeterminant.lean`.
  Defines `originalTwoOrderForcedToIndependentTargetDeterminant`
  as the ACTUAL integral determinant-lattice map between the
  forced transported F/E basis and separately chosen F/E basis,
  using the true identity linear equivalence on the SAME F/E
  quotient O_K-module and the preexisting
  `integralDeterminantEquiv` with its canonical-lattice
  compatibility. It does **not** identify independent bases by
  definition or assume their change-of-basis scalar is one.
  `originalTwoOrderStrictForcedIndependentDeterminant_agree`
  composes the R31 equality with this genuine integral
  target-basis comparison and gives equality of the strict
  and forced total quotient determinant LINE maps into the
  actual independently chosen original F/E datum.
- `eada45708b45eeb491c586d904e04f92d0f0c9a3`:
  `Divisor/OriginalTwoOrderIndependentTargetDeterminantAudit.lean`,
  two `#print axioms` probes, both UNEXECUTED.

**Boundaries:** The result is source-written and UNCOMPILED.
This closes only the total-quotient TARGET BASIS reconciliation
as a proposed Lean proof. No claim is made that the R31/R32
proof chain elaborates or is kernel certified.
It does **not** identify the original E/F and F/E
finite-flat supported quotient row determinant maps or their
graded quotient-factor Koszul sign. The two published
`arithmeticTwoStageInsertion` maps are still not proved equal.

**Remaining gap list after Round 32:**
- **D1 / P0:** universal horizontal effective finite-flat
  Cartier presentation or genuine vertical supported derived
  CUBE preserving H0/H1 and torsion.
- **D2 / P0:** attach R32 total-quotient determinant equality,
  now normalized in independently chosen original F/E data,
  to BOTH genuine finite-flat supported E/F and F/E
  `rowDeterminantMap` filtrations; calculate the exact
  graded/Koszul quotient-factor permutation using original
  nonacyclic finite two-term extension models; use actual
  original source and ambient model comparisons to prove
  equality of the two PUBLISHED
  `arithmeticTwoStageInsertion` maps. Then globally
  canonical integral CUBE/VAR, independence and geometric
  base change. Source verification remains deferred.
- **D3 / P1:** original dualizing H0, genuine cup/residue
  Serre trace, GAGA and integral determinant-lattice comparison.
- **D4 / P1:** genuine Quillen norm and Bott–Chern anomaly.
- **D5 / P1:** exact original-map constants, 2π and orientations.
- **D6 / P1:** fixed-original-map numerical arithmetic Noether.
- **D7 / P2:** Lean compilation, axiom certification and
  full branch integration remain unperformed.


## Current remaining-gap register (post Round 32)

| ID | Severity | Mathematical producer still required | Boundary / re-use |
|---|---|---|---|
| D1 | P0 | Produce original finite-flat relative Cartier E,F plus O(E-F) ≅ L for every L, or establish vertical supported-CUBE with full H0/H1; avoid treating vertical support as finite flat | explicit two-divisor finite-flat norm calculation (Round 9 source candidate), universal existence OPEN |
| D2 | P0 | Attach now independent-F/E-target-normalized original total quotient determinant-line equality to BOTH actual E/F and F/E finite-flat supported row determinants, calculate exact graded/Koszul quotient-factor permutation in the genuine nonacyclic finite-projective two-stage models, and prove equality of both published arithmeticTwoStageInsertion maps; then canonical integral CUBE/VAR, presentation/embedding independence and geometric base change | Round 32: forced transported F/E determinant basis reconciled with independently chosen original F/E basis by a true identity-module integralDeterminantEquiv; strict/forced line-map equality transported to independent datum, source-only and UNCOMPILED |
| D3 | P1 | Globalize actual cotangent/Jacobian coefficient frames into H0(omegaAdj tensor L^-1); prove algebraic cup/residue trace compatibility, H0 algebraization, then S4/S6 determinant GAGA and lattice | local frame comparison already in ComplexFibreActualCotangentSerreComparison; literal H1 integral already in GagaLiteralSerreTrace |
| D4 | P1 | Define true cohomological Quillen norms, compare Bott–Chern anomaly on actual surface | heat/zeta spectral determinant constructed, but its attachment open |
| D5 | P1 | Prove Faltings/Deligne/Wentworth constant and 2pi conventions for same actual isomorphism | external calculations assumed complete; DRR transport not completed |
| D6 | P1 | Ensure no old vacuous degree consumer is used; instantiate the original fixed-scalar Noether map and norms only after D2–D5 | impossible bridge quarantined in assembly and Lemma5; existing Noether.Comparison |
| D7 | P2 | Typecheck all changed source and audit transitive axioms, coherences, whole-branch imports | No compilation or CI performed |

**Next bounded D2 producer:** build the two original supported finite-flat quotient ROW determinant comparison triangles against R32's independently normalized F/E total determinant line; compute the graded quotient-factor Koszul sign and attach those triangles to the original finite S6 two-stage insertion maps. The underlying total-quotient source/basis comparison is source-written, not kernel-certified. Do not assume arbitrary quotient bases agree; no Lean compilation or axioms performed.
