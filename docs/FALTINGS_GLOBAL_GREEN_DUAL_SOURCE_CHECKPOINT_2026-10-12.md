# Faltings — original Green/O(p) attachment checkpoint (source-only)

**2026-10-12. Branch:** `codex/faltings-branch`, no new branch.
**Validation:** NO Lean compilation, Lake invocation, or GitHub Actions workflow was performed in this session, as requested. **All newly committed Lean declarations have status U (unvalidated source), not P (checked proof).** This report must not be interpreted as a successful kernel audit.

## Concrete newly authored source

1. `RequestProject/RelativeCanonical/CartierGeometricPointDualGreenMetric.lean`:
   reuse the original global `cartierCanonicalDualPoint` and its already checked local Cartier equation coordinate; construct the reciprocal dual Hermitian core on the **original dual ideal sheaf pullback**. Proposed identities:
   `||v||_{O(D),H} = |c^vee_t(v)| H_t` and
   `||s_D(q)||_{O(D),H} = |t(q)| H_t(q)`.
   In particular **O(-D)'s fibre** does not disappear at a divisor point.
2. `RequestProject/RelativeCanonical/CartierGeometricPointDualMetricCoherence.lean`:
   actual point-fibre dual coordinate multiplier
   `c^vee_{t2}(v) = u(q)c^vee_{t1}(v)` for `t2=u t1`, deduced from the previously constructed **frame-independent original pairing**; hence
   `|c^vee_{t2}(v)| H_{t2} = |c^vee_{t1}(v)| H_{t1}` when `H_{t2}=H_{t1}/|u(q)|`.
3. `RequestProject/RelativeCanonical/CartierCanonicalDualAtPole.lean`:
   port the pre-existing unverified source draft showing the **original canonical dual section** evaluates to zero under the original point-ideal kernel and hence vanishes on its actual O(p) fibre at p.
4. `RequestProject/Archimedean/ComplexFibreOriginalGreenDualMetric.lean`:
   specialize the formerly free regular part `R` in the constructed pole ideal Hermitian core to the **already constructed global normalized Green regular part**. Define the dual core and propose the actual-canonical-section norm formula using its global Green coefficient, plus a positive smooth local neighborhood through the pole.
5. `RequestProject/Archimedean/ComplexFibreOriginalGreenDualMetricCoherence.lean`:
   specialize algebraic dual-coordinate cancellation to the **original principal chart evaluator and genuine global Green coefficient**; positivity is a local hypothesis at the chosen chart point.
6. `RequestProject/Archimedean/ComplexFibreOriginalGreenDualSmoothEquationOverlap.lean`:
   use the existing analytic positive/smooth Green coefficient producer for two Cartier equations for the same original pole on one original principal open, intersect the proved neighborhoods, and derive equality of the actual point-fibre dual norms **for every vector**, not only the canonical section. No assumed smooth weight or norm gluing.
7. `RequestProject/Faltings/Calculus/Theorem1OriginalCanonicalGreenNorm.lean`:
   paper-facing neighborhood theorem identifying the original global canonical O(p) section's Hermitian norm, on the actual dual sheaf point fibre, with the actual global multiplicative Green function, including the pole.

**These are drafts requiring subsequent verification before citation as theorems.** They deliberately do NOT assert globally smooth line-bundle descent or completion of Faltings Theorem 1.

## Exact remaining geometry, not replaceable by formal scalar lemmas

### A. Full original O(p) smooth Hermitian atlas

The same-principal-open comparison must be transported to **arbitrary two neighborhoods of the original point**, using the actual common-open sheaf-frame comparison `GeometricComplexPointDualComparisonOfFrame_overlap`. On their punctured overlap both canonical-section norms equal the **same original global** Green function; use the analytically nonzero original Cartier generators to obtain coefficient covariance there, then extend across p via proved positive smoothness and density of the punctured chart. Finally prove `ContDiffOn` for the descended intrinsic metric in **every** original holomorphic trivialization. The current proof only addresses a chosen principal chart and changes of equation on that principal open. Because p is a complex-fibre point, do NOT assume its O(p) descends to an arithmetic line on `C.X`.

The Green potential currently depends on a **constructed arbitrary positive smooth area** A. Faltings's canonical genus-normalized Arakelov area still requires global differential evaluation, Hodge L2 normalization, genus identification and basepoint-free canonical evaluation in positive genus. Do not silently rename A the canonical area.

### B. Original insertion-map coherence, theta descent, RR

The actual arithmetic insertion `DRR.Divisor.arithmeticInsertion` and model/lift-change coherence already exist; its **two-point geometric** filtration diagram does not. First construct the four actual exact rows and two commuting degreewise squares for O(D), O(D+p), O(D+q), O(D+p+q), including p=q (the jet/residue case); feed these into `DRR.InsertionMaps.FiltrationTwoTerm.canonicalInsertionMap_filtration`. Compare their true quotient determinant factors with the above original O(p) point metric, including the diagonal regular-part and orientation constants. This is needed for adjacent-swap and presentation independence of Faltings's recursively transported determinant norm.

The geometric theta/Abel–Jacobi pullback, its exact determinant comparison and curvature identity must then prove descent to the isometry class of the **original** holomorphic line bundle. `Theorem1OriginalGreenFrameInsertion` proves only framed scalar recurrences, not this original map compatibility.

For arithmetic RR, also construct **vertical insertion** from original fibre-component/stalk lengths, **infinite-place scaling** with the actual determinant and intersection conventions, and **global horizontal/vertical/infinite divisor decomposition and principal-relation invariance**. The conditional `NoetherToRRReverse` is not a geometric proof of these.

### C. Noether's original geometric comparison

The genuine local node cotangent cokernel and its determinant multiplicity are available in DRR. The missing geometric producer is the integral **global Mumford section** on the original surface, actual normalization at every finite component, gluing of its cotangent/boundary complexes, and its archimedean norm exactly equal to Faltings's delta with the chosen RR/Quillen constants. The separate Mumford branch's generic lattice descent and Weierstrass chart invariance are not themselves global Mumford on an arbitrary arithmetic surface. The earlier `NoetherReverse` still explicitly assumes its integral and metric comparison.

### D. Divisor zeta and covering density

`DivisorZetaGeometricH0UnitOrbit` already uses the original finite torsion-free sheaf-theoretic `HR (... ) L 0`, with its legitimate O_K-unit orbit and Cech model. `DivisorZetaCyclicSectionUnitCriterion` identifies **cyclic global section submodules**, not effective divisors on X. The actual effective-Cartier-divisor/section bijection with the specified exceptional vertical (-2) correction and global-unit identification is **missing**.

Next attach actual archimedean weighted L2 and global Green section norms to this H0 lattice, prove the original fixed-class unit-quotiented pole with correct lattice/covolume coefficient, and establish original class quotient, uniform coercive majorant, and exact shell partition. Local Haar counting/ideal-class residue alone does not supply these. Theorem 9 also needs actual cover pullback/pushforward of divisors, projection formula, Riemann–Hurwitz and the dimension-saving bad-image locus.

## Acceptance invariant

No `sorry`, new axioms, invented analytic isometry, GAGA equivalence, global metric, Mumford section, Picard-to-isomorphism jump, or purported RR/Noether/zeta theorem may be inserted as an assumed endpoint. Unverified source remains marked U until a subsequent explicitly authorized check. **No compilation was requested or run in this iteration.**
