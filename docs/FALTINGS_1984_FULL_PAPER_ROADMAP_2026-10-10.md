# Faltings 1984 — COMPLETE Section 1–8 formalization roadmap

**Document type:** source-to-Lean implementation roadmap, **not a completed proof**.
**Paper:** G. Faltings, *Calculus on Arithmetic Surfaces*, *Annals of Mathematics* **119** (1984), pp. 387–424.
**Source examined:** the complete 39-page user-supplied scan, including pp. 387–424, all nine numbered theorems and the section-level corollaries and auxiliary assertions.
**Repository snapshot used for this plan:** ChangweiZhou/arithmetic-cohomology main at 110a8eed3221882f1fcea4696c9ccfd6d5fc1ef6, plus checked material on the Faltings working branch. Names below describe reused modules, not automatic proof-completeness claims.
**Scope:** EVERYTHING in Sections 1 through 8 of the 1984 paper, including Theorems 1–9; not Faltings's separate *Arakelov Geometry on Degenerating Curves* paper.
**Status key:** REUSE = identified implementation of a restricted component; PARTIAL = genuinely proved infrastructure but insufficient source-level conclusion; OPEN = required end-to-end geometric/analytic conclusion not established; AUDIT = verify exact theorem statement/signs independently before acceptance.

## 0. Source table of contents / complete endpoint register

| Section, original printed pages | Main claims that MUST be delivered | Present status |
|---|---|---|
| §1 Introduction, 387–389 | Exact category of regular semistable arithmetic surfaces, hypotheses, notation, global statement of RR/Hodge/Noether/positivity, theorem dependency contract | Source audit possible; original global geometric context NOT yet packaged as source-faithful Lean data with all claims proved |
| §2 Review of Arakelov's work, 389–392 | Finite/infinite Arakelov divisors; principal divisors; genuine admissible metrized line bundles; intersection and symmetry; degrees, base change, dualizing residue metric | PARTIAL: abstract formal divisors, local Cartier restrictions; genuine global Arakelov pairing OPEN |
| §3 Analytical part, 392–403 | Original canonical probability measure, Green kernel, metric on O(P) and omega; determinant volume; **Theorem 1(i), (ii), (iii) and uniqueness**; **Theorem 2** volume lower bound; theta/Jacobian normalization and invariant delta(X); separating-node discussion | PARTIAL: chart heat/kernel methods, conditional Green identities, genuine determinant maps; source-canonical metric, Theorems 1–2, theta descent OPEN |
| §4 Riemann–Roch, 403–407 | Arithmetic Euler characteristic from H0/H1, torsion and Haar covolumes; **Theorem 3**; base change, vertical/horizontal insertion, positive-multiple corollary | PARTIAL: actual cohomology/determinant insertion, horizontal Picard-class DRR; true Haar-volume RR OPEN |
| §5 Hodge index, 407–411 | **Theorem 4(a–d)** (vertical negativity/radical, whole vertical form, Néron–Tate height, signature/numerical equivalence); **Theorem 5(a–b)** positivity and effective-divisor lower bound | PARTIAL: weighted numerical component-matrix lemma; actual height comparison, global signature and positivity OPEN |
| §6 Noether formula, 411–416 | **Theorem 6** (finite node correction and archimedean invariant), metrized Mumford isomorphism, theta/moduli comparison, discriminant boundary coefficients | PARTIAL: relative determinant/Picard and local boundary defects; global normalized geometric isometry and theorem OPEN |
| §7 Elliptic curves, 416–419 | Genus-one theta/eta/Delta identities, Green and omega metric, delta(X), **Theorem 7(a–b)** on omega square and arithmetic Euler characteristic | PARTIAL: Weierstrass polynomial discriminant and certain model lines; exact modular analytic isometry/Thm 7 OPEN |
| §8 Zeta-functions, 419–424 | Arithmetic **divisor** Dirichlet series, **Theorem 8** convergence and positive leading pole, reducible-density corollary, **Theorem 9(a–b)** covering/irreducibility density | OPEN. Do NOT confuse with analytical spectral zeta of heat operators |

**Paper endpoints:** nine numbered theorems (Theorem 1 contains three independent properties plus uniqueness; Theorem 4 four parts, Theorem 5 two parts, Theorem 7 two parts, Theorem 9 two parts), the corollaries after Theorems 3 and 8, the genus-one preliminary lemma, and the auxiliary analytic/theta/degeneration claims used in their proofs. Statements left “to the reader” in the printed paper are NEW obligations, not automatically allowed Lean axioms.

## 1. Common geometry and acceptance policy (spans Sections 1–8)

**Input data** must refer to the original actual geometry: number field K, R = ring of integers, B = Spec R, a projective proper flat curve X/B, generically smooth geometrically irreducible, and where required regular/semistable with connected fibres. The existing ProjectiveFlatRelativeCurve and LCIProjectiveFlatRelativeCurve constructions are starting points, not substitutes for the missing regularity/semistability/geometric connectedness predicates.

**Three strictly different statuses for every result:**
1. An identity for arbitrary numbers/operators/kernels (a reusable lemma);
2. Its instantiation on an actual original curve/divisor/line and normalization;
3. The printed Faltings theorem with all hypotheses and maps.

Only status (3) closes a paper endpoint. A theorem proved from an input that is logically the desired result must not be labelled completed. The source-level correspondence must state whether a scalar, line, metric, current, geometric fibre or determinant object is actually constructed.

**Global metric/normalization ledger:** keep one authoritative ledger for (i) nonarchimedean log(q_v) and thickness; (ii) real/complex multiplicity e_v = 1 or 2; (iii) unit logarithmic Green singularity and Laplacian factor; (iv) norm versus squared norm/Haar volume; (v) determinant signs and H1 inversion; (vi) theta and discriminant sections; (vii) 1/12 in Noether; (viii) lattice covolume/discriminant shifts. Each completed section must agree with the same conventions.

### §1. Introduction (pp. 387–389): deliverable S1

S1.1 Give a formal “Faltings1984Context” referring to the ACTUAL arithmetic curve and separately proved assumptions (no hidden geometric results in a data field). Identify which theorem needs regularity, semistability, genus g>1 or g=1, and which part assumes smooth geometrically irreducible generic fibre.

S1.2 Fix all notation: finite/infinite places and weights; Weil/Cartier/arithmetic divisors; omega_X; the pairings (D,E), chi(L), the theta divisor, delta(X) and arithmetic divisor zeta. Pin their dependency, not their desired properties, at definition time.

S1.3 Publish a literal source page-to-theorem ledger and identify every cited external input (Arakelov, Riemann–Roch on curves, Hriljac/Tate height, classical theta transformations, Mumford, Minkowski, local surface intersection). Import an external theorem only if its precise statement has independently been formalized or explicitly tracked as a remaining theorem.

**S1 acceptance:** all nine theorem signatures and their exact assumptions can be stated without axiomatizing the conclusions. Explanatory introductory motivation needs no “Lean theorem,” but the setup used later must be genuine.

### §2. Review of Arakelov's work (pp. 389–392): deliverable S2

S2.1 **Genuine divisors:** form the actual finite divisor group on the regular surface from codimension-one points (Cartier/Weil correspondence with hypotheses). Adjoin real coefficients at the actual infinite places. Construct horizontal sections and vertical components, full fibre multiplicities, finite/infinite degree and pullback. REUSE FormalArakelovDivisor.lean for coefficient bookkeeping ONLY.

S2.2 **Meromorphic sections and principal divisors:** define div(f) from the original function field and valuations, define the archimedean coefficient from the canonical Green norm, and prove the product formula/principal-divisor intersection zero. No arbitrary “principal relation” imposed as an axiom.

S2.3 **Actual O(D) metric:** construct admissible Hermitian metrics on the genuine complex fibres of O(D); tensor, inverse, pullback and scalar-factor operations. Derive curvature proportional to the canonical measure; no surrogate positive scalar matrix may count as an intrinsic metric. Reuse actual algebraic sections/frame descent and the §3 Green construction.

S2.4 **Global symmetric pairing:** for disjoint horizontal sections prove local finite intersections as sheaf/length expressions and infinity as minus the correctly weighted log Green distance. For shared components use pullback to sections and adjunction and establish independence of decomposition/extension. Prove bilinearity, symmetry, projection/base change and principal vanishing on the original arithmetic curve. REUSE Mumford/SurfaceCartierRestriction and related genuine local Cartier mathematics, but do not infer this global result from an assumed symmetric IntersectionPairing metadata structure.

S2.5 **Relative dualizing sheaf:** construct the actual omega_X, its restriction to each complex fibre and the residue isometry, with compatible finite arithmetic adjunction. REUSE RelativeCanonical and local adjunction; metrized comparison belongs to §3.

**S2 acceptance:** a public theorem constructing the genuine Arakelov pairing and proving its source properties (including nonproper intersection and principal vanishing); no free “IntersectionPairing” assumptions.

### §3. Analytical part (pp. 392–403): deliverables S3-A through S3-F

S3-A. **Arakelov probability measure and scalar Laplacian.** For genus g>0, construct the canonical holomorphic 1-form H0(omega) inner product, orthonormal basis, and the invariant probability area form mu_Ar. Establish its exact mass one and coordinate expression. Specialize the original integrated Dolbeault/heat operator to the unit structure sheaf with canonical norm |1|=1, identify the scalar L2 generator on a dense smooth core and the constant zero-mode projection. Prove the exact scalar Laplacian coefficient used on pp. 393–394 (not merely isospectrality of an unspecified operator). The project currently has genuine line heat operators/heat parametrix but M5ScalarLaplacian gives a separate *input* operator; the original scalar identification is OPEN.

S3-B. **True Green kernel and normalization.** Construct g(P,Q) for P≠Q from the same scalar Laplacian: time-integrate the ACTUAL scalar heat kernel minus the genuine constant projection, with spectral-gap control at infinity. Prove the pointwise weak delta-source PDE, symmetry, zero mean and the local unit logarithmic singularity. Use the ALREADY VERIFIED two-point Gaussian and full Volterra correction bounds (HeatKernelParametrixRemainder.lean with N=0), not another bound on individual terms. Prove the continuous regular part and the first-order zero of the multiplicative Green function. Existing M5ArakelovGreen symmetry/mean-zero data and M5GreenConstruction eigenseries do NOT close this gate. Use ChartCauchyFundamentalIdentity, ChartCauchyRightInverse and local regularity without duplicating them.

S3-C. **Admissible point/dualizing metrics.** Use the original G(P,Q) to define a metric on O(P), its natural O(D1+D2) tensor law, actual fibre O(P)|_P, and the omega residue metric. Prove chart independence and curvature admissibility; repeated points must use a finite regular-part coefficient, never log G(P,P). REUSE M5ActualChartDiagonalGreen, M5ActualChartScaleCocycle, and RepeatedPointGreenMetric only for their verified numerical or chart identities. Their arbitrary rho or named M5 Green input is NOT an intrinsic line-bundle metric.

S3-D. **Theorem 1, all parts and uniqueness.** Define the actual geometric lambda(RGamma(X,L)) = det H0 ⊗ (det H1)^(-1), with the Hermitian volume. Prove (iii) the canonical insertion map under 0→O(D−P)→O(D)→O(D)|P→0 is an ISOMETRY, order independent even for repeated points; use actual CurveInsertionSequence/CurveInsertionMaps, SheafLambdaExact and Mumford/SurfaceGeometricDeterminantTransport rather than new determinant models. Then prove (ii) scaling of an admissible metric by a>0 with exponent chi(L), and (i) isometry invariance for any admissibly metrized line (requires presentation independence). Complete uniqueness up to a single common scalar. The theta/Jacobian descent in Faltings's proof is not implied by the local insertion cocycle and must be proved, not assumed.

S3-E. **Theta/Jacobian descent and delta(X).** Construct Pic^(g−1)(X), theta divisor (locus h0>0), Abel–Jacobi map, normalized theta function and its modular transformation/curvature. Compare the true lambda line on families with O(−Theta), including global metric descents, determinant evaluation and Serre symmetry. Normalize using det H0(omega), define the analytical invariant delta(X) by the original theta/Green determinant formula on p. 402, and show invariance under all choices. For separating-node degeneration, prove the claimed logarithmic growth estimate using the actual local smoothing xy=t and normalized Poisson/Green correction, or explicitly record this as an auxiliary unproved printed assertion until checked; the paper sketches rather than fully proves those estimates.

S3-F. **Theorem 2 (independent substantive theorem).** For every epsilon>0 prove an eventual bound BELOW by exp(−epsilon·d²) for the canonical volume of the specified section unit-ball at large degree d. Formalize the r-point evaluation determinant/Jacobian, Green product and pointwise normalized theta bound, the smoothing kernels K_n with positivity/total mass/support/O(n²), spectral nonpositivity estimate, and the local logarithmic convolution inequality. The proof uses Theorem 1's true volumes and the canonical Green singularity; it is NOT a consequence of the heat-trace asymptotic.

**S3 acceptance:** actual source-faithful Theorem 1(i–iii)+uniqueness, Theorem 2, theta and delta invariant, and exactly scoped separating-degeneration claim. “M5 structure exists” or arbitrary scalar norm transport does not count.

### §4. Riemann–Roch (pp. 403–407): deliverables S4-A through S4-C

S4-A. **Arithmetic Euler characteristic:** on finite R-modules with torsion and real/complex Haar measures, construct
chi(M) = −log(covol(M_free)/|M_tors|) + rank_R(M)·log(covol(R)),
with exact conventions from pp. 404–405. Prove additivity for true volume-exact sequences, base change factor [K':K], and rank-one chi=Arakelov degree. Define chi(L)=chi(H0(X,L))−chi(H1(X,L)) from the original integral cohomology and actual archimedean determinant metric. REUSE completed S3-D and DRR/S6 finite model and original sheaf H0/H1. The old numerical eulerCharRR is not chi(L).

S4-B. **Theorem 3 itself:** prove chi(L) = (1/2)(L,L−omega_X) + chi(O_X), with the exact paper's normalization, first for the zero line and then equality of increments for infinity fibres, vertical components (finite local adjunction/genus) and horizontal sections (true determinant insertion and residue). Justify field extension and effective presentation reduction; neither a Picard-class horizontal relative RR nor a conditional DRR norm ledger alone is the printed arithmetic RR.

S4-C. **Post-Theorem-3 corollary:** for positive degree and positive self-intersection, prove that sufficiently high tensor powers admit an effective positive Arakelov divisor representative, using genuine Minkowski lattice argument, chi-lattice covolume estimates, Jensen inequality and Theorem 2's lower volume bound; ensure H1 torsion and finite-dimensional ranks are derived rather than assumed.

**S4 acceptance:** arithmetic H0/H1 and Haar/torsion theorem verified with source normalization and actual addition in vertical/horizontal components. Corollary separately certified.

### §5. Hodge index (pp. 407–411): deliverables S5-A through S5-D

S5-A. **Theorem 4(a):** for every actual nonarchimedean geometric fibre F_v=Σ a_i C_i, derive the weighted component intersection matrix from the original global S2 intersection pairing. Prove a_i>0, off-diagonal nonnegative, (C_i,F_v)=0, connected incidence; then prove negative semidefiniteness and radical exactly R·F_v. REUSE Faltings/Calculus/WeightedFibreHodge.lean for the already proved arbitrary-multiplicity algebra, NOT as a replacement for the geometric matrix.

S5-B. **Theorem 4(b):** prove orthogonality of distinct place-fibre spaces and the block negative semidefinite vertical pairing, including archimedean fibre spaces and the global degree-zero constraints.

S5-C. **Theorem 4(c):** construct the actual Jacobian Pic^0(X_K), the canonical theta polarization and Néron–Tate height, integral Pic^(g−1) finite-type component normalization, determinant–theta height compatibility and exact coefficient relating (D,D) to −[K:Q]·hat h(D) for D perpendicular to all fibre components. Fix the exact factor from printed p. 408 before closing. Do not assert this as a “height comparison” axiom. This is a distinct hard arithmetic-geometric gate, not a consequence of weighted linear algebra.

S5-D. **Theorem 4(d) plus numerical-triviality:** derive the full signature, rank Jac(X)(K) and fibre-component contributions, the negative definiteness of the subspace perpendicular to any fibre, and the description of numerically trivial divisors modulo rational equivalence/fibre directions. Use genuine Mordell–Weil height positivity and torsion finiteness; the printed “left to the reader” argument needs a proof.

S5-E. **Theorem 5(a,b):** for semistable g>1 establish (omega,omega)≥0 and the precise bound (omega,D)≥(omega,omega)·deg(D)/(4g(g−1)) for every effective D. Prove vertical component genus/adjunction, absence of exceptional (-1)-curves, horizontal-section adjunction, degree-zero Hodge index, and the Minkowski positive-power corollary. **IMPORTANT:** printed Theorem 5(a) on p. 410 says ≥0, not strict >0. Verify exact signs from the scanned page.

**S5 acceptance:** geometric Hodge index/height/signature and positivity on the actual arithmetic intersection pairing, not merely a synthetic negative matrix.

### §6. Noether's formula (pp. 411–416): deliverables S6-A through S6-D

S6-A. **Actual metrized Mumford comparison:** identify lambda(omega), lambda(omega^2), the canonical line intersection and discriminant boundary with the correct tensor powers and maps on a stable moduli family (e.g. lambda(omega)^13 versus lambda(omega^2) twisted by boundary). Do NOT conflate a Picard-class equality with a line isomorphism or isometry. REUSE Moduli/DetCohomology, Mumford/GlobalMumford, DRR/Noether modules but audit their explicit remaining hypotheses.

S6-B. **Finite boundary correction:** for semistable nodes, construct local xy=t^e, cotangent complex, thickness and residue-field factors. Prove their contributions log(q_v)×number of nodes (or thickness-adjusted form on nonstrict models), and glue local chart corrections to the global boundary divisor. REUSE DRR/Noether/Boundary.lean but it explicitly does not prove gluing into the whole arithmetic surface.

S6-C. **Archimedean comparison and theta moduli:** on appropriate finite covers of the moduli stacks M_g and A_g, construct theta-characteristic covers, theta modular multipliers, analytic-to-algebraic line comparison, and archimedean metric defect delta(X) (up to the fixed global constant allowed by the source). Prove independence of components/trivialisations, not simply existence of an abstract scalar defect. Show the boundary coefficient is 1 by a genuine one-node degeneration, bidegree split and compatible determinant/gluing.

S6-D. **Theorem 6:** combine S4-B RR and S6-A/B/C into the original arithmetic Noether formula with finite δ_v and archimedean δ(X) (up to explicitly stated universal constants). Prove exact 1/12 coefficient and real/complex place weight. Handle genus g>1 here; §7 supplies the genus-one case. Distinguish the paper's weaker “some invariant up to constant” claim from a stronger modern Quillen identification; do not add the latter as a prerequisite.

**S6 acceptance:** original normalized Noether numerical formula from *actual geometric Mumford isomorphism and global metrics*, no assumed comparison/isometry fields.

### §7. Elliptic curves (pp. 416–419): deliverables S7-A through S7-C

S7-A. **Genus-one analytic lemma:** identify a smooth elliptic fibre analytically with C/(Z+τZ), Im τ>0. Construct the theta, Dedekind eta and weight-12 modular discriminant and their absolute modular invariance; establish Faltings's explicit Green function g(z1,z2), the norm of dz, and delta(X) as a theta/eta/discriminant expression with all 2π and Im τ factors. Use literal elliptic Fourier eigenfunctions and a justified convergence/regularization argument (pp. 417–419). REUSE genus-one Gaussian/complex analysis only after the exact analytic object is matched.

S7-B. **Actual elliptic arithmetic geometry:** build the regular semistable genus-one Weierstrass/Tate curve model, invariant differential, finite fibre geometry and discriminant divisor. REUSE Mumford/WeierstrassDiscriminant.lean for its polynomial algebra and conditional Hodge lattice, and Moduli/WeierstrassScheme.lean with explicit still-open geometric hypotheses. Neither module proves the full Tate analytic normalization.

S7-C. **Theorem 7(a,b):** prove self-intersection (omega_X,omega_X)=0 for the original semistable elliptic surface; prove the arithmetic chi(omega_X)–discriminant formula with original e_v and eta/Delta infinity terms, i.e. the genus-one Noether statement. Compute the global 12th-power section from the actual Tate discriminant and Hodge norm; do not infer exact constants from “weight 12” alone.

**S7 acceptance:** genus-one preliminary lemma and both parts of Theorem 7 with the exact stated normalizations. This branch can proceed in parallel with S5-C/S6 moduli only after common §2 and source metric conventions are pinned.

### §8. Zeta-functions (pp. 419–424): deliverables S8-A through S8-D

**Hard category boundary:** zeta here is the Dirichlet series over EFFECTIVE ARITHMETIC DIVISORS. It has nothing to do with the analytic spectral zeta used in a Quillen determinant.

S8-A. **Original arithmetic divisor series:** assume semistable regular X/B, L pairing positively with every effective divisor, r=deg L>0, and the paper's orthogonal (-2)-component condition. Construct effective finite Arakelov divisors of degree d modulo the (-2)-curves, arithmetic intersection weight, K-units and real place adjustments. Define ζ_X(L,d,s)=Σ_[D] exp(−s(L,D)), prove local finiteness/grouping and independence of representatives. Justify the finitely generated class quotient and finite-index representatives that Faltings explicitly abbreviates.

S8-B. **Fixed-class lattice zeta and height lower bound:** express divisors in one class by nonzero global sections modulo K× and archimedean norm; construct norm-equivalent lattice Dirichlet series and prove its domain, simple pole with positive residue and meromorphic continuation far enough for the source argument. Establish the strong negative quadratic estimate in E via the genuine S5 Hodge index and adjunction. Sum classes with Gaussian-type decay, controlling uniform constants.

S8-C. **Theorem 8 + corollary:** prove absolute convergence for Re(s) above the printed critical abscissa, expressed through the supremum of dim_K H0(X_K,O(D)) among deg D=d (and the original degree normalization), and existence/positivity of the renormalized limit at the leading pole. Then show reducible divisors of degree d≥2g have zero Dirichlet density and deduce the stated abundance of irreducible divisors, with careful treatment of small/empty divisor degrees. No hand-waving about a “standard lattice estimate”: prove or import the exact estimate and show uniformity.

S8-D. **Theorem 9(a,b):** for a finite cover φ:X'→X of degree m and g'−1>m(g−1), prove:
(a) divisors in a fixed linear equivalence class on X' whose image has lower degree lie in a proper algebraic locus of sections, hence have density zero;
(b) irreducible divisors of the prescribed degree on X possessing a lifting divisor with [E':E]<m have density zero, by the actual height comparison and strict inequality of critical abscissas. Prove the original projection/divisor-degree/field-extension count and finitely many class contributions. Source pp. 423–424.

**S8 acceptance:** Theorems 8 and 9 and the density corollary using the exact **arithmetic divisor** ζ, not spectral heat ζ.

## 2. Global proof-critical dependency graph

The source is not a single 80-stage serial Lean build. Track these independently, merging only *accepted* endpoints:

    S1: geometry + hypotheses + signatures
      |
      +--> S2 finite arithmetic Cartier/intersections + principal divisors
      |      |
      |      +--> S4 actual arithmetic χ/Haar/torsion
      |      |         (wait for S3 determinant metric and insertion)
      |      |       |
      |      |       +--> Theorem 3 --> Minkowski + Theorem 2 --> positive-power cor.
      |      |                          |
      |      |                          +--> Theorem 5 / §5 positivity
      |      |       |
      |      |       +--> Theorem 4(c/d) with global Jacobian heights
      |      |                    |
      |      |                    +--> §8 arithmetic zeta (Theorems 8,9)
      |      +--> §5 geometric weighted fibre component matrix (Theorem 4a/b)
      |
      +--> S3 actual scalar μ/Δ/heat/Green --> O(P), ω residue norm
             |
             +--> Theorem 1(iii) + theta descent --> Theorem 1(i/ii), uniqueness
             |                                    |
             |                                    +--> Theorem 2 --> S4 cor.
             |                                    +--> §6 analytic theta/δ + boundary
             |                                            |
             |                                            +--> Theorem 6
             +--> §7 genus-one theta/eta (parallel once normalization fixed)
                                                     |
                                                     +--> Theorem 7

**Parallel work with no false dependencies:**
- S2 geometric intersection construction versus S3 scalar analytic Green/volume may proceed concurrently, with a shared definition/normalization ledger.
- S5 weighted fibre matrix geometry can start before S4, but Theorem 4(c) depends on the actual global pairing/height.
- S6 moduli/Noether comparison can develop independently of S5(c) but CANNOT be marked as Theorem 6 before S4 and the genuine metric comparison.
- S7 explicit elliptic analytic formula can begin before S6 high-genus moduli closes, but final Theorem 7 requires S2 and S4-style arithmetic χ.
- S8 abstract lattice Dirichlet estimates may be prepared independently; the actual Theorems 8–9 require S2/S5 real intersection and heights.

## 3. First critical proof route, not the entire program

**Near-term actual mathematical blocker:** G0 = specialisation of the constructed line Dolbeault heat to the genuine structure sheaf O_X, with canonical norm-one section, Faltings's canonical probability area measure, scalar operator normalisation and constants projection. The existing Cauchy and *whole* two-point Volterra correction estimates then become useful. A comparison of an arbitrary “Green spectral data” record is not an acceptable replacement.

Near-term steps:
- G0a: canonical isomorphism (complexFibreι)^* O_X ≅ O_(X_σ) and its global unit section, with honest nonvanishing and norm-one frame coefficient.
- G0b: construction of mu_Ar from holomorphic one-form pairing, unit total mass and coordinate density.
- G0c: equality of actual original scalar generator with the specialised line Laplacian on smooth core; closure/semigroup comparison, zero mode = constants (plus connectedness source).
- G1: inherited actual scalar TWO-POINT parametrix + uniform O(t^(-1/2)) full correction, including local/global defect convolution.
- G2: actual normalized Green (integral 0 to ∞), logarithmic singularity and continuous regular part.
- G3: intrinsic O(P) and omega metrics.
- G4: genuine Theorem 1(iii) insertion isometry and coherence, then theta/uniqueness and Theorem 1(i/ii).

**Do not turn G0–G4 into the complete-paper roadmap again.** It is only the *first* part of the above S1–S8 plan.

## 4. Resource reuse and source audit, without “proof by authority”

### Existing modules worth reusing verbatim

- Faltings/Calculus/FormalArakelovDivisor.lean: *formal* finite/infinite coefficients only.
- Faltings/Calculus/WeightedFibreHodge.lean: genuine algebra of *weighted* fibre matrices, assuming inputs; it is NOT the actual geometric fibre intersection.
- Faltings/Calculus/M5ActualChartDiagonalGreen.lean and M5ActualChartScaleCocycle.lean: actual chart derivative laws **conditional** on one starting Green coefficient.
- Faltings/Calculus/RepeatedPointGreenMetric.lean: proven numerical nonreduced insertion, independent diagonal rho input.
- Archimedean/ChartSourceFrozenHeatKernel.lean, HeatKernelParametrixRemainder.lean, ComplexFibreCutoffLocalKernelComparison.lean, ComplexFibreIntegratedSpectralHeat.lean, ChartCauchyFundamentalIdentity.lean: genuine local two-point/heat/Cauchy machinery.
- DRR/Divisor/CurveInsertionSequence.lean and CurveInsertionMaps.lean: original geometric H0/H1 insertion map, not yet metric isometry.
- DRR/Divisor/SheafLambdaExact.lean: determinant-class exactness from the original long exact sequence.
- DRR/HorizontalCube/RelativeRR.lean: relative Picard-class RR on represented horizontal lines, NOT the original arithmetic chi.
- Mumford/SurfaceGeometricDeterminantTransport.lean: integral finite-model line transport, NOT canonical theta/metric isometry.
- DRR/Noether/Boundary.lean: actual node thickness numerical correction but requires global gluing.
- DRR/Noether/Comparison.lean and PoweredComparison.lean: exact degree/defect ledgers with explicit geometric isometry hypotheses, not Theorem 6.
- Mumford/WeierstrassDiscriminant.lean: elliptic polynomial Δ and conditional lattice trivialisation, not Theorem 7.
- Moduli/WeierstrassScheme.lean: explicitly conditional stable-family assembly; Moduli/DetCohomology.lean retains geometric Čech/base-change assumptions.
- Archimedean/HeatConstructedZetaContinuation.lean, etc.: **spectral** zeta; NOT an implementation of §8 divisor Dirichlet zeta.

### Critical source honesty

The paper itself sketches some auxiliary details: §3 separating-node Poisson estimates, §5 numerical-equivalence details, §6 global stack foundations and boundary extension, and §8 finite-index section-class choices. A full formalization must close these with legitimate proofs or track them as *not yet done*. The absence of sorryAx is necessary but NOT enough when a theorem assumes the exact unproved PDE, metric, or isometry as a proposition field.

## 5. Execution and CI rules, applicable to ALL eight sections

1. **Audit before code:** inspect primary source page, current main, working branch, existing theorem signatures, and exact type/hypothesis of the desired map. Do not duplicate an already accepted lemma.
2. **One proof target per iteration:** advance a named S-section subgate; do not manufacture open-ended “foundational” modules without a direct path to the target.
3. **Small target verification:** lake env lean specific/file.lean, or lake build RequestProject.Full.Exact.Module, then print axioms for THAT endpoint. Never habitually build RequestProject.Faltings (thousands of dependencies). Full-root CI only at a completed section or integration boundary.
4. **Two-strike recalibration:** after two failed targeted approaches to a mathematical blocker, stop and publish the precise missing lemma and choose another route. Do not grow a chain of conditional interfaces as a replacement.
5. **Hypothesis and conclusion firewall:** no sorry, admit, sorryAx, custom analytic/geometric conclusion axioms, “standard theorem” assertions without actual import, circular metric defined to force the theorem, or hidden assumptions that restate the missing result.
6. **Source-specific certification:** accepted theorem statement and cited printed page; explicit geometric objects, module paths and named source lemmas; pin Lean version/Mathlib manifest; green exact-target CI; check source escape; exact printed axioms; independent sign/normalisation audit.
7. **Merge discipline:** all new work on non-main branch; compare to latest main before commit or merge; cherry-pick only independent accepted endpoints; do not overwrite concurrent DRR, Mumford, Faltings or Parshin improvements.
8. **Completion definition:** a checklist for §1–§8 with a real source-level checked theorem (or explanatory annotation for §1), all nine theorems and all original subparts, corollaries and essential lemma claims, no orphaned assumed functional facts. Publish one final paper-to-Lean correspondence table and complete integrated audit.

**Historic CI boundary:** regular-part elementary limit CI #38099422858 passed; local Cauchy charge CI #38099779144 passed (standard logical axioms). The later termwise heat integrability CI #38100230632 FAILED on a Lean elaboration error and attempted a redundant goal. That candidate was deleted from the working branch; do not represent it as accepted work. The global 1984 paper is NOT proved.

## 6. Definition of “ship” for the full project

- This complete roadmap is **the planning deliverable** requested before more Lean iteration.
- Each Section §1–§8 receives a corresponding living checked implementation ledger (source page, target declaration, imports, proof status, axiom receipt, CI URL).
- Each of Theorems 1–9 is marked **OPEN / PARTIAL / VERIFIED** independently, never inferred from a green adjacent infrastructure build.
- A “complete formalization of Faltings 1984” may be claimed only once the original specific geometric metric, Haar/torsion Euler characteristic, true Néron–Tate height, moduli/Noether isometries, elliptic modular formulas and arithmetic divisor Dirichlet series are *all* proved against the actual original curve.

**Next action AFTER approval of this full roadmap:** resume only G0a (canonical O_X section/metric), with a tight target and a correct original-sheaf import. Do not start with a 9,000-job build or another elementary scalar Green identity.
