# Faltings: backward-bisected end-to-end proof gaps

Source: Faltings, *Calculus on arithmetic surfaces*, Annals 119 (1984), 387–424,
[doi:10.2307/2007043](https://doi.org/10.2307/2007043). Printed page numbers below.
This updates the RR-first roadmap using Faltings `5cccc448` and main `a3bb75af`.
It does not equate a buildable conditional theorem with the paper's geometric theorem.

## Status and acceptance

- **P — proved producer:** a genuine narrower result with retained successful proof evidence.
- **C — conditional consumer:** useful reduction, but its named geometric premises remain to be produced. Its own compiler status is separate.
- **U — unvalidated candidate:** a concrete retained proof draft; no successful current source-bound check is being claimed here.
- **M — missing mathematics:** the actual geometric producer is not supplied by the cited reduction.

The 18 calculation repairs and empty starter at `5cccc448` passed 19 bounded source checks and 63 standard-only axiom reports. The subsequent permitted full build passed 58 additional source invocations, then stopped while loading an import environment at the unchanged virtual-memory cap. The complete permitted scope has **not** passed. The scope excludes all Parshin paths and dependent roots; this report does not inspect or resume that project. Historical 'uncompiled' comments are not proof receipts, and published source alone is not a successful current check.

## 1. First endpoint: Theorem 3, arithmetic RR (pp.405–406)

Target: the original covolume/torsion arithmetic Euler characteristic satisfies
`chi(L) = <L,L-omega>/2 + chi(O)` on the original arithmetic surface.

Split the induction into four independently testable predecessors:

1. **Horizontal increment.** The original determinant insertion must be volume-exact, with its actual quotient fibre metric. This reduces to Theorem 1 below, arithmetic rank-one volume/degree identification, and residue adjunction. **M** for the assembled original increment.
2. **Vertical increment.** Original component cohomology exactness, finite-field curve RR, component adjunction, and the genuine intersection-length weights. **M** for the original increment. Finite-flat horizontal divisors do not cover this case.
3. **Infinite-place increment.** Actual determinant metric scaling plus ordinary curve RR must match the original infinite-fibre intersection convention. Existing integrated metric-scaling producers are reusable; the original arithmetic determinant/metric comparison is still needed. **M** for the assembled increment.
4. **Generation/decomposition.** Produce the finite horizontal/vertical/infinite sequence representing each original Arakelov divisor, and its invariance under the actual principal relations. **M**.

**C:** `NoetherToRRReverse.rr_of_three_local_insertion_rules_global` derives RR from these three rules and `hDecompose`; it does not construct them. `RRVariation.rrQuadratic_add` and `rrQuadratic_vertical_step` prove only the numerical increment algebra. A source-preserving extraction of that algebra into a non-Parshin module is prepared, with its checks pending.

**Next vertical leaf, separately from the analytic critical path:** the retained draft `ForwardVerticalFibreStalkArtinian.originalHorizontalVertical_localLength_finite_of_fibreKernel` still takes `originalHorizontalVertical_kernelBaseChangeCondition`. The affine kernel is explicitly drafted in `ForwardVerticalTensorKernel.originalAffineVerticalTensor_ker`, and the first original surface-to-horizontal quotient is drafted in `ForwardVerticalStalkQuotientComparison.originalHorizontalVertical_surfaceQuotientEquivHorizontalQuotient`. These are **U**, not completed geometric length results. The next **M** is the exact affine-to-original-stalk base-change kernel identification; then transport finite length and the true residue cardinality. Individual vertical component multiplicities remain a further leaf. **P, newly synchronized:** main's THIRTEENTH receipt verifies `ForwardCartierIdealAtlas` (actual generator-independent ideal pairing), `ForwardResidueFieldDegree` (original residue cardinality/degree formula), and `ForwardTransverseCartierIntersection` (actual multiplicity one under genuine transversality). Reuse those exact finite-weight producers; they do not identify the general horizontal/vertical stalk kernel.

## 2. Theorem 1: the metric prerequisite of horizontal RR (pp.395–397)

Split it into four branches, rather than treating 'the determinant metric' as one opaque gap.

### 2A. Canonical area and admissible curvature

- **P:** the actual scalar Green construction, reciprocity, and positive smooth Cartier coefficient for a supplied positive smooth area. Main now includes `ComplexFibreCartierGreenWeightExistence.complexFibre_exists_positive_smooth_cartierGreenWeight` and `Theorem1OriginalGreenResidueCovariance.originalGreenResidue_actualChart_change` byte-identically to the Faltings inputs.
- **U:** `Theorem1CanonicalBergmanEvaluation.complexFibreOmegaH0Eval_parseval` and its Riesz/interpolation/kernel companions on actual integrated H0. The corrected main bytes are staged; this report does not assert their pending current check passed.
- **M:** identify actual `omegaAdj` evaluation with intrinsic differential coefficients and its metric with `(i/2) integral omega wedge conjugate(eta)`; identify dimension with genus; prove evaluation nonzero at every point for positive genus. These produce the exact smooth positive genus-normalized canonical area. Fixed auxiliary A,H Parseval is insufficient.

### 2B. Original point-fibre metric

Updated at Faltings `40c1aabb` (2026-10-12 13:50 UTC). The other paper branches below retain their individually stated evidence dates.

- **P:** the original Cartier equation and literal identity `G = |t| H`, with H smooth and strictly positive through the pole, are produced. The global Green specialization to the actual fibre norm remains a separate attachment.
- **P:** `GeometricComplexPointFibre` and its section/unit/evaluation companions construct the actual sheaf-pullback point carrier and its genuine local coordinates. The original Cartier frame transitions, restriction laws and common-open comparisons are proved. The pole datum and positive Hermitian core are produced from the original smooth curve, without a supplied local equation or derivative-nonzero premise; their regular-part argument remains explicit.
- **P:** the actual dual-sheaf point fibre is identified with the linear dual of the actual original fibre, preserving literal original-section evaluation. `GeometricComplexPointDualComparisonOfFrame_independent`, `_restrict` and `_overlap` prove independence from both frame and neighbourhood, using an actual constructed common open. The [overlap checkpoint](FALTINGS_ORIGINAL_POINT_DUAL_OVERLAP_2026-10-12.md), commit `b98a21f1`, retains four checks and five ordinary standard-only reports.
- **P:** `cartierCanonicalDualSection` is the original ideal inclusion as a global section of the actual local-Hom sheaf. `cartierCanonicalDualPoint_comparison` identifies its genuine point value with the independently constructed ideal-inclusion functional. `cartierCanonicalDualPoint_coordinates` proves that its coefficient is the literal original Cartier equation evaluated at the original point. The [canonical-section checkpoint](FALTINGS_ORIGINAL_CANONICAL_DUAL_2026-10-12.md), commit `40c1aabb`, retains five checks and six ordinary reports over the exact 35-source project closure.
- **U, next small producer:** package the chart-free point-dual comparison using the proved original Cartier-frame existence and overlap theorem, then prove that the original canonical O(p) section has intrinsic coordinate one off p. The reciprocal positive-weight dual Hermitian core is drafted, with its scalar H still explicit.
- **M:** specialize the ideal/dual cores to the actual global Green function off p and its regular part at p; prove agreement on a neighbourhood through the pole and local positive smooth coefficient laws on the original complex-fibre line. An arbitrary complex point divisor is not assumed to descend from an arithmetic line. A pointwise family alone does not prove an intrinsic smooth Hermitian metric. The ideal frame norm is `|c| / H`; the dual frame norm is `|c_dual| H`, so the actual canonical section must have norm G. No final insertion isometry is used to define the point metric.

### 2C. The original insertion maps and recursive Faltings metric

**Critical-path correction from printed pp.396–397:** Faltings fixes one norm on `lambda(O)` and recursively transports it along the **canonical original** point-insertion maps using the independently defined Green point-fibre norms. He then proves order independence and descent. The Faltings RR proof does **not** first identify this norm with a pre-existing integrated L2 or Quillen norm. Transport along one arbitrary equivalence would omit the essential coherence/descent proof and is not a substitute.

- **P:** `DRR.Divisor.arithmeticInsertion` is the original integral determinant equivalence retaining H1 and torsion. **U in the current recovered acceptance record:** `Theorem1ActualInsertionScalarDefect.arithmeticInsertion_fieldExtension` / `_tmul` are concrete scalar-extension formulas; their exact focused acceptance is not supplied by the 19-source repair receipt.
- **Reusable generic producer, geometric application open:** `DRR.InsertionMaps.FiltrationTwoTerm.canonicalInsertionMap_filtration` proves the actual two-term determinant map equality from four original exact sequences and their two degreewise filtration squares. `twoTermInsertionMap_filtration` derives the degree-one signs; no sign equality is assumed. Existing curve kernel/model-change coherence is narrower than the two-point geometric square.
- First **M** leaf: construct those actual compatible exact-sequence/filtration squares for two point insertions on the original complex curve, and identify the quotient factors with the original point fibres, including the coincident-point jet/residue case. Prove compatibility with the original arithmetic determinant under the relevant base change for horizontal arithmetic divisors.
- Next **M**: combine that map coherence with actual Green reciprocity and the pole-fibre norm to prove adjacent-swap and insertion/cancellation invariance. This makes the recursively defined Faltings norm independent of an ordered divisor presentation. Its descent to isometric line bundles is the separate theta step below.

### 2D. Normalization and descent

- **P:** Green reciprocity gives the original finite repeated-point recurrence.
- **C:** `Theorem1OriginalGreenFrameInsertion.originalGreen_fr_detInsertion_isometry` is proved for chosen scalar determinant frames; it explicitly does not identify them with `arithmeticInsertion`. The newly synchronized `FaltingsTheorem1OriginalGreenInsertionAudit` is supported by main's ELEVENTH checked-subset receipt (exact source SHA256 `c645689c5019f44b90c1d0d1e27911abf2c7594132bd3bfc09592ed1f06628d9`), despite its retained older unrun comment. Its six reported endpoints certify the reciprocity/residue/framed recurrence layer, leaving the original determinant-map and fibre-norm attachments above open.
- **P:** `Theorem1ThetaCurvatureAlgebra.theorem1_theta_curvature_algebra` is among the freshly checked finite-sum identities.
- **M:** actual theta/Abel–Jacobi determinant line comparison, the geometric curvature equality, and presentation independence on original line bundles. Use the actual Chern forms on the original multi-point family and the theta pullback to prove the recursively constructed metric descends to isometric line bundles, with all residue and volume constants fixed. Constant-rescaling compatibility follows from the original curve RR Euler characteristic and the insertion increment. This completes the Faltings metric itself, without adding spectral prerequisites.

#### 2026-10-18 applicability checkpoint: actual 2D geometry remains open

This checkpoint records progress against the existing 2D obligation; it does not
replace the RR-first roadmap. The original argument on printed pp.395–397 retains
both cohomology degrees in `lambda(E) = det H0(E) tensor det H1(E)^(-1)`.
An acyclicity assumption on the auxiliary E is not required by that argument.
The evaluation-matrix and affine coefficient-base-change packets are useful
checked supporting constructions, but they do not establish theta descent and
their auxiliary H1-transfer continuation is paused.

- **P, actual family already constructed:** `OrderedFamily.iteratedKernel` and
  `iteratedKernel_locallyRankOne`, specialized by `orderedCoefficient` and
  `orderedSections`, give the literal line-sheaf family O(E minus the ordered
  graph sum) over the actual complex-curve product, including collisions.
  No new family of line sheaves or product-ideal construction is required here.
- **P, limited one-graph attachment:** [the checked one-graph packet](../verification/faltings-one-graph-20261018/CHECKED.json)
  constructs the actual pushed diagonal insertion cokernel isomorphism with E,
  proves the original quotient-projection square, and pulls this isomorphism to
  the actual point fibre. `oneGraphPointInsertion` then precomposes the existing
  original point-insertion map with that fibre isomorphism, retaining the finite
  H0/H1 seeds. Its tensor formula is this explicit definition. It does not compare
  two independently constructed relative determinant-of-cohomology insertion
  maps. Even a one-graph relative cohomological-determinant/base-change comparison
  is not certified by this packet. See [the exact scope note](FALTINGS_ONE_GRAPH_QUOTIENT_SCOPE_2026-10-18.md).
- **Reusable exact algebra:** `lineInverse`, `lineInverseEvaluation` and the
  existing tensor/inverse coherence operate on actual line sheaves.
  `FiniteHermitian.AcyclicTransport.acyclicTrivialization_basis_independent`
  and `acyclicTrivialization_symm_one` supply canonical acyclic-section algebra
  once the genuine differential and its invertibility are identified.
- **Bounded reuse finding:** Muse's `JacobianReal.Pic` and `abelJacobi` are
  quotients of finite point divisors by principal-divisor data supplied in
  `CurveDivisorData`; the inspected permitted sources do not instantiate this
  data on the original curve or compare that quotient with actual line sheaves.
  `ThetaDivisorReal.riemannTheta` and `thetaDivisor` give a series and its zero
  set, not a descended theta line. Jorgenson's
  `originalJacobiThetaSquaredNorm_add_lattice` gives genuine elliptic scalar
  theta-norm periodicity, not the arbitrary-curve Abel map or Poincare family.
  `Moduli.DetCohomology` takes its Cech family as input and gives a Picard-class
  assignment; it is not an already constructed relative R-pushforward family
  for this product.
- **Fresh cross-branch applicability check (2026-10-18):** Muse's head remained
  `8e9047f83e6c031bdd469a84be60438e2a07f350`, with no commits or file changes
  relative to the earlier inspected pin. The refreshed check read 429 permitted
  sources (the 169-source Muse delta plus the Faltings, Moduli, Curves, Reuse and
  RelativeCanonical owners). Its decisive consumer,
  [`NeronTateReal.toThetaHeightData`](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/8e9047f83e6c031bdd469a84be60438e2a07f350/RequestProject/Faltings/NeronTateReal.lean#L417-L440),
  explicitly takes `hThetaDegree`, the determinant-versus-negative-theta
  identity, and assigns that premise to the output field. The comment identifies
  this as the geometric comparison still to be proved; the declaration does not
  type its arbitrary point x as an actual Abel image. The positive quotient-group
  algebra and Gaussian theta-term estimates remain reusable. The refreshed scope
  found no concrete curve `CurveDivisorData` or `SiegelMatrix` constructor,
  no Poincare family, and no classifying morphism. This is a scoped source result,
  not a claim to have proved absence from every repository file.
  Wentworth's freshly checked head was
  `4b9e348c6bd88198c38ff8967ef8281131123a79`; the targeted review covered 17
  relevant Lean owners and two route/reuse documents.
  [`WentworthConstants_Bosonization.faltings_delta_formula`](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/4b9e348c6bd88198c38ff8967ef8281131123a79/RequestProject/Archimedean/WentworthConstants_Bosonization.lean#L92-L98)
  takes `bosonizationAgIdentity`; its `BosonizationData` supplies the positive
  real `thetaFactor` and `detImOmega`.
  [`WentworthWiring.deltaF_via_wentworth`](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/4b9e348c6bd88198c38ff8967ef8281131123a79/RequestProject/Archimedean/WentworthWiring.lean#L39-L58)
  additionally takes `faltingsBridge`, which the source explicitly restates
  rather than proves. Its genuine sewn-curve parameter geometry, normalization
  ledger and period-limit deductions are reusable, but the inspected consumers
  do not provide the original curve's Picard/Poincare classification or the
  required determinant-to-theta family comparison. Neither audit is a new build
  certification or an exhaustive whole-branch absence claim.
- **M, the actual geometric bridge:** construct a genuine complex Picard/Jacobian
  target with its Poincare line bundle and the holomorphic classifying map for
  the already constructed family. With a chosen base point, the precise
  universal-family comparison uses the rigidification of that family by the
  inverse of its restriction along the base-point section; an unrecorded line
  factor from the parameter base must not be dropped. Then construct the
  actual relative cohomological determinant comparison with the pullback of
  O(-Theta), preserving canonical 1 on the acyclic locus, and prove the Chern
  curvature/descent statement. The inspected current APIs do not supply this
  geometric target or classification. A set-theoretic quotient or a theorem
  taking the desired comparison as a premise would not close this gap.

This is a substantial missing geometric application/construction in the
formalization, not a gap in Faltings's paper. No new conditional theorem or
peripheral proof is counted as completing 2D, and no arithmetic RR completion is
claimed. There is currently no verified next small producer for this actual
geometric bridge in the inspected APIs; proof work stops here rather than
substituting an auxiliary construction.

#### 2026-10-19 checked analytic progress and direct remaining receiver

This dated update supersedes the earlier applicability checkpoint only for the
exact constructions listed here. It preserves the original RR-first order and
does not promote the historical U/C entries elsewhere in this document.

- **P:** the original ordered line family has a constructed base-point
  rigidification and parameter pullback comparisons preserving its specified
  trivialization. This is not a representability theorem, and rigidification
  is not silently treated as determinant-neutral when the Euler characteristic
  is nonzero.
- **P:** integration of the actual unit-corrected holomorphic forms along
  continuous paths is constructed from local primitives, with subdivision
  independence, endpoint-fixed homotopy invariance, concatenation and reversal.
  The entire actual based-loop period image is proved finitely generated,
  real-spanning and a full discrete lattice in the intrinsic-energy continuous
  dual. Its compact Hausdorff quotient has a genuine analytic atlas, and the
  original path-integral Abel map is holomorphic. See the
  [checked analytic Abel inventory](Integration/ACTUAL_ABEL_HOLOMORPHIC_2026-10-18.json).
  Connectedness is explicit. This analytic quotient has not thereby been
  identified as a classifier of degree-zero holomorphic line bundles.
- **P:** the actual real character potentials satisfy the exact loop-period
  normalization, including integer-valued characters. The local identities
  retain the positive frame (1,i), the Wirtinger half, the oriented wedge factor
  2i, and the exponential convention exp(2πi f). See the
  [normalization inventory](Integration/ACTUAL_ABEL_SERRE_NORMALIZATION_2026-10-18.json).
- **P:** the original global oriented Serre pairing is now evaluated on the
  literal smooth representative, using the exact weak quotient and actual
  harmonic range orthogonality. Its explicit partition integral is specialized
  to the constructed glued character form with the genuine inverse unit-frame
  correction and internally constructed canonical metric choices. See the
  [five-type checked global formula](Integration/ACTUAL_ABEL_CHARACTER_SERRE_INTEGRAL_2026-10-19.json).
  This proves a global analytic formula, not an integral lattice identification.

**M, direct original 2D receiver:** construct the actual classifying map for the
degree-(g−1) family O(E−ΣP_i) into a genuine Picard target, together with the
relative cohomological determinant-line isomorphism to the pullback of O(−Theta).
It must retain both H0 and H1, preserve canonical 1 on the acyclic locus, retain
any base-line factor from rigidification, and support the actual Chern-curvature
and metric descent. The current analytic Abel target and these Serre formulas do
not yet provide that family/classification/negative-theta attachment.

A general integral Poincare-duality or self-duality theorem is **not an
independent requirement of the original Theorem1 metric consumer**. Equality
between a character/exponential quotient and this already constructed period
quotient would be a requirement of one proposed identification route, rather
than an extra theorem to insert automatically into the RR-first roadmap. No
broad integral-PD, second-torus, or auxiliary H1-vanishing development is
scheduled by this checkpoint. The current formula packet is complete; the next
proof choice must attach the original family to the Picard/negative-theta
consumer above. Arithmetic Riemann-Roch is still open.

### 2E. Additional comparison required by DRR/Jorgenson, not by the recursive RR construction

- **P:** the actual analytic oriented perfect Serre pairing, independently defined integrated H0/H1 determinant norm, actual full degree-one zeta norm and constant-metric transport already exist. Do not reconstruct a second spectral norm.
- **C:** `Theorem1ActualAnalyticSerreGaga.theorem1_gagaComparisonData_from_actual_analytic_serre` consumes actual dual-H0 identification, algebraic perfect pairing, trace/cup-product naturality and H0 algebraization/rank data. It is one precise route to the original algebraic/analytic determinant comparison; the analytic perfect pairing is already produced.
- **M:** produce the actual comparison and its insertion square, and then compare the independently constructed Faltings and Quillen metrics with their exact universal constants. The original cohomological/holomorphic determinant attachment is relevant to theta descent, but equality to a spectral norm is an additional theorem. Keep it separate from the Faltings-first RR chain.

## 3. Theorem 2 and RR effectiveness (pp.398–400, 406–407)

**C:** `Section3VolumeReverse.sectionUnitBallVolume_lower_of_smoothing` derives the final epsilon–degree estimate from two-scale bounds `-log V(d) <= E(n)d^2+C(n)d` and arbitrarily small E(n).

Bisected **M** leaves: construct V as the actual L2 unit-ball Haar volume in Theorem 1's determinant normalization; prove the Green/theta smoothing estimate; prove the small-energy limit. For the RR corollary, attach the original integral section lattice and the correctly normalized Minkowski convex body. Neither this volume theorem nor effectiveness is required to prove the RR identity itself.

## 4. Theorems 4–5: Hodge/height and canonical positivity (pp.408–410)

Theorem 4 splits into original vertical geometry and original theta-height geometry:

- **M:** the actual component intersection matrix, weighted fibre relation, connected-fibre radical, and the global orthogonal decomposition. Abstract graph/matrix identities alone do not supply these objects.
- **C:** `RRToHodgeReverse.hodge_height_identity_of_rr_theta` / `hodge_index_nonpos_of_rr_theta` require actual RR, the metrized determinant/theta degree identity, quadratic Neron–Tate growth, and height nonnegativity.
- **M:** produce the original Picard/theta metric comparison and canonical height identification, then the stated signature and numerical-triviality quotient.

Theorem 5 splits into: genuine metric section adjunction; Theorem 4; RR effectiveness; and descent from section decompositions after field extension to arbitrary effective divisors. `canonical_section_bound_of_rr_theta` and `CanonicalSquareNonnegativeReverse.canonical_square_nonneg_of_rational_effective_bounds` are **C** numerical consumers. The original section adjunction and effectivity inputs remain **M**.

## 5. Theorems 6–7: Noether and the elliptic formula (pp.411–419)

Theorem 6 has three genuinely separate comparisons:

1. Original global Mumford/determinant line isomorphism with the actual finite boundary. This is the algebraic Mumford stream's reusable target, not a supplied Picard-class equality.
2. Actual node charts and their global multiplicities, identifying the finite correction with node count times log residue cardinality.
3. Exact archimedean norm comparison, identifying its residual term with Faltings's delta invariant under Theorem 1's normalization, including the universal constant.

**P, newly synchronized:** `DRR.Noether.TorsionNodeDeterminant.cotangentNodeCokernelEquiv` identifies the original standard-node cotangent cokernel with the quotient by its actual node equation; the THIRTEENTH receipt verifies its source. Its determinant class is derived from the actual projective presentation. Global sheaf/complex gluing, the generic Mumford-section normalization and arithmetic degree remain to be attached. All three global attachments above remain **M** for the paper endpoint. The retained `NoetherReverse.noether_chiOmega_of_node_comparison` is **C**: it explicitly requires `hIntegral`, `hNorm`, `hChiOmega`, and `hOmegaSquare`. Its current dependency chain is excluded from compilation; it is not scheduled here.

Theorem 7 then splits into **M** original genus-one canonical/discriminant geometry and **M** normalized eta/theta/Green computations, leading to the exact `(2 pi)^12 ||Delta||` archimedean term. Jorgenson and Wentworth can supply proved normalization interfaces once their own actual comparison gates close; a convention-sensitive scalar formula is not enough. No genus-one endpoint is certified by the present files.

## 6. Theorem 8: arithmetic divisor Dirichlet series (pp.419–423)

This is not spectral zeta. Work backwards from convergence and the positive leading-pole limit:

1. **C:** `DivisorZetaGlobalPoleFromPacking.global_positive_divisor_pole_of_uniform_section_packing` derives the global Tannery envelope from shell counts, termwise Epstein control and a class Gaussian. It still requires actual classwise pole limits, exact shell-series partition and the actual class lattice.
2. **P:** freshly checked pieces include actual unit-orbit selection, dyadic partition algebra, Haar packing, Gaussian summability, ideal-class residue, and the correct rescaling convention. `DivisorZetaFullLatticeUnitDivergence.full_lattice_unit_invariant_weight_diverges` prevents replacing the unit quotient by a divergent full section sum.
3. **P:** main's FOURTEENTH receipt now verifies `DivisorZetaGeometricH0UnitOrbit.originalCurveIntegralH0_finite`, `_torsionFree`, and `originalCurveH0UnitOrbitCechEquiv`, putting the action on original HR H0. It also verifies `DivisorZetaGeometricShellCount`'s genuine Haar-ball positivity and dyadic packing substep. **U:** `DivisorZetaActualUnitEpstein.arithmeticUnitOrbit_Epstein_term_of_Green` and `DivisorZetaFixedClassFromUnitOrbits.fixedClass_unitOrbitSeries_summable_of_Green` are retained concrete candidates, not accepted original zeta geometry.
4. First **M** geometric leaf: actual effective Cartier divisors modulo the specified exceptional vertical components correspond exactly to nonzero original sections modulo integral units. Then produce the realified H0 lattice with the exact weighted L2 norm, Green-product comparison, and unit covariance.
5. First **M** analytic pole leaf: the fixed-class *unit-reduced original Green series* has the required positive pole with its exact coefficient. A rank-one number-field ideal class pole does not prove this for general H0 rank. The actual Mellin/tail drafts reduce some analytic substeps; the non-diagonal Fourier-dual/covolume identity and sufficiently sharp original Green comparison still need attachment. Reuse the existing lattice Poisson and official unit-fundamental-domain machinery rather than rebuild them.
6. Remaining **M** global leaf: actual finite-rank arithmetic class quotient, representative decomposition, and uniform Hodge/Jensen coercive estimate. These feed the explicit shell consumer, not an assumed global majorant.

The irreducible-divisor corollary additionally needs original divisor splitting and multiplicative weights. `IrreducibleDivisorPoleReverse` is a checked reduction from positive total pole and negligible reducibles, not a proof of the geometric reducible bound.

## 7. Theorem 9: covering density (pp.423–424)

Split (a) and (b):

- **C:** `DivisorZetaBadImageDensity.theorem9a_fixedClass_of_bad_locus_summable` requires a summable bad-image subseries. First **M**: the actual finite-cover image-degeneration locus is a proper K-star-invariant algebraic subvariety, with its dimension-saving section-lattice estimate. Attach the actual irreducible fixed-class divisors and Theorem 8 pole.
- **P:** `ClosedPointResidueDegree` proves the field-tower degree calculation; `DivisorZetaCoverDensity` proves the strict numerical pole gap (both freshly checked).
- **C:** `DivisorZetaCoverPushforward.theorem9b_fixedResidueDegree_of_divisor_lifts` needs actual lifts/recovery and the intersection projection formula. **U:** `DivisorZetaAllResidueDegrees.theorem9b_all_small_residue_degrees_conditional` removes a finite-index-set assumption, not the geometric lift obligation.
- **M:** original cover divisor/lift construction, exact height projection and Riemann–Hurwitz attachment, then Theorem 8 estimates. These are distinct from the scalar inequality `mu^2 < degree(cover)`.

## Next smallest critical-path proof and reuse

The immediate mathematical leaf is **2B**, the original point-fibre coordinate/transition construction, using the already-built canonical sheaf-pullback unit comparison. It needs no new Green PDE and no large determinant restoration. The next actual coefficient-evaluation equality is the decisive norm-descent gate.

The build repair was bisected to the two imports of `ComplexFibrePrincipalKaehlerBasis`; the complete artifact exists, and the process reached the virtual-memory cap while loading the environment. Narrowing the sole umbrella import in `TwoChartGluing`, with the original mathematical lines preserved, has passed its own source check. The narrow affected-descendant continuation has now passed: 19 source checks across the two captured attempts, ending in the original principal Kähler basis. The exact import-only changes and logs accompany this map. The first point-fibre check localized two numeral-type errors in the actual unit-endomorphism coefficient theorem; its repaired source and the fibre consumers remain unvalidated. These are validation boundaries, separate from the mathematical leaves above. No new broad build is scheduled under the current small-check policy.

Parallel reuse is precise: original algebraic adjunction/Serre/Mumford comparisons support the relevant geometric maps; Wentworth and Jorgenson supply their actual determinant-normalization and delta/Quillen comparisons when proved. Those latter spectral comparisons are additional cross-stream goals, not prerequisites imposed on the recursive Faltings RR construction. None is silently assumed. The original Faltings point-metric, theta descent, global arithmetic geometry, and divisor-series attachments remain owned by this stream.


## 2026-10-19 checked continuation at the original 2D attachment

This dated checkpoint updates the old “next smallest” build status above; it does not replace the RR-first ordering. The current direct construction is the original moving-point divisor attachment needed by 2D. The actual period quotient and holomorphic path-integral Abel map are already constructed, while the geometric Picard-family and negative-theta determinant identification remain open.

The present checked packet constructs the actual diagonal Cartier equation in the original chosen affine tensor chart. Genuine localized-section evaluation proves a jointly analytic multiplier is nonzero on one fixed product disk. Restricting to its actual scheme basic open makes the literal coordinate difference a regular generator of the original diagonal ideal. The corresponding ideal-module frame is constructed, and its original inclusion is exactly that coordinate difference. The same disk maps into this scheme neighborhood. The separate annular logarithm has its near-one branch, central zero and logarithmic parameter derivative with the required negative sign.

Evidence: [exact-source inventory and accepted receipts](Integration/ACTUAL_DIAGONAL_COORDINATE_FRAME_2026-10-19.json), [scope and audits](../verification/faltings-actual-diagonal-coordinate-frame-20261019/README.md). The frame closure contains405 exact source owners; its principal and final audits print34 complete types with standard-only axioms. The preceding annular-log and tensor audits print8 and6 additional complete types. All checks retain ordinary kernel checking and normal serial limits.

The next actual receiver is the inverse/tensor O(q-q0) frame transition, retaining the diagonal-to-point ideal specialization rather than assuming a meromorphic-frame comparison. It must then identify the normalized logarithmic Dolbeault/Serre class with the local Abel primitive by the support-separated Cauchy identity, with the actual transition and orientation fixing the sign. The final degree-(g-1) classifying family, cohomological determinant isomorphism with pulled-back O(-Theta) preserving the acyclic canonical section, and compatible curvature/metric descent are still unproved. Neither this checkpoint nor the existing period construction proves arithmetic Riemann-Roch. Broad integral Poincare duality and auxiliary H1-vanishing remain outside this chosen direct attachment.


### 2026-10-19: actual inverse/tensor transition and normalized logarithm checked

The next direct 2D step above is now checked on the constructed product neighborhood. The original diagonal ideal specializes to the literal point ideal under the actual tensor slice. Its moving pullback dual tensor its reset fixed pullback is the actual local relative O(q-q0) line. The inner frame is constructed from the original Cartier frame. On the genuine complement of both inclusion coefficients, the original inclusion section in the dual and the normalized fixed factor give a canonical outer frame. Its literal inner coordinate is h/h0, and actual scheme-point evaluation gives (z-q)/z.

The final existential theorem constructs the frame, one uniform product disk and all separated annular point lifts. Its normalized principal logarithm c satisfies exp(2*pi*i*c) equal to the actual evaluated transition. The parameter derivative is -(z-q)^(-1)/(2*pi*i), and the central parameter value is zero. No Cartier frame, transition, logarithm branch or lifted point is supplied to that final theorem.

Evidence: [exact-source inventory and receipts](Integration/ACTUAL_DIVISOR_TRANSITION_2026-10-19.json), [scope and full audits](../verification/faltings-actual-divisor-transition-20261019/README.md). The closed context has452 exact source owners; two final audits print87 complete types and standard-only reports. Existing source owners are unchanged. Failed binder diagnostics are excluded from the accepted sources and imports.

The necessary next receiver is the extension of the original canonical outer trivialization over the global curve complement, followed by the supported logarithmic Dolbeault class and its normalized Serre/local Abel equality. The actual Cauchy identity, support separation and derivative-under-integral proof must supply that equality. The degree-(g-1) Picard family, negative-theta determinant-line identification preserving acyclic1, and curvature/metric descent still remain. This local transition milestone does not prove arithmetic Riemann-Roch or global Picard classification.


### 2026-10-19 — supported moving-divisor integral equals the local Abel primitive

Checked `ThetaFamily.movingDivisorSerreIntegral_eq_localAbelPrimitive` in `MovingDivisorSerreAbelPrimitive.lean` in the actual chosen chart. A constructed cutoff is one near the closed half-disk and its literal dbar has compact strict-annular support. Dominated differentiation under the complex parameter integral is proved using that separation. The shifted fundamental Cauchy identity and the retained 2i/(2*pi*i) normalization give the positive original holomorphic-form coefficient; central zero fixes the equality with the actual Abel wedge primitive. The complete audit contains 38 full types and standard-only reports, with seven printed definitions, in the closed 461-source context.

This closes the supported integral calculation. Its identification with the original global moving-divisor Dolbeault class remains to be attached through the inclusion-preserving diagonal-to-point ideal specialization and canonical outer frame on the global complement. The original degree-(g-1) Picard family, negative-theta determinant identification preserving acyclic one, curvature/metric descent and RR conclusion remain open. No integral self-duality project is used by this calculation.


### 2026-10-19: actual global logarithmic class and original Serre coordinate

The accepted 476-source packet constructs a genuine global smooth unit-line form from the compact logarithmic coefficient and proves its original Serre pairing equals the actual local Abel primitive. The single-chart integral formula follows from genuine gluing, original transition covariance, and partition localization; all canonical unit factors and the positive orientation are retained. The packet also constructs the canonical original ideal frame off its closed support and proves the existing closed-ideal comparison preserves the literal inclusion. Its complete audit has 34 public types and standard-only reports.

The remaining one-point attachment is to identify this constructed class with the original global O(q-p), using the inclusion-preserving actual diagonal slice and compatible logarithmic potentials and complement frames. That identification is not assumed or certified here. The original roadmap2D degree-(g-1) Picard family, determinant-to-negative-theta isomorphism preserving acyclic one, and curvature/metric descent are still open; RR remains incomplete. No general integral-PD development or alternative H1-vanishing prerequisite is introduced.


## 2026-10-19: actual logarithmic potentials and section cocycle

The original smooth unit-line sections are now constructed on an actual two-open cover of the complex curve. The inner potential is (rho-1)c, the outer potential is rho*c, and c = log((z-q)/z)/(2*pi*i). Their actual differentials equal the restrictions of the previously constructed global logarithmic form. Their restricted difference is the genuine positive logarithmic section, proved holomorphic in the original sheaf. The support argument does not assume the outer potential is compactly supported in the annulus.

All seven producer owners and their complete audit passed under the unchanged limits. The independent review covers all 46 complete types and standard-only axiom reports, 15 definitions, and the exact 484-source closure preserving the prior 476 entries. Evidence: `verification/faltings-moving-divisor-logarithmic-sections-20261019/`.

The remaining direct attachment is the inclusion-preserving actual diagonal-to-point slice and its comparison with the original global point ideals on the complex fibre, so these analytic transitions are identified with the actual global O(q-p) line. The existing Serre equality then applies to that line class. The degree-(g-1) Picard classifying family, determinant-to-negative-theta isomorphism preserving canonical acyclic one, curvature/metric descent and remaining RR increments are still open. No general integral-Poincare-duality project is part of this checkpoint.


## 2026-10-19: original point-ideal restriction and normalized Spec receiver

The original complex-fibre point ideal is now identified with the actual evaluation-point ideal on the chosen affine chart. The comparison preserves the literal ideal inclusion and the original restriction unit. Original Spec ideal modules are also compared with their ring kernels using the actual Gamma-Spec scalar origin. The generic Spec pullback theorem proves its inclusion square from an explicit algebraic scalar-extension isomorphism and its one-tensor normalization.

The independently reviewed 506-source packet contains four new producers and the full 26-type/26-standard-axiom audit with nine definitions. It preserves the complete preceding 484-source packet and exposes 17 previously accepted exact affine donors. Eight failed source variants remain excluded; their logs and exact preserved-byte qualifications are retained.

The actual diagonal scalar-extension specialization has not yet passed and is not included here. Consequently the original global O(q-p) line still must be identified with the checked logarithmic cocycle through that specialization and its canonical complement frames. The degree-(g-1) Picard family, determinant-to-negative-theta isomorphism preserving canonical acyclic one, curvature descent, and remaining RR increments remain open.


## 2026-10-19: canonical outer frame of the original global divisor line

The line is the literal dual(Iq) tensor Ip on the complex fibre, with orientation O(q-p). On the complement of the two actual point supports, its section is the original moving inclusion as a dual section, tensored with the inverse image of one under the original fixed ideal inclusion. This section is now proved a genuine frame, with the original restriction formula retained. Ideal invertibility and local rank one are derived from the actual smooth curve sections; the final theorem supplies no invertibility or frame premise and allows p=q.

The independently reviewed 511-source packet preserves the previous 506 entries, adds one exact accepted smooth-section donor, and audits all 18 full types/standard-only reports and five definitions. Three failed variants are excluded and preserved in the evidence.

The original diagonal slice specialization and the logarithmic transition/class identification are still separate obligations. The global outer frame does not itself establish the Picard-family or negative-theta determinant attachment, curvature descent, or the remaining RR increments.


## 2026-10-19: normalized diagonal-to-original-global-point ideal comparison checked

This checkpoint supersedes the preceding pending diagonal-slice status. The actual second-parameter specialization of the original diagonal ideal is now constructed with its literal one-tensor inclusion normalization. Its actual sheaf specialization and comparison with the original global point ideal on the complex fibre both preserve the original inclusions, pullback maps and restriction units. No ideal isomorphism or normalization is supplied.

The independently reviewed slice packet 518 and sheaf packet 521 retain distinct acceptance pins. Together they add eight exact producer sources and two audits: 26 plus four complete types and standard-only reports, with two printed sheaf definitions. The existing 511 source owners are unchanged. The unused arbitrary-scalar corollary and all failed/unlaunched/diagnostic Lean candidates remain excluded; their hash and terminal evidence is retained. Evidence: [source inventory and receipts](Integration/ACTUAL_DIAGONAL_SLICE_ORIGINAL_POINT_2026-10-19.json), [scope and full audits](../verification/faltings-diagonal-slice-original-point-20261019/README.md).

The next actual receiver transports the genuine diagonal frame through this comparison and proves the original global divisor-line logarithmic transition on genuine image opens with its canonical outer section. The scalar identity k*h0=h evaluates to (z-q)/z. The existing logarithmic potentials and Serre=Abel theorem then attach the local logarithmic class to the original line. Global Picard classification, the degree-(g-1) family, the determinant-to-negative-theta comparison preserving canonical acyclic one, curvature/metric descent and RR remain open. No integral-PD route is being developed.


## 2026-10-19: original divisor support and coordinate receiver checked

The actual physical outer-open points are now proved to lie in the algebraic complement of the original fixed and moving point supports. This is genuine scheme-point membership, without identifying analytic and Zariski opens. Given original moving and fixed ideal sections s and t on a common scheme open and their two IsFrameOn hypotheses, the actual dual/tensor inner section is a frame. The coordinate k of the original canonical outer section satisfies k*h0=h for the literal fixed and moving inclusion equations. No transition or ratio identity is supplied.

The two inner-frame hypotheses remain explicit inputs. Their construction uniformly from the checked diagonal-to-original-global-point ideal comparison is in progress and is not certified by this receiver. The independently reviewed 525-source packet preserves all 521 prior entries and adds two producers plus two audits, with eight full types, eight standard-only axiom reports and two definitions. No new donor restoration, cache addition or failed source is included. Evidence: [exact-source inventory and receipts](Integration/ACTUAL_ORIGINAL_DIVISOR_SUPPORT_COORDINATE_2026-10-19.json), [scope and audits](../verification/faltings-original-divisor-support-coordinate-20261019/README.md).

The next original 2D step constructs those genuine inner frames on uniform image opens, evaluates the original divisor-line coordinate to (z-q)/z and applies the existing logarithmic potentials and Serre=Abel equality to the actual line class. Global Picard classification, the degree-(g-1) family, the determinant-to-negative-theta isomorphism preserving canonical acyclic one, curvature/metric descent and RR remain open. No integral-PD route is being developed.


## 2026-10-19: original point-ideal frame transport checked

The actual diagonal frame can now be transported along the original slice into the original global point ideal restricted to the constructed slice open. The accepted comparison preserves the literal ideal inclusion. The actual point at parameter zero is the given base point; slice-open membership agrees with membership of the original product point.

This intermediate theorem retains tau and hτ (IsFrameOn tau W). Its coordinate inclusion formula also retains hι, the literal coordinate-difference normalization of the original diagonal inclusion. The transported frame and coefficient equality are proved from these inputs. Uniform original moving/fixed frames and the global logarithmic presentation remain pending: the existence receiver must obtain hτ and hι together from the accepted diagonal frame construction, not assume them at the final endpoint.

The independently reviewed manifest 375215c8 preserves 525 prior sources and adds two producers plus audit17, giving 528 sources. The audit records 17 complete types, 17 standard-only axiom reports and seven definitions/abbreviations. Historical variants and failed attempts are retained only as hash/receipt provenance; unfinished proof sources and compiled artifacts are excluded. Evidence: [source inventory and receipts](Integration/ACTUAL_ORIGINAL_POINT_IDEAL_FRAME_TRANSPORT_2026-10-19.json), [scope and full audit](../verification/faltings-original-point-ideal-frame-20261019/README.md).

The next original 2D receiver constructs the uniform original inner frames, evaluates the actual divisor-line coordinate to (z-q)/z, and uses the existing logarithmic potentials and Serre=Abel equality. Global Picard classification, the degree-(g-1) family, the determinant-to-negative-theta isomorphism preserving canonical acyclic one, curvature/metric descent and RR remain open. No integral-PD route is being developed.


## 2026-10-19: uniform original frames and global logarithmic presentation checked

The uniform original moving and fixed point-ideal frames are now constructed on genuine image opens in the original complex fibre. The original diagonal frame, its IsFrameOn proof and literal coordinate-difference normalization are obtained together on one positive-radius disk. The common-open frames preserve the original ideal inclusions, whose evaluated scalars are z-a and z. These frame and normalization data are constructed by the final existence theorem, rather than retained as its premises.

The actual coordinate of the original canonical outer section in the constructed inner frame of O(q-p) is evaluated at a genuine overlap point with the same original scheme map. It is exactly (z-a)/z and hence the exponential of the checked logarithmic cocycle. For every norm(a) < r/4, including zero, the original global divisor line now has an explicit physical two-open logarithmic presentation: actual inner/outer frames, original scheme-point containments, a global physical cover, logarithmic jump, smooth-potential coboundary and common global Dolbeault differential. The original integrated Serre pairing of that displayed differential is the local Abel primitive. Analytic opens are not identified with Zariski opens.

The independently reviewed 534-source manifest 4d61f72f preserves all 528 prior sources and adds three producers plus three audits. The three complete logs contain 30 full types, 30 standard-only axiom reports and nine printed definitions or structures. No new donor restoration or official-cache addition is made; failed and unlaunched candidates and diagnostics remain excluded, with only compact hash/status provenance. Evidence: [exact-source inventory and receipts](Integration/ACTUAL_ORIGINAL_DIVISOR_LOGARITHMIC_PRESENTATION_2026-10-19.json), [scope and full audits](../verification/faltings-original-divisor-logarithmic-presentation-20261019/README.md).

The next obligation is to use this actual presentation in the global original line-class/Abel attachment and the degree-(g-1) family’s determinant-to-negative-theta comparison, determining only the compatibility or independence required by that consumer. Global Picard classification, the degree-(g-1) family, the determinant-to-negative-theta isomorphism preserving canonical acyclic one, curvature/metric descent and arithmetic Riemann-Roch remain open. No integral-PD route is being developed.


## 2026-10-19: actual analytic realization and smooth gauge/operator checked

The original diagonal-minus-fixed family now has independently defined analytic sheaves of actual fibre-valued sections on the physical product base. The checked construction supplies their realization isomorphism, local analytic scalar trivializations, scalar compatibility and parameter restriction square. The actual diagonal frame and positive radius are constructed from the original curve data. On every inner or outer parameter-slice subopen, the sliced coefficients and their analytic-germ predicates agree with the literal original point-divisor coordinates; original scheme-open memberships are proved from that same frame and radius.

The actual original-family smooth gauge and its inverse are constructed with overlap agreement, local exponential formulas, realization/restriction compatibility and a parameter square. The multipliers are jointly real smooth and holomorphic in the parameter on the stated domains. On both physical cover members, including the full outer domain, the fibrewise local identity dbar(g) - 2*pi*i*alpha*g = exp(2*pi*i*u)*dbar(f) applies to the proved representative g of an actual family section's gauge coordinate. The premises concern the represented coefficient f and its real differentiability at the point; the potential and its derivative are constructed. A joint kernel-sheaf inverse is not asserted.

The independently accepted 606-source manifest 6bc7de9d preserves all 534 published parent records and adds 72 accepted owners. Read-only preflight found 14 of those successor owners already present byte-identically on the branch, so this packet adds only 58 exact source files and replaces none. The 25 successor audits contain 205 complete standard-only type/axiom pairs and 69 definitions or structures; one retained successful joint-regularity audit contributes five further pairs. All 26 published full audit logs are clean. Producer receipts retain 16 harmless lint warnings across seven successor sources, including the five scalar unused-variable warnings and three gauge/dbar tactic warnings. Exact source, receipt, log and warning inventories: [checked analytic realization and gauge evidence](Integration/ACTUAL_ORIGINAL_DIVISOR_SMOOTH_GAUGE_DBAR_2026-10-19.json); [scope and full audits](../verification/faltings-original-divisor-smooth-gauge-dbar-20261019/README.md).

The next attachment should be driven by the actual determinant/cohomology consumer; a joint analytic kernel-sheaf inverse or further sheaf-level compatibility should be pursued only if that consumer requires it. Global original line-to-class/Abel classification, general choice independence, the degree-(g-1) determinant/cohomology family, the determinant-to-negative-theta isomorphism preserving canonical acyclic one, metric/curvature descent and arithmetic Riemann-Roch remain open. Failed, rejected, deferred and pending sources remain excluded. No integral-PD route is developed.

## 2026-10-19: actual ordered-head insertion ShortComplex comparison checked

The original graph ideal is now identified on the whole geometric parameter fibre by the literal pulled ideal-inclusion map, including the on-support affine and off-support cases. The checked ideal-tensor-to-insertion-kernel map and isomorphism preserve the original inclusion. Their tensor-pullback multiplication identity supplies the normalized kernel comparison; the actual supported quotient comparison preserves the original projection. Together these maps form an isomorphism of the original pulled insertion ShortComplex and the point insertion ShortComplex.

For the actual ordered-head family, the coefficient is the original remaining iterated-kernel tail. Smoothness of the genuine curve and the rank-one coefficient provide the ideal/coefficient frames, common cover and exact-map invertibility required by the generic comparison. The final theorem constructs these data internally, and its middle component is literally the identity on the pulled original tail. Repeated points and collision loci are retained. No H0/H1, finiteness or vanishing premise replaces these geometric constructions.

The independently accepted 688-source manifest 9bc1e393 preserves all 606 previously published records. The read-only branch preflight found 44 of its 82 additional accepted owners already present byte-identically; this packet therefore adds only 38 exact Lean files. Its 19 complete successful audit logs contain 114 full standard-only type/axiom pairs, three further supporting API type displays and 63 printed declarations. All audit logs are clean; ten harmless producer warnings across eight successor owners are disclosed. The final audit is bound to its fresh accepted source, exact receipt, saved guard and capture; matching an excluded earlier log is not its acceptance criterion. Evidence: [exact inventory and provenance](Integration/ACTUAL_ORDERED_HEAD_INSERTION_SEQUENCE_2026-10-19.json), [scope and full audits](../verification/faltings-ordered-head-insertion-sequence-20261019/README.md).

This closes the original ordered insertion/ShortComplex comparison only. Subsequent five-term/Sequence45 work, genuine finite-dimensional H0/H1 (finite HR) input, and the cohomological determinant attachment remain outside this acceptance and publication. The remaining end-to-end obligations include the actual insertion cohomology and determinant compatibility, the degree-(g-1) determinant-to-negative-theta isomorphism preserving canonical acyclic one, metric/curvature descent and arithmetic Riemann-Roch. General Picard or line-to-class classification, general choice independence, and a joint analytic kernel-sheaf inverse are optional unless the concrete determinant consumer requires them. Failed, diagnostic, expanded unused and unfinished candidates and all compiled artifacts remain excluded. No integral-PD route is developed.


## 2026-10-19: isolated checked projective finiteness and closed-immersion transport

The exact accepted projective cohomology and closed-immersion transport closure is now published as an isolated [source and evidence capsule](../verification/faltings-projective-cohomology-transport-20261019/README.md). Actual finitely presented projective sheaves over a commutative Noetherian ring have finite cohomology in every degree. The closed-immersion comparison preserves actual Ext-based cohomology, coefficient naturality, the literal HR objects and the specified geometric base-ring scalar maps.

The capsule contains 153 exact checked owners (78 accepted restoration owners and 75 checked inherited dependencies), 153 matching successful producer receipts, and 24 full standalone audits with 570 complete type/standard-only-axiom query pairs and 371,944 log bytes. The final endpoint audit has 37 pairs and 35,355 bytes. Producer evidence discloses six harmless lint warnings across five owners, including the two separately admitted DerivedAdjunction unnecessary-simpa diagnostics; the original strict-false flag remains preserved. All audit logs are clean. No compiled artifacts or failed/unfinished proof-source variants are published.

At the retained base, 141 canonical owners are identical and 12 differ from these accepted sources. Every canonical owner remains untouched; the checked closure uses a separate source/build root. This is publication of already checked results, not a claim of a new isolated replay or a repository-wide build. The separate ambient comparison and pending complex-line/ordered-head consumer proofs are outside this capsule.

Both line H1 determinant factors remain explicit. The actual ordered cohomological determinant attachment, degree-(g-1) determinant-to-negative-theta isomorphism preserving canonical acyclic one, determinant metric/curvature descent and arithmetic Riemann-Roch remain open. No legacy-owner migration, cancellation of H1 factors or end-to-end completion is claimed.

## 2026-10-20: actual complex-line finiteness and geometry-only ordered-head five-term comparison

The [accepted complex-line capsule](../verification/faltings-complex-line-cohomology-20261020/README.md) now proves finite original `HR` over the actual complex scalar for every locally rank-one sheaf on the literal complex fibre, in every degree. The line need not descend from the arithmetic curve. The canonical embedding, finite-presentation input and closed-immersion linear comparison are constructed. Under the stated smooth curve and ordered-parameter geometry, the actual ordered-head five-term square and identity middle transport no longer require tail H0/H1 finite-dimensional seeds. The ordered points may collide, and the original scalar, carriers and row maps remain explicit.

Both the point-kernel and pulled-tail H1 determinant factors remain in the square; only the point-supported quotient H1 vanishes. This closes the stated ordered-head cohomological step. It does not complete the global determinant-to-negative-theta identification with canonical acyclic normalization, determinant metric/curvature descent or arithmetic Riemann–Roch.

The minimal additive payload contains 16 exact accepted source files and a hash-pinned 357-owner mapping that reuses 152 sources from the previous projective capsule and 189 exact canonical sources. All canonical owners, including 13 byte-different counterparts, remain untouched. The original 21f4 DerivedTransport source, receipts and audits remain unchanged; its 55ad successor changes only the explicit local Abelian instance name needed for the coherent insertion context, and that successor plus the two unchanged consumers have their own genuine fresh producer evidence.

Six additional full audits retain 57 complete type/standard-only-axiom pairs and 97,077 log bytes. The combined five-pair/four-print audit actually exited 0 with 22,579 bytes. Its original validator-false capture is preserved alongside the separate fd1bec spec-corrected admission: the printed geometry-only endpoint is a proof-valued def, and no recompile was performed for that correction. The final independently accepted 851 evidence checked 11,420 bindings and retained the old donor and context-specific failure history.

This is publication of checked results with explicit dependency origins, not a new 357-source replay or repository-wide/co-import claim. Historical SOURCE-ONLY comments and pending/false capture flags are retained unchanged and qualified by the later exact producer/audit/acceptance evidence. No compiled artifacts or unfinished proof-source variants are included.


## 2026-10-20: supported-comparison normalization milestone

The checked [supported-comparison capsule](../verification/faltings-supported-comparison-20261020/README.md) publishes five source owners, with 173 exact earlier-source references rather than duplicated infrastructure. Actual separate producers and the 17-declaration complete audit passed; independent full-type, proof-origin and final-tail review is complete.

Closed at this scope: the literal support-square mate for the original graph is invertible; its coefficient restriction normalizes to the original insertion-row comparison; the original cokernel has the genuine pulled-support isomorphism and source/target cancellation transport. Only genuine smoothness and local rank one are premises.

Still open for accepted end-to-end comparison: identification of the canonical PROJECTION-square mate with this transport, then finite-filtration canonical-beta induction and the later determinant/coordinate/relative-cohomology/theta/metric comparisons. No diagnostic-only family or induction result is claimed here. Both ambient H1 factors remain. The published raw capture retains its historical pending flags; the independent review is a separate document, not a newly installed recursive context.
