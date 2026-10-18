# Faltings 1984: every mathematical assertion after Riemann–Roch — atomic register

Working branch: codex/faltings-branch. Source: printed pp.405–424, including every numbered result and presently identified mathematical claim from remarks, proofs and discussions. The PDF page images were checked for p.406, p.408–410 and p.420. Date: 2026-10-11.

**This is a source inventory, NOT a proof-completion declaration.** The inventory is deliberately granular and may need subdivision when an inner computation contains a further independent claim.

Status key: W = conditional source WIP, not typechecked or attached to original geometry; P = partial antecedents/model proof but original geometric result open; M = genuine mathematical proof or producer missing; FLAG = printed assertion requires scrutiny before formalization; PREC = mathematical meaning must be sharpened. None of W/P counts as the full printed geometric theorem.

## Register (74 atomic items)

| ID | Source page | Required mathematical statement | State | Concrete source or missing interface |
|:--|:--|:--|:--|:--|
| R00 | 405–406 | Theorem 3 original arithmetic χ/RR: genuine H⁰,H¹, volume/base-change, 3 insertion cases | **P** | NoetherToRRReverse; original metrics, insertion, divisor decomposition missing |
| R01 | 406 | Naive Arakelov volume defined by logarithmic-norm unit convex body | **M** | Original Haar measure and metric needed |
| R02 | 406 | Naive P¹ O(n∞) fundamental-domain covolume equals printed factorial product | **M** | Derive actual metric/convex body covolume |
| R03 | 406 | Logarithm of that P¹ factorial expression is not quadratic in n | **W** | P1NaiveVolumeRemark: exact 80/81 third multiplicative difference |
| R04 | 406 | Therefore naive volume normalization does not produce quadratic RR law | **P** | Finish R02 and normalizations |
| R05 | 406–407 | Corollary: positive degree and self-intersection imply effective high powers | **M** | Original Theorem 2, Minkowski, RR required |
| R06 | 407 | Jensen reduces log-norm negativity to L¹ bound | **M** | Actual archimedean section space and measure needed |
| R07 | 407 | Minkowski 2^rank convex-volume threshold for a nonzero integral section | **M** | Construct convex set, section lattice, exact volume |
| R08 | 407 | Eventually H¹ generic vanishes and arithmetic H¹ becomes torsion | **P** | Connect classical fibre RR/Serre vanishing to original integral H¹ |
| R09 | 407 | RR gives exp(−n²(L,L)/2+O(n)) determinant-covolume bound | **M** | Actual χ, tensor metric, torsion normalization |
| R10 | 407 | Theorem 2 supplies exp(−εn²) L²-unit ball lower estimate | **M** | Green/theta volume estimate not closed |
| H01 | 407–408 | Existence of a positive-square direction D+tF from positive generic degree | **P** | Geometric full-fibre intersection normalization |
| H02 | 408–409 | Theorem 4(a): component-space intersection nonpositive | **P** | WeightedFibreHodge numerical proof; actual fibre matrix missing |
| H03 | 408–409 | Theorem 4(a): square-zero radical exactly weighted full fibre | **P** | IntersectionMatrixRadical; original connected fibre needed |
| H04 | 408–409 | Theorem 4(b): all distinct place fibre spaces orthogonal, vertical sum nonpositive | **M** | Build original global finite/infinite pairing |
| H05 | 409 | Relative Pic^(g−1) finite-type open contains all E+nD points | **M** | Actual Picard space and multidegree control |
| H06 | 409 | Metrized determinant/theta isometry λ(Rp_*ℒ)≅O(−Θ) | **M** | Construct original theta metric/isometry |
| H07 | 409 | Theta height h(E+nD)=n² NT(D)+O(n) | **M** | Canonical theta height comparison and Jacobian |
| H08 | 408–409 | Theorem 4(c): (D,D)=−2[K:Q] canonical height | **W** | RRToHodgeReverse; original geometric H05–H07 remain |
| H09 | 408–410 | Theorem 4(d): one positive sign, stated negative index | **M** | Height-positive quotient, vertical dimensions, full pairing |
| H10 | 408–410 | Negative semidefinite on any fibre-perpendicular hyperplane | **W** | RRToHodgeReverse split endpoint; actual orthogonal decomposition missing |
| H11 | 407–410 | Numerical-triviality quotient is torsion in Jac(K) | **M** | Actual principal/fibre quotient and height-zero characterization |
| H12 | 408–410 | Finite numerical-triviality quotient from MW torsion finiteness | **M** | Actual MW attachment and H11 |
| C01 | 410 | Vertical-component genus/adjunction and absence of exceptional (−1)-curves | **P** | Actual semistable model and finite Cartier comparison |
| C02 | 410 | Section adjunction (S,S)+(ω,S)=0, including arch metric | **M** | Residue metric and true arithmetic adjunction |
| C03 | 410 | ((2g−2)S−ω)²≤0 for source degree-zero divisor | **W** | Conditional RR/theta Hodge for original S |
| C04 | 410 | Theorem 5(b): canonical lower bound for horizontal sections | **W** | RRToHodgeReverse new canonical_section_bound_of_rr_theta |
| C05 | 410 | Theorem 5(b): vertical and arbitrary effective divisors | **M** | C01–C04 plus section decomposition under field extension |
| C06 | 410 | Theorem 5(a): (ω,ω)≥0 | **W** | CanonicalSquareNonnegativeReverse rational-density proof; actual effectivity/canonical bound open |
| C07 | 411 | Remark: upper bound on ω² by field/genus/bad reduction would imply Mordell | **M** | Formal conditional Szpiro–Parshin implication required |
| N01 | 411 | Classical family Noether 12degλ=κ+δ | **P** | DRR/Mumford infrastructure; original family comparison missing |
| N02 | 411 | Powered determinant line relation and moduli-stack boundary divisors | **M** | Stack descent and original line isomorphism |
| N03 | 412 | Theorem 6 numerical Noether 12χ(ω)=ω²+δfinite+δinfinite | **W** | NoetherReverse; actual Mumford norm/integral bridge missing |
| N04 | 412 | Finite node δv=log(qv)·number of nodes | **P** | DRR.Noether.Boundary; global node gluing missing |
| N05 | 412 | For g>1, abelian moduli compactification adds codim-g set | **M** | Analytic moduli geometry not built |
| N06 | 412 | Analytic line-bundle isomorphism algebraizes up to scalar | **M** | GAGA/Hartogs and multiplier descent |
| N07 | 412–413 | Degree 2^(2g) theta-divisor/characteristic covers and cartesian square | **M** | Original algebraic/analytic stack covers |
| N08 | 413 | Siegel theta, translated norm, and det(Im τ) metric identities | **M** | Convergent series and exact modular factors |
| N09 | 414 | Theta isometry transforms under symplectic group up to μ4 | **M** | Detailed theta multiplier and descent proof |
| N10 | 414 | Determinant–theta norm anomaly exp(δ(X)/8) | **M** | Actual analytic δ and determinant metric |
| N11 | 414–415 | Family RR and λ(ω)^13–λ(ω²) metrized relation | **M** | Actual family RR, not single-surface numerical theorem |
| N12 | 415–416 | Boundary coefficients ci=1 by nodal degeneration | **P** | Local nodes partial; global moduli comparison missing |
| N13 | 415–416 | One-node geometry Y²=Z²=−1, Y·Z=1; generic spin cohomology vanishes | **M** | Semistable degeneration and bidegree cohomology |
| N14 | 416 | Arch Noether defect equals §3 δ up to universal constant | **M** | Original theta/modular norm comparison |
| E01 | 416–417 | Complex elliptic torus uniformization and modular eta/theta definition | **M** | Functions, convergence, equivariance |
| E02 | 416–417 | Discriminant Δ=η^24 normalized weight-12 cusp form | **M** | Modular form construction and uniqueness |
| E03 | 417 | Elliptic lemma (a): exact Green formula | **M** | Original Green normalization, theta products |
| E04 | 417–419 | Elliptic lemma (b): exact dualizing dz norm | **M** | Diagonal Green regularization and adjunction |
| E05 | 417–419 | Elliptic lemma (c): δ=−log||Δ||−8log(2π) | **M** | E03–E04 with constants |
| E06 | 417–418 | Theta special-value cusp-form identities, Fourier eigenbasis/eigenvalues | **M** | Original analytic convergence and computation |
| E07 | 418 | Conditionally convergent Green Fourier series, summation limit log 2 | **M** | Order-of-summation and spectral regularization |
| E08 | 419 | Theorem 7(a): ω²=0 in genus one | **M** | Semistable fibre classification and canonical vertical equivalence |
| E09 | 419 | Theorem 7(b): eta/Δ finite/infinite Noether formula | **M** | Tate discriminant isomorphism with exact metrics |
| Z01 | 419–420 | Zeta setup: positivity and -2 components; assertion r>0⇒g>1 | **FLAG** | The printed genus implication needs repaired hypotheses; see note |
| Z02 | 420 | Original effective Arakelov divisor Dirichlet series modulo -2 curves | **M** | Actual divisors, local finiteness and quotient |
| Z03 | 420 | Finitely generated degree-zero quotient and finite-index representatives | **M** | Original arithmetic class group/MW/vertical quotient |
| Z04 | 420 | Fixed-class divisors parameterized by nonzero integral sections modulo units | **W** | GeometricH0UnitOrbit now proves finite/torsion-free TRUE HR H⁰ from existing flat Čech data and Čech unit-orbit equivalence; CyclicSectionUnitCriterion no longer assumes torsion-free H⁰; original section-zero Cartier divisor/(-2) correspondence still OPEN |
| Z05 | 420–421 | Arch λ coefficient and pairing projection identity | **W** | WeightedUnitBalance derives product-formula unit invariance; ActualUnitEpstein derives full weighted L² Green→Epstein source exponent and orbit-weight well-definedness, with original local Green/L² metric and intersection projection OPEN |
| Z06 | 421 | Fixed-class lattice series convergence at Re(s)>h0/r | **W** | FixedClassFromUnitOrbits + ComplexHalfPlaneFromUnitOrbits now derive complex absolute convergence when Re(s)>h0/r from true O_K unit balancing, Green/Epstein and pinned ZLattice; original geometric Γ and weighted L² metric realization OPEN |
| Z07 | 421 | Fixed-class meromorphic continuation and positive simple pole | **P** | Main already proves general Euclidean-lattice Poisson (`RequestProject/Lattice/Poisson`); pinned Mathlib also proves number-field unit fundamental cones, classwise ideal norm counting and Abelian zeta residues. `DivisorZetaIdealClassResidue` and `IdealClassArithmeticScaling` derive positive classwise *rank-one ideal model* residue for all number fields at s=1/r. Original higher-rank H0 unit-reduced Green divisor series, exceptional Cartier equivalence, exact metric residue and complex meromorphic continuation OPEN |
| Z08 | 421 | Proper K*-stable subvariety lowers abscissa by dimension drop | **M** | Original algebraic bad locus and lattice count |
| Z09 | 421 | Finite-index class choice contributes only bounded perturbations | **W** | FiniteIndexCosetGaussian derives translated/coset Gaussian summability; original Picard finite-index quotient, representatives and weighted counting remain open |
| Z10 | 421–422 | Uniform Gaussian class mass dominates all class contributions | **W** | ClassGaussianSummable, HaarBallPacking, GeometricShellCount and UniformSectionPacking form a mathematical route to uniform mass; source L²/Green/units and actual class-lattice identifications remain OPEN |
| Z11 | 422 | Effective divisor inequality D²+d(D,ω)≥0 | **W** | EffectiveDivisorQuadraticBound; field extension/decomposition open |
| Z12 | 422 | Class expansion retains C²≤0 vertical correction with correct sign | **W** | ReverseDivisorClassExpansion; original pairings open |
| Z13 | 422 | Theorem 8: global convergence domain, positive pole limit | **W** | HaarBallPacking + GeometricShellCount now derive true 5^N count on normed Z-lattices, and DyadicSectionPartition derives exact nonzero-section sigma reindexing; unit-quotient/effective-divisor identification, original Green/Epstein comparison and fixed-class positive residue remain OPEN |
| Z14 | 422–423 | Dirichlet density and reducible-convolution majorant | **W** | DivisorZetaReducibleConvolution: injective chosen splitting, exact degree sigma partition and ENNReal Tonelli majorant; original effective-divisor/-2 quotient and height multiplicativity still to attach |
| Z15 | 422–423 | Corollary: reducible divisors density zero for d≥2g | **W** | ReducibleDivisorPoleGap: source-convolution bound and strict h0 pole gap; actual divisor majorant and lower-degree analytic bounds open |
| Z16 | 423 | Infinitely many irreducibles; flat irreducible series leading pole | **W** | IrreducibleDivisorPoleReverse: positive residue and infinitude derived; source divisor factorization and negligible reducible bound open |
| Z17 | 423 | Degree of cover, residue extension identity d'=μd | **W** | ClosedPointResidueDegree: derives d'=μd from genuine field-tower finrank; residue-field geometry of original cover open |
| Z18 | 423 | Theorem 9(a): bad-image loci in a linear system are proper | **W** | QuadraticBadImageLocus proves a=0 hyperplane for t↦t², degree2; general curve properness and dimension drop remain open |
| Z19 | 423–424 | Theorem 9(b): low-residue-degree lifts density zero for μ<√m | **W** | AllResidueDegrees, InfiniteResiduePartition and SelectedLiftDegrees remove finite cutoff/overlap assumptions; actual cover lifts, height projection, pole input remain |
| Z20 | 424 | Strict critical-exponent inequality from genus/cover assumptions | **W** | DivisorZetaCoverDensity + AllResidueDegrees derive strict gap for every integer 1≤μ, μ²<m; actual Riemann–Hurwitz map required |
| Z21 | 424 | Closing remark contrasting finite-field/number-field behavior | **P** | FiniteFieldSquareCoverContrast proves ≥1/2 of affine finite-field points lift through t↦t²; comparable closed-point/Chebotarev densities and number-field case open |

## The precise p.406 counterexample

Faltings prints for O(n∞) on P¹, over a totally complex K, the naive fundamental-domain volume V_n = ( (n!)^n (n+1) / ((2π)^(n+1) ∏_(i=0)^(n−1)(i!)²) )^([K:Q]/2). Define A_n as the same factorial quotient without (2π)^(n+1). Then A_1=2, A_2=12, A_3=216, A_4=11520 and A_4*A_2³/(A_3³*A_1)=80/81≠1. A quadratic q(n) has vanishing third finite difference, so exp(q(n)) has multiplicative third difference 1. The (2π) factor only subtracts an affine function of n from log V_n; [K:Q]/2>0. Thus log V_n cannot be a quadratic polynomial. P1NaiveVolumeRemark.lean is a source-level Lean implementation of this finite arithmetic/logarithmic obstruction. DERIVATION OF THE NAIVE COVOLUME FORMULA ITSELF IS STILL OPEN.

## Important source check: printed p.420 genus implication

After requiring positivity of L against effective divisors and listing L-orthogonal (-2)-components, the paper says that r=deg L>0 implies g>1 and allows choosing omega_X for L. As a deduction from the displayed conditions alone this appears unjustified. In genus 0, P¹ over Z with a positively shifted arithmetically ample O(1) has deg L=1, positive intersections with all nonzero horizontal/vertical effective prime divisors, and no L-orthogonal exceptional components. Genus-one semistable arithmetic curves also admit positive-degree arithmetically ample metrized bundles. Reinspect the global genus convention and source quantifiers before accepting this as an error; if needed require g>1 explicitly for using L=omega_X. Do not encode the printed implication as an axiom. Also strict positivity must exclude D=0.

## Non-circular acceptance contract

1. Each line requires a numbered Lean declaration whose conclusion states the exact assertion, with genuinely earlier geometric assumptions individually identified; not an axiom or renamed target.
2. For §5, the height-isometry and positive-definite MW height must be built on the original arithmetic surface. The numerical vertical matrix is not the geometric Theorem 4.
3. For the effectivity corollary, instantiate the original Theorem 2 L²-volume, H¹-torsion, and Minkowski body. Do not replace the printed quantitative claim with generic ampleness.
4. For §6–§7, all modular isometries, constants, Fourier summation order and boundary coefficients need separately checked proofs; a metric ledger is not a source theorem.
5. For §8, prove actual divisor/unit quotient, fixed-class positivity, uniform class summation, and every cover projection. Do not assume a uniform Gaussian majorant as though it followed from mere negative definiteness.
6. Keep conditional Noether→RR backwards reasoning separate from its potentially circular forward dependencies (the original Noether proof invokes a family RR input).
7. Run exact-file lake env lean under pinned toolchain with <=280s per job, followed by named #print axioms audits, before tagging a module as accepted. Do not add WIP imports to the root and do not merge before verification.

## Current changes in this audit

- P1NaiveVolumeRemark.lean: arithmetic/log nonquadraticity of Faltings p.406, WIP source.
- CanonicalSquareNonnegativeReverse.lean: proof of p.410 rational-perturbation step yielding omega-square nonnegative, conditional on actual RR-effectivity plus Theorem 5(b) geometric positivity, WIP source.
- RRToHodgeReverse.lean: conditional theorem 4(c), whole-fibre split and p.410 canonical-section bound from RR/theta/adjunction, WIP source.
- No claim that every assertion in this register has a formal conditional proof. The large majority have not.

## Reverse wave p.424 → p.422 (2026-10-11, live)

The register is still 74 ORIGINAL-PAPER assertions. W means a **WIP conditional Lean proof of one aspect**, not the completion or Lean verification of the original geometric assertion. No row in this wave is asserted unconditionally complete.

- Z21: A concrete finite-field rational-point counting contrast is supplied; the full *closed-point Dirichlet density* comparison and number-field Chebotarev are not proved. Do not confuse F_{q^n}-point proportions with prime/divisor Dirichlet density.
- Z20: The strict exponent gap was already in CoverDensity; the new all-degree index set makes its finite completeness proof source-exact rather than an assumption.
- Z19: Proved a finite weighted partition and constructed a sigma reindexing of infinite nonnegative series. CRUCIAL FIX: some base divisors admit multiple cover lifts of different residue degrees. SelectedLiftDegrees chooses ONE witness for each exceptional divisor before partitioning, so no double-counting. The finite-morphism lift/recovery/projection and actual real-series convergence remain genuinely geometric/analytic obligations.
- Z18: Concrete quadratic cover t↦t²: the two-point collision in a monic quadratic T²+aT+b occurs exactly when a=0 (char≠2). This establishes the properness mechanism for ONE 2-dimensional linear system, not all higher genus.
- Z17: The residue degree multiplication d'=μd is the original field tower finrank identity once κ(E) and κ(E') are supplied by the geometric map.
- Z16: A positive irreducible pole follows analytically from the total Theorem 8 residue, a finite nonzero vertical factor, and negligible reducibles; a positive exponential-series residue forces an INFINITE irreducible index set. The original divisor factorization still needs a producer.
- Z15: The Clifford/Serre low-degree bound plus high-degree RR gives h0(j)≤d−g for every proper degree 0<j<d when d≥2g, hence a strict 1/r pole gap; a finite convolution of locally bounded smaller-degree series has zero relative density. Original degree-j divisor estimates and the actual reducible-convolution majorization remain open.

New files: `DivisorZetaAllResidueDegrees.lean`, `DivisorZetaInfiniteResiduePartition.lean`, `DivisorZetaSelectedLiftDegrees.lean`, `QuadraticBadImageLocus.lean`, `ClosedPointResidueDegree.lean`, `FiniteFieldSquareCoverContrast.lean`, `IrreducibleDivisorPoleReverse.lean`, `ReducibleDivisorPoleGap.lean`. A focused verification entry point is `RequestProject/Verification/FaltingsReverseWaveP424Audit.lean`. **No compiler has been run**; do not treat source-only WIP text as kernel-accepted proofs.

### New Z14 producer (post-audit update)

`DivisorZetaReducibleConvolution.lean` does not assume the source convolution majorant. It chooses one positive ordered decomposition of every reducible degree-d divisor, proves that choice injective into the positive degree-d pairs by summing A+B, reindexes those pairs by each exact integer degree 1≤j<d, and applies ENNReal Tonelli to derive the full degree convolution bound. The assumption that a divisor is *reducible* is precisely the existence of such an effective split; no conclusion about the Dirichlet density is assumed. Still open: instantiate the actual semistable arithmetic divisor monoid modulo the exceptional (-2) components, its degree and exact multiplicative weights, then pass from ENNReal bounds to the real analytic series at the source abscissa. No Lean compile or kernel audit has run.

## Reverse wave continuation: Z13 → Z09, 2026-10-11

Worked BACKWARDS without duplicating the existing Z12/Z11 original-fibre
bilinear composite (ReverseNoetherToOriginalFibreGaussian already exists).

- **Z13/Z10**: `DivisorZetaUniformSectionPacking` derives an explicit
  `(s−σ)ζ_E(s)≤C exp(−a‖E‖²)` after a genuine finite-shell packing count
  and per-section Green/Epstein bound, using the existing dyadic pole factor.
  `DivisorZetaGlobalPoleFromPacking` constructs `hUniform` and residue
  domination before calling the existing Tannery theorem. **Neither
  `hUniform` nor `hResidueLe` is now a premise of the composed endpoint.**
  But the actual original-scheme identification, the volume-packing bound
  and the fixed-class residue are still open.
- **Gaussian class sum**: `DivisorZetaClassGaussianSummable` derives
  Gaussian lattice summability using pinned Mathlib's
  `ZLattice.summable_norm_rpow`; it proves the explicit elementary
  Gaussian-versus-inverse-even-power comparison, treating the zero vector
  as a finite exception. The original Mordell-Weil/class lattice
  identification is not yet produced.
- **Section separation**: `DivisorZetaJensenLatticeSeparation` derives a
  lower distance bound for any two different lattice sections by applying
  the Hodge/Jensen bound to their *difference*. This is a genuine
  prerequisite to the class-independent `5^N` volume-packing estimate.
- **Z09**: `DivisorZetaFiniteIndexCosetGaussian` proves shifted-lattice
  Gaussian domination via `‖z‖²≤2‖z−x‖²+2‖x‖²`, then summability for
  arbitrary lattice translations and finite families of cosets, rather
  than merely asserting Faltings's "harmless bounded terms". Identifying
  the Picard class finite-index quotient and correct weights is OPEN.
- **Verification**: `RequestProject/Verification/FaltingsZ13UniformPackingAudit.lean`
  contains focused `#print axioms` requests. All new declarations are
  SOURCE WIP, uncompiled, not accepted into the Faltings root. Pinned
  `lake`/`lean` are unavailable in this runtime and no CI was triggered.

The original 74 mathematical assertions have NOT all been proved:
this wave changes evidence status for Z09, not the total obligation count.

## Latest continuation: Z13 Haar packing and dyadic integral-section partition

Two genuinely independent source-level prerequisites, previously
counted as assumptions at Z13, now have conditional Lean proofs
on the honest lattice/measure types:

1. `DivisorZetaHaarBallPacking`: disjoint finite Haar-ball measure
   gives the dimension-only shell count `#S≤5^N·2^(jN)`;
   the module also derives the bound uniformly for individual
   section-space dimensions `N_c≤N`.
2. `DivisorZetaGeometricShellCount`: the earlier Hodge/Jensen
   shortest-vector inequality supplies pairwise separation on
   the actual Z-submodule; genuine nonzero Haar unit-ball mass
   is derived from the measure typeclass.
3. `DivisorZetaDyadicSectionPartition`: Mathlib Archimedean
   powers produce a unique dyadic index for every nonzero
   integral section, an exact sigma equivalence, and a
   nonnegative infinite tsum partition (no summability premise).

**Original Theorem 8 remains OPEN**: the original divisor series
identifies sections only up to K-units, and modulo orthogonal
(-2)-components, so transferring these results to one
representative per divisor, proving finite shell sets and
its fixed-class positive pole is still indispensable.
These three source modules and the updated
`FaltingsZ13UniformPackingAudit.lean` are UNCOMPILED WIP,
not accepted mathematical proof certificates.
The register remains 74 items, with Z13/Z10 still W.

## Latest reverse wave: actual integral-unit quotient, p.420–421

The reverse frontier was Z13's unproved transfer from balanced section
shells to the original unit-quotiented arithmetic divisor series.
The existing `DivisorZetaDirichletUnitRadius` already produced a
genuine unit on Mathlib's reduced logSpace; the NEW code restores
the omitted distinguished infinite place using the original weighted
number-field product formula, with true multiplicities 1 and 2.

- `DivisorZetaWeightedUnitBalance`: derives all-place log balancing
  for a real array from a genuinely constructed O_K unit, plus
  weighted-mass invariance and `[K:Q]=∑_w mult(w)`.
- `DivisorZetaUnitOrbitSectionSeries`: actual O_K units act
  invertibly on nonzero integral sections; construct
  `MulAction.orbitRel.Quotient`, injective `Quotient.out`
  representatives, and derived orbit-series-to-lattice summability.
- `DivisorZetaBalancedUnitOrbits`: choose one Dirichlet-balanced
  representative per genuine unit orbit and show injectivity,
  all-place norm bound, mass invariance and series inequality.
- `DivisorZetaActualUnitEpstein`: supply actual weighted L²
  norm S from log norms and source Green bound, then derive
  `S≤k·exp(2*(λ/k+dB+C_K))` and the exact
  `exp(-srλ)≤exp(srk(dB+C_K))*(S/k)^(-srk/2)` without
  an arbitrary hNormUpper or hUnitBalanced input. It also
  derives genuine quotient-height invariance from local scaling.
- Focused non-running checker:
  `RequestProject/Verification/FaltingsZ04UnitOrbitAudit.lean`.
  Report: `docs/FALTINGS_1984_REVERSE_Z04_UNIT_ORBIT_GREEN_EPSTEIN_2026-10-11.md`.

**Not yet discharged on the original source:** actual integral H⁰ module and
original K-unit action, complete original metric/Green covariance,
divisor-vs-unit-orbit equivalence including perpendicular (-2)-curves,
the fixed-class positive simple pole Z07, and Lean typechecks. As
always: SOURCE-WIP only; no root import, CI, or main merge.

### Reverse Z06 follow-through: actual O_K-unit fixed-class convergence

`DivisorZetaFixedClassFromUnitOrbits.lean` now combines, rather
than restates, the EXISTING and independently contributed proofs:
(1) `DirichletUnitRadius` plus `WeightedUnitBalance` constructs an
actual balanced integral K-unit; (2) `UnitOrbitSectionSeries` and
`BalancedUnitOrbits` construct a genuine injective orbit
representative; (3) `ActualUnitEpstein` derives the exact individual
source Green/Epstein bound without `hUnitBalanced`, `hNormUpper`,
or abstract `hEpstein` inputs; (4) the earlier
`fixedClassSectionLattice_summable` uses Mathlib's discrete lattice
inverse-power summability with original exponent
`-s·r·[K:Q]`; (5) injection comparison and summable domination
produce the right-half-plane fixed-class unit-orbit series convergence
for real `s > h0/r`.

The final endpoint also requires local covariance of the ORIGINAL
Green metric under K-units and DERIVES well-definedness of the
arithmetic height on orbits. Its remaining geometric hypotheses are
the original integral section lattice, exact real archimedean
L² norm identity and the original Green inequality/covariance;
it does NOT assume zeta convergence. Original exceptional (-2)
divisor representatives remain a separate source bridge.

**Z07 STILL MISSING.** Neither convergence to the right nor
two-sided comparison with an Epstein lattice series entails
meromorphic continuation or a simple pole. The pinned Mathlib has
one-dimensional Gaussian Poisson summation and Riemann zeta residue,
but does not supply the general number-field unit-quotient
Epstein/adelic Poisson + positive residue theorem directly. That
producer needs separate lattice/adelic theta transformation and
Mellin continuation, compatible with Dirichlet units and original
metrics. Do not silently use `hClassLimit` as if it were now derived.

All five new mathematical modules and
`RequestProject/Verification/FaltingsZ04UnitOrbitAudit.lean`
remain UNTYPECHECKED WIP. No merge, root import or new CI job.

### Complex half-plane and rank-one pole test (additional reverse iteration)

- `DivisorZetaComplexHalfPlaneFromUnitOrbits.lean` proves
  `‖Complex.exp(-(s:ℂ)*(r*λ:ℝ))‖=Real.exp(-(s.re*r)*λ)`
  pointwise. `Summable.of_norm` and the previously DERIVED real
  unit-orbit theorem supply complex absolute convergence for
  `Re(s)>h0/r`. This does NOT prove any meromorphic extension;
  it only corrects the older REAL-only Z06 statement.
- `DivisorZetaRankOnePoleTest.lean` is an isolated **special-case**
  of the genuine Z07 positive-pole requirement: the normed rank-one
  lattice model `Σ_{n≥1} n^{-sr}` has a simple right-hand pole at
  `s=1/r` with positive residue `1/r`. This is derived by
  a proper right-neighborhood change of variables from pinned
  `tendsto_sub_mul_tsum_nat_rpow` of Riemann zeta, not by assuming
  positivity of the fixed-class pole. It does NOT identify the
  original semistable arithmetic curve's sections, units, and
  Green metric with this rank-one model; the general Z07
  meromorphic assertion remains unproved.
- Focused checker `FaltingsZ04UnitOrbitAudit.lean` was extended.
  New source files are NO-SORRY WIP, untypechecked and unmerged.

The register remains 74 paper assertions; Z07 is classified
PARTIAL, not completely proved.

### Latest Z04 reverse continuation: original H0/Cech and cyclic section orbits

`DivisorZetaGeometricH0UnitOrbit.lean` replaces the arbitrary section
module in the unit-orbit discussion by the ALREADY CONSTRUCTED actual
scheme-theoretic `HR (baseHom C.f) L 0` for a
`ProjectiveFlatRelativeCurve K`. From the actual
`commonCechTruncationH0 C L` linear equivalence it derives an
equivalence of nonzero section unit-orbit quotients and, by
`ℝ≥0∞` reindexing, exact equality of arbitrary nonnegative
orbit series across the original sheaf H0 and Cech H0.

`DivisorZetaCyclicSectionUnitCriterion.lean` invokes Mathlib's pinned
torsion-free `Submodule.span_singleton_eq_span_singleton` to derive,
not assume, that actual O_K unit-orbits of nonzero sections
correspond exactly to nonzero CYCLIC O_K-submodules. It
instantiates on original arithmetic-curve H0 under an explicit
torsion-freeness premise. This cyclic-submodule theorem is
NOT the same as equality of effective Cartier zero divisors;
the full source p.420 divisor quotient and exceptional (-2)
vertical corrections remain independent original geometry.

The new focused verification entrypoint is
`RequestProject/Verification/FaltingsZ04GeometricH0OrbitAudit.lean`.
The source-level mathematical handoff is
`docs/FALTINGS_1984_REVERSE_H0_UNIT_ORBIT_2026-10-11.md`.
Neither these sources nor the simultaneous Z07 Poisson/Mellin work
has been pinned-Lean typechecked in this iteration. They remain WIP.

### Z07 reverse wave: theta/Mellin and unit-orbit normalization

The newest shared source modules, all **uncompiled WIP**, are
`DivisorZetaDiagonalThetaPoisson` (all-rank diagonal
Jacobi/Poisson from pinned Mathlib),
`DivisorZetaRankTwoThetaFubini` (exact true Z² Gaussian
sum/product by nonnegative Tonelli),
`DivisorZetaMellinPoleCoefficient` (correct
2π^(N/2)/(cΓ(N/2)) residue from explicit Mellin expansion
and regular tail, with Gamma continuity now DERIVED),
`DivisorZetaMellinRescaledPole` (correct 1/(r[K:Q])
factor), and `DivisorZetaResidueFromSummableGreenError`
(genuine whole-series bounded-error consequence of
individual-orbit summable discrepancies, NOT a consequence
of one-sided Green<=Epstein bounds).

The concurrent shared-branch `DivisorZetaMellinToGreenReverse`
has been synchronized with the new hFactor-free Mellin source.
The same shared branch now contains real original
(H^0)/Čech unit-orbit and cyclic-submodule equivalences;
they do NOT yet identify original Cartier zero divisors
or their Green metrics.

**Necessary finite/infinite unit distinction:** New
`DivisorZetaNumberFieldUnitDivergence` uses the
actual Dirichlet unit rank theorem and product formula:
when K has POSITIVE unit rank, the UNQUOTIENTED
unit-invariant Green section series is infinite.
It is therefore invalid to use the ordinary full-lattice
Epstein pole as though it were the original unit-quotient
Green pole. `DivisorZetaFiniteUnitOrbitFactor`
constructs an exact orbit×finite-group bijection and
derives the factor 1/#units for the finite-unit case.

**This does not close original Z07.** The original
general-rank reduced unit theta/Mellin continuation,
covolume/residue and sufficiently sharp Green transfer
remain substantive mathematics. Source report:
`docs/FALTINGS_1984_REVERSE_Z07_THETA_MELLIN_2026-10-11.md`.
Focused typecheck/axiom probe:
`RequestProject/Verification/FaltingsZ07ThetaMellinAudit.lean`.

### Z04 improvement: geometric H⁰ torsion-freeness discharged at source level

Previously the true sheaf H⁰ → cyclic submodule orbit equivalence required an explicit `[Module.IsTorsionFree (𝓞 K) ...]` assumption. This reverse iteration makes that torsion-freeness an OUTPUT: `originalCurveIntegralH0_torsionFree C L hL` reuses the exact Čech flatness and finite affine atlas producer already embedded in `SerreLambda.CommonCechFiniteModel.exists_commonCechFiniteModel`. The companion `originalCurveIntegralH0_finite` reuses original H⁰ finiteness. The refined `originalCurveH0UnitOrbitsEquivCyclicSubmodules C L hL` therefore requires only the genuine original projective-flat arithmetic-curve and locally rank-one sheaf assumptions. No conclusion about divisor-zero schemes or effective divisor classes follows from cyclic spans alone. Both the original geometry and compiler certification remain open.

### Reverse Z07 actual lattice theta/Mellin integration (latest wave)

The branch now contains five additional SOURCE-LEVEL WIP modules:

1. `DivisorZetaActualLatticeMellin.lean`: pinned Mathlib's `hasSum_mellin_pi_mul` applied to the nonzero vectors of a real discrete Z-lattice, with actual Gaussian and inverse-power summability; derive the Mellin–Dirichlet identity for `Re(z)>rank(L)/2`, rather than assume hMellin.
2. `DivisorZetaLatticeThetaTail.lean`: deduce a positive shortest-vector bound directly from the discrete lattice topology and derive exponential large-t theta decay via termwise monotonicity and summable comparison; no hTail premise.
3. `DivisorZetaThetaMellinEntireTail.lean`: large-t cutoff vanishes near 0 and is exponentially decaying at infinity; pinned Mathlib Mellin differentiability gives entire holomorphic tail conditional only on local integrability.
4. `DivisorZetaThetaTailContinuity.lean`: pinned continuousOn_tsum and dominated convergence on every half-line t≥a>0 derive continuity on t>0, cutoff local integrability, and thus an ENTIRE large-t Mellin tail WITHOUT a local-integrability assumption.
5. `DivisorZetaActualEpsteinRegularTail.lean`: define the actual two-theta Mellin regular part with primal and putative Fourier-dual discrete lattices. The entire tails yield a FINITE limit at critical N>0; the conditional Epstein right-hand pole then only requires the true small-t theta inversion/Mellin splitting identity, not independent hRegular/hTail/hFactor parameters.

The original fixed-class Z07 is STILL PARTIAL. A real full-lattice right-hand Epstein residue is not the original unit-quotiented Green divisor zeta pole. For positive number-field unit rank, the unquotiented unit-invariant Green sum DIVERGES. Need the original Cartier divisor/actual H⁰ unit orbit equivalence, unit-reduced non-diagonal/adelic theta transform, exact positive quotient residue, sharp Green transfer, and complex meromorphic continuation. Kernel certification is likewise missing. The focused, UNEXECUTED audit is `RequestProject/Verification/FaltingsZ07ActualThetaMellinAudit.lean`, and the handoff is `docs/FALTINGS_1984_REVERSE_Z07_ACTUAL_LATTICE_THETA_MELLIN_2026-10-11.md`.

### Z07 latest reverse sweep: reuse solved main theorem; classwise unit-reduced rank-one residue

The earlier suggestion to reprove general Euclidean-lattice Poisson was DUPLICATIVE. `RequestProject/Lattice/Poisson.lean` is present in BOTH `main` and `codex/faltings-branch`, and `ArithCoh.tsum_eq_tsum_fourier` is the general full-lattice Fourier/covolume theorem, not a graph special case. Do not reprove it.

Pinned Mathlib also already proves `NumberField.mixedEmbedding.fundamentalCone` (unit reduction modulo torsion), `fundamentalCone.idealSetEquivNorm` (principal ideal/norm-fibre cardinal equivalence), `fundamentalCone.volume_normLeOne` (regulator/torsion cone volume), and `NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop` (LINEAR asymptotic ideal counts in EVERY class C of EVERY number field).

New SOURCE WIP `DivisorZetaIdealClassResidue.lean` constructs exact ideal-class Dirichlet coefficients, proves their cumulative count equals that genuine classwise ideal counting function, and applies the pinned nonnegative-coefficient LSeries theorem to derive the positive per-class residue `A_K=2^r1*(2π)^r2*regulator/(torsionOrder*sqrt|discr|)` at t=1. `DivisorZetaIdealClassArithmeticScaling.lean` then derives the correct source degree r>0 right-hand pole at s=1/r, residue A_K/r, for the SAME genuine ideal-class model, rather than claiming it for arbitrary higher-rank H0 Green weights.

This is **substantive partial Z07 progress, NOT closure of the original theorem**: Faltings's original fixed-class zeta has higher-rank projective `𝓞_K` global sections, its original archimedean Green/L² metric, arithmetic Cartier zero divisors modulo exceptional (-2)-components and scalar infinite K-units. The mathlib unit/ideal class proof does not identify these with ideal class counting in general. Crucial open path is original H0 metric/coefficient realization and **unit-reduced** high-rank theta/Poisson using the ALREADY PROVED main theorem, followed by residue-preserving Green comparison and meromorphic continuation.

Focused source-only audit `RequestProject/Verification/FaltingsZ07IdealClassResidueAudit.lean`. Report `docs/FALTINGS_1984_Z07_REUSE_MAIN_POISSON_AND_IDEAL_CLASS_2026-10-11.md`. No Lean compilation, kernel verification, main merge or GitHub Actions. Preserve full register count 74; Z07 stays P.
