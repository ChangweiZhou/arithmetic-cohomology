# Faltings 1984: Riemann–Roch-first dependency map

Source: Gerd Faltings, [*Calculus on arithmetic surfaces*](https://doi.org/10.2307/2007043), Annals of Mathematics 119 (1984), 387–424. PDF SHA256 `1b6637e294c1d7de109f1c6180d138e295c66f6768ffd194d5aeac21113623a5`. Printed page p corresponds to PDF page p−385 (one-based; the PDF includes a cover). Formulas below were checked against page images where OCR was ambiguous. This is a source-read plan, not a claim that the listed results are formalized.

## First endpoint: Theorem 3

**Theorem 3, p.405; proof pp.405–406:** for an admissible hermitian line bundle L on the regular arithmetic model,

χ(L) = ½⟨L,L−ω_X⟩ + χ(O_X).

Here χ(L)=χ(H⁰(X,L))−χ(H¹(X,L)), with the actual covolume/torsion Euler characteristic and the rank-times-base-covolume correction defined on pp.404–405. It is not the ordinary vector-space Euler characteristic or a formal determinant identity alone.

The proof is an induction on an Arakelov divisor representing L. The three changes are:

1. An infinite fibre: the determinant metric scaling rule and ordinary curve Riemann–Roch give the same change on both sides.
2. A vertical irreducible component C: the cohomology exact sequence, finite-field curve Riemann–Roch, and adjunction give χ(D+C)−χ(D)=½⟨C,2D+C−ω_X⟩.
3. A horizontal section s(B), after the stated base-extension reduction: Theorem 1(iii) makes the actual determinant exact sequence volume-exact; residue adjunction identifies the quotient norm, and rank-one arithmetic χ equals degree. This gives the same increment.

Thus the indispensable missing archimedean interface is **Theorem 1(iii), the genuine point-modification determinant isometry**, not another scalar Green regularity corollary. The current scalar closure has no such theorem. The retained integrated determinant producers construct actual L²/spectral determinant norms and constant-metric scaling, but do not construct the point-modification metric compatibility. Their own descriptions explicitly delimit this; they cannot be substituted for Theorem 1(iii).

### Accepted original producers and the first remaining bridges

The algebraic determinant insertion is already constructed; it must be reused rather than reconstructed. `RequestProject/DRR/Divisor/CurveInsertionMaps.lean` defines `ArithCoh.DRR.Divisor.arithmeticInsertion` on the original independent `arithmeticLambdaLine`. For an LCI projective flat arithmetic curve, a relative effective Cartier divisor E, and an original locally rank-one module N, its direction is

λ(N(−E)) ⊗ det H⁰(E,N|E) → λ(N).

It is an actual integral linear equivalence retaining H¹ and torsion. `curveInsertionToModel_targetChange` proves target-model coherence. The ample-twisting agreement in `CurvePositiveInsertionAgreement` produces its H¹ vanishing rather than assuming it. Neither theorem gives an archimedean norm identity. In addition, a relative effective Cartier divisor does not supply the separate vertical-component step of Theorem 3.

`ComplexFibreIntegratedDeterminantMetrizedLine` constructs the actual determinant of analytic H⁰ and intrinsic analytic sheaf/Dolbeault H¹ with its L² and spectral norms. Its degree-one spectral defect formula is accepted. However, the present closure has no proved equivalence from the complexification of the original arithmetic λ to this analytic determinant intertwining the original insertion. The original algebraic-to-analytic H¹ comparison is constructed, but its bijectivity still requires geometric algebraic Serre trace/naturality and dual-H⁰ algebraization. `GagaSerreDualityBridge` exposes these as `SerreGagaPairingData`; no produced geometric instance has been identified. This must remain an explicit gate.

The next narrowly targeted implementation is the **original arithmetic determinant/insertion base-change comparison**: identify the complexified integral determinant map with the independently defined insertion on the actual base-changed finite-projective complex, with a proved commuting square. Existing generic base-change and normalized finite-model comparisons are to be reused. This only closes an algebraic prerequisite; algebraic-to-analytic GAGA and Theorem 1's metric construction remain separate obligations.

For the metric itself, follow the paper's direct construction on pp.395–397: use actual Green divisor metrics and reciprocity to construct the point-insertion norm, prove independence of point order, then use the determinant/theta comparison to descend from divisors to admissibly metrized line bundles. The Quillen remark on p.398 is an alternative and is not being added as a prerequisite for the direct RR proof. No isometry or comparison-bijectivity assumption will be packaged as though it were its producer.

The actual horizontal, vertical, and infinite-place Euler-characteristic increments then feed the RR induction. `Faltings/RRVariation` supplies only the quadratic intersection algebra, `Faltings/GreenInsertion` supplies finite combinatorics from a supplied symmetric kernel, and `M5GagaRR` supplies a theorem from explicit RR/Serre dimension premises. None is counted as Theorem 3.

## Exact numbered result map

Status at `e20e777d` (2026-10-11): every numbered major theorem below remains open as an actual original-geometric theorem. Accepted prerequisites do not count as completed endpoints. The work order is Theorem 1 → Theorem 3 first, then the additional Theorem 2 input for effectiveness, Theorems 4–5, Noether/Theorems 6–7, and the divisor-series Theorems 8–9. Some prerequisites can proceed in parallel, but only when attached to a named step below.

- **Theorem 1, p.395; proof pp.395–397.** Existence of a determinant-of-cohomology hermitian metric for admissibly metrized line bundles, respecting bundle isometries, scaling by a^χ(L), and the point-subtraction determinant isomorphism; uniqueness up to one common scalar. Inputs: Green divisor metrics, Green symmetry, divisor presentation, exact cohomology, and the theta/Jacobian determinant and curvature comparison. Symmetry is explicitly used for order-independence on p.396. This is the principal analytic input to Theorem 3.
- **Theorem 2, p.398; proof pp.398–400.** For each ε>0, all sufficiently large degrees d have L²-unit-ball volume at least exp(−εd²), measured in Theorem 1's volume. Uses the theta comparison, evaluation determinants, and smoothed Green kernel estimates. It is needed for the RR effectiveness corollary, not for the identity in Theorem 3 itself.
- **Theorem 3, p.405; proof pp.405–406.** Arithmetic RR as above. Its **corollary pp.406–407**: positive degree and positive self-intersection imply sufficiently high powers admit positive Arakelov divisors. The corollary additionally uses Theorem 2, Jensen, and Minkowski.
- **Theorem 4, p.408; proof pp.408–410.** Vertical intersection forms are negative semidefinite with fibre radical; for D perpendicular to all vertical components, ⟨D,D⟩=−2[K:Q] times the theta-normalized Néron–Tate height of O(D); the intersection form has one positive direction and the stated negative index. Inputs: fibre intersection/connectedness, Theorem 1's theta determinant comparison, Theorem 3, and height theory. This is the Hodge-index/height step used later.
- **Theorem 5, p.410.** For semistable genus g>1, ⟨ω_X,ω_X⟩≥0 and, for effective D, ⟨ω_X,D⟩≥⟨ω_X,ω_X⟩·deg(D)/(4g(g−1)). The printed theorem is nonnegativity, not strict positivity. Uses adjunction, Theorem 4, and the corollary of Theorem 3.
- **Theorem 6, p.412; construction/proof pp.411–416.** Noether: χ(ω_X)=(⟨ω_X,ω_X⟩+δ)/12. Finite δ_v equals log(q_v) times the number of nodes. At infinity δ_v=ε_v times an analytic invariant. The later argument identifies that invariant with the Section 3 δ-function up to a fixed constant (p.416). Inputs include the normalized Theorem 1 metric, the Mumford discriminant-line relation, theta characteristics, Jacobian/theta comparison, a family form of RR, and degeneration multiplicities. Theorem 3 alone does not give the archimedean identification.
- **Theorem 7, p.419.** Genus-one explicit case: ⟨ω_X,ω_X⟩=0 and χ(ω_X)=Σ_vδ_v/12; finite terms count nodes as above, while δ_v=−ε_v log((2π)^12‖Δ‖(τ_v)) at infinity. Inputs: the eta/theta computation of pp.416–419, semistable genus-one fibre geometry, and the Tate/modular discriminant isomorphism.
- **Theorem 8, p.422; setup/proof pp.419–422.** For the actual Arakelov divisor series ζ(L,d,s), absolute convergence for Re(s)>s₀, where s₀=(1/r)sup_{deg D=d}h⁰(X_K,O(D)), and a positive limit of (s−s₀)ζ(L,d,s) at s₀. Here r=deg L>0, L has the specified nonnegative intersection and exceptional (−2)-curve conditions, and the sum is over positive finite degree-d divisors modulo those curves. Inputs: divisor-class finite generation/lattices, curve RR, Hodge-index quadratic bounds, and analytic lattice sums. **Corollary pp.422–423:** for d≥2g (and existence), divisors decomposable into two positive-degree divisors have density zero; there are infinitely many irreducibles and an irreducible-divisor series with the stated singularity.
- **Theorem 9, pp.423–424.** For a degree-m covering X′→X satisfying the stated zeta hypotheses: (a) in a fixed degree-d′≥2g′ linear system on X′, irreducibles whose image has nontrivial residue-field degree have density zero; (b) the printed theorem uses d≥2g′ on X and gives density zero for E admitting E′ above it with [E′:E]<√m. Inputs: Theorem 8/class subseries estimates, proper algebraic-subvariety dimension bounds, pullback/intersection degree, and Riemann–Hurwitz.

The zeta in Theorems 8–9 is an Arakelov effective-divisor Dirichlet series. It is neither the Hasse–Weil zeta nor the spectral zeta used in determinant construction. Theorem 8 itself states convergence and the positive residue-type limit, not a global meromorphic continuation or a functional equation. On p.421 the proof discusses continuation of fixed-class subseries to a slightly larger half-plane, which is a distinct assertion.

## Where the current Green work fits

The exact canonical measure on pp.392–393 is (i/(2g))Σ ω_j∧conj(ω_j) for an orthonormal holomorphic differential basis. Current accepted measure work provides the actual sum-of-squares probability measure at positive analytic dimension and its independence results. It does not identify that analytic dimension with algebraic genus or prove that evaluation has no common zero. Those two facts are needed to realize this exact measure as the strictly positive smooth area required by the scalar inverse. The narrow mathematical missing fact is: every point has an actual holomorphic differential nonzero there (canonical-system basepoint freeness), together with the dimension/genus identification. Section 3 explicitly sets aside genus zero/P¹ on p.392, so a theorem covering that case cannot silently use the positive-genus measure.

Green symmetry (p.394, used p.396) is indispensable to the paper's construction of Theorem 1. The newly proved inverse/representation facts are a plausible starting point, but no two-point symmetry follows merely from fixed-pole L¹ regularity. The classical off-pole equation proves the admissible curvature condition, but another standalone PDE packet would not solve the point-modification determinant metric problem or the canonical-measure gap. The RR-first next tranche must be chosen against those exact interfaces.

## Published checkpoint and bounded next deliverable

The normalized fixed-pole Green checkpoint is published at [`e20e777d`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/e20e777df1ed7b621f1e1ac2bf989474201eba7b): original real mean-zero potential, logarithmic regular part, and weak PDE against every original smooth test, for a connected complex fibre and an arbitrary positive smooth area form. The exact scope is 312 project sources, 27 accepted local checks, and 58 standard-only recursive reports; see `FALTINGS_NORMALIZED_GREEN_2026-10-11.md` and its verification receipt. This does not assert the canonical measure, two-point reciprocity, Theorem 1's metric, or RR.

The next deliverable is the original insertion/base-change commuting comparison described above, with a focused local proof check and recursive axiom audit. In parallel, reuse the ongoing geometric Serre/adjunction work for the exact GAGA boundary. Further multiplicative-Green consequence packages and general canonical-measure expansion are paused; a scalar lemma is resumed only when needed by the named Theorem 1 construction. This roadmap adds no Lean theorem or assumption and triggers no rebuild.

