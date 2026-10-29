# Research note (29 October 2026): toward theta-valued Hodge localization for Parshin

**Status:** research programme and source-level analysis; **not** a new Lean theorem, arithmetic Hodge decomposition, BMY/Szpiro inequality, or checked geometric comparison. No Lean source was changed for this note.

**Scope:** the theta/coherent/adelic–Dolbeault framework in this project, in relation to Parshin's classical surface-Hodge proof. This is **not** a request to reconstruct the already extensive classical or p-adic Hodge theory. Keep the genus-one Hodge/localization route distinct from the stronger Kodaira–Spencer and BMY inputs, and preserve thickness-weighted boundary terms unless a genuinely stronger estimate is proved.

## Executive finding

The next Parshin obstacle is no longer accurately described as "we have no Hodge theory." The branch already has finite Hermitian harmonic representatives, theta duality/Poisson formulae, soft localization for irrational real subspaces, and Gaussian quotient/lifting-defect inequalities. The missing substantive mathematics is:

1. Construct the **actual arithmetic geometric localization/comparison map** whose image contains the relevant Hodge contribution, using the original cohomology objects, integral structures, filtrations, and metric comparisons.
2. Bound the **integral lifting defect** for that map, not merely its real harmonic right inverse.
3. Bound the **ambient compact-support/supported theta object** by independently controlled base, boundary, period, and bad-reduction data.
4. Only then use shared Faltings/DRR–Mumford determinant/metric infrastructure to translate the theta estimate into intersection/height inequalities.

The recommended next milestone is **one geometric localization comparison and one nontrivial uniform theta lifting estimate on an explicitly defined family**, with full error accounting. Creating an abstract theta-Hodge diamond or another conditional inequality, without those geometric producers, would not resolve Parshin's obstruction.

## 1. Classical Parshin input: what we need to emulate

For a complex surface fibred over a complex curve, write the bad-fibre divisor as D and its complement as U. Classical localization gives

$$
H_c^2(U,\mathbf C)\xrightarrow{j}H^2(V,\mathbf C)
\longrightarrow H^2(D,\mathbf C).
$$

Since the final group is of Hodge type (1,1), the sector

$$
W=H^{2,0}(V)\oplus H^{0,2}(V)
$$

maps to zero on D and is contained in the image of j. Let E = j^{-1}(W) and N = ker(j). Then

$$
2h^{0,2}(V)=\dim W=\dim E-\dim N
\le \dim H_c^2(U,\mathbf C).
$$

A *separate* compact-support/Leray calculation bounds the ambient Betti dimension by base and bad-fibre data. Thus the intended transfer needs both (i) a Hodge/localization lifting statement and (ii) a controlled ambient supported object. A formal Euler or Noether identity is neither of these one-sided bounds.

**Roadmap caveat:** Parshin's genus-one Hodge argument supplies weaker constants than his Kodaira–Spencer approach. For higher genus he uses or invokes stronger BMY-type inputs. Replacing the Hodge step alone would not prove the sharp genus-three BMY target. A theorem with explicit, weaker coefficients and full thickness would already be a meaningful first result.

**Geometric caveat:** An arithmetic surface X / Spec O_K has *complex curves* X_sigma as its archimedean fibres. Their literal H^{2,0} vanishes. The classical surface-middle sector cannot simply be identified with the ordinary Dolbeault H^{2,0} of each X_sigma. The arithmetic base, integral structure, local conditions and a comparison with an appropriate absolute cohomological realization are substantive new data.

## 2. Existing project donors: do not rebuild

Source inspected at Parshin head ae8bd7026d1ead33fe9d1b01440dddd3a7780c36. The linked files have proof bodies and published verification history; they were not freshly compiled as part of this discussion.

| Existing source | Contribution | Limitation |
| --- | --- | --- |
| [FiniteHermitian/HarmonicCohomology.lean](../../RequestProject/FiniteHermitian/HarmonicCohomology.lean) | Actual finite-dimensional cokernel-to-orthogonal-harmonic equivalence, including quotient norm | A finite complex-Hermitian statement, not an arithmetic-surface Hodge localization |
| [Lattice/ThetaRows.lean](../../RequestProject/Lattice/ThetaRows.lean) | Associated-graded theta triple, numerical degree reversal and Euler formula | Partner geometric Serre realization must be attached; no canonical nonsplit middle theta object follows |
| [Lattice/SoftDuality.lean](../../RequestProject/Lattice/SoftDuality.lean) | Soft Gaussian localization and complementary Poisson law for real, even irrational, subspaces | No geometric Hodge filtration or compact-support bound has yet been attached |
| [Lattice/GaussianQuotient.lean](../../RequestProject/Lattice/GaussianQuotient.lean) | Intrinsic Gaussian quotient, exact extension defect, averaged lifting and smoothing criteria | The intended arithmetic geometric extension and its uniform estimates are missing |
| [zhou_arithmetic_cohomology.tex](../../zhou_arithmetic_cohomology.tex), C.05–C.10, T.04–T.06, D.01–D.21 | Two distinct compact/coherent polarities; quantitative dimension and its no-go theorem | Must not identify the compact cone with its complementary discrete dual or treat numerical theta channels as a full Hodge decomposition |

The current Faltings and Deligne–Mumford work is a strong potential donor for original determinant lattices, coherent/Čech/derived maps, trace/Serre comparison, and normalization. Its achievement does **not** independently prove the present theta lifting or compact-support estimates.

## 3. A credible theta-Hodge object: keep the filtration and integral comparison

Retain the actual ideal-filtered/coefficient system

$$
I\longmapsto Rf_*(L\otimes I),
$$

including its transition maps, localization triangles, torsion, saturation, archimedean metrics, and Serre-dual diagrams. Collapsing immediately to one Rf_*L or to a determinant loses extension information on which theta lifting depends.

For a *given actual* real Hodge realization with full Euclidean lattice Lambda in V_R, positive metric, and real subspace W, consider the anisotropic theta observable

$$
Z_\Lambda(a,b)=\sum_{\lambda\in\Lambda}
\exp\!\left(-\pi a\|P_W\lambda\|^2-\pi b\|P_{W^\perp}\lambda\|^2\right),\qquad a,b>0.
$$

It is defined even when W is irrational relative to Lambda. Anisotropic Poisson summation gives

$$
Z_\Lambda(a,b)=
\frac{Z_{\Lambda^\#}(a^{-1},b^{-1})}
{\operatorname{covol}(\Lambda)\,a^{\dim W/2}b^{(\dim V-\dim W)/2}}.
$$

Here the dual is the **metric** dual; any identification with an integral trace/Serre/Poincaré dual must be separately proved. The formula provides a useful *observable*, not by itself a canonical mixed Hodge object or a Hodge inequality. It can be developed using the current soft-Poisson infrastructure.

Do not define theta size by Lambda intersect W: for W = R(1,sqrt 2) in R^2, W intersect Z^2 = 0 despite dim_R W = 1. Do not infer that real orthogonal splitting implies integral theta factorization.

## 4. The exact dimension replacement: an integral lifting defect

Let the genuinely realized finite-rank comparison, once constructed, yield an exact sequence of full free lattices with specified Hermitian metrics:

$$
0\longrightarrow N\longrightarrow E\xrightarrow{q}W\longrightarrow0.
$$

N carries the subspace metric; W initially carries the real quotient metric. Choose an integral splitting to obtain a shear map T : W_R -> N_R, and a coset x_q(w) in N_R/N for each w. The coset is intrinsic even though the splitting is not.

At temperature t>0 put

$$
\Theta_M(t)=\sum_{m\in M}e^{-\pi t\|m\|^2},\quad
r_t(w)=\frac{\sum_{n\in N}e^{-\pi t\|n-x_q(w)\|^2}}{\Theta_N(t)},
\quad
\nu_{W,t}(w)=\frac{e^{-\pi t\|w\|^2}}{\Theta_W(t)}.
$$

Gaussian disintegration and the shifted-theta maximum at zero give

$$
\Theta_E(t)=\Theta_N(t)\Theta_W(t)\,\mathbb E_{\nu_{W,t}}r_t(w)
$$

and hence the **exact** identity

$$
\boxed{h_\theta(W;t)=h_\theta(E;t)-h_\theta(N;t)+\beta_q(t)},
\qquad
\boxed{\beta_q(t)=-\log\mathbb E_{\nu_{W,t}}r_t(w)\ge0}.
$$

This is the replacement for classical quotient dimension. The extra beta term is not an error of formalism: it measures expensive integral lifts even when real harmonic lifts are short. It explains why dimension monotonicity does not transfer automatically to height-sensitive theta invariants.

**The existing Lean theorem:** GaussianQuotient.average_lifting proves at t=1 that if a set G has Gaussian mass at least eta>0 and r_1(w)>=exp(-C) for w in G, then

$$
\beta_q(1)\le C+\log(1/\eta),\qquad
-\log\operatorname{covol}W\le h_\theta(E;1)+C+\log(1/\eta).
$$

An isometric sublattice embedding E into an independently controlled ambient supported lattice B_c permits the replacement h_theta(E) <= h_theta(B_c). The field-discriminant correction is added when converting Euclidean covolume to arithmetic degree.

### A geometric comparison has three distinct errors

Suppose the actual comparison is onto a finite-index sublattice I subset W, index m, and

$$
\|i\|_{\rm quot}\le A\|i\|_{\rm Hodge}\qquad(i\in I),\quad A\ge1.
$$

For n=rank_Z I, finite-index theta comparison and Poisson scaling yield the sufficient inequality

$$
h_\theta(W,\mathrm{Hodge};t)
\le
h_\theta(E;t)-h_\theta(N;t)+\beta_q(t)
+n\log A+\log m,
$$

where the quotient and induced Hodge metrics use the same ambient scalar t. The three quantities log m, n log A and beta_q are respectively (a) integral saturation/finite comparison, (b) metric normalization, and (c) integral lifting. None should be hidden inside another or treated as zero by definition.

### Testable lifting-cost refinement

Define c(w) as the squared distance from the shear coset x_q(w) to N. By pairing +/-n in the shifted Gaussian sum,

$$
r_t(w)\ge \exp(-\pi t c(w)).
$$

If p_B=nu_{W,t}({w:c(w)<=B}), then

$$
\boxed{\beta_q(t)\le\pi t B-\log p_B}.
$$

Jensen also gives beta_q(t)<=pi*t*E[c(w)] when the expectation is finite, but that bound may be far too coarse. The probability-of-inexpensive-lifts formulation is the more useful geometric target. These two refinements are *mathematical deductions proposed here*, not newly checked Lean declarations.

## 5. Hostile regression: geometry does not magically bound the defect

The manuscript's D.01 uses the fixed Euclidean source E=Z^2 and primitive surjection

$$
q_n(x,y)=x+ny:\mathbf Z^2\longrightarrow\mathbf Z.
$$

Its quotient generator has norm (1+n^2)^(-1/2), so

$$
-\log\operatorname{covol}W_n=\tfrac12\log(1+n^2)\longrightarrow\infty
$$

while the source theta size is fixed. A real orthogonal right inverse exists for every n; its corresponding **integral** lifting cost grows.

**Important geometric strengthening:** this is the evaluation of O(1) on P^1_Z at the horizontal section [1:n], in the natural X,Y coefficient frame. The Fubini–Study norm of the target generator is (1+n^2)^(-1/2); the source Fubini–Study L2 norm differs from the fixed standard coefficient norm by a constant. Thus a map's geometric origin and bounded real metric comparison do not control its theta quotient defect. A theorem about horizontal divisors must pay for their height or impose stronger conditions.

For the vertical-boundary Parshin problem the example is *not* a refutation; it specifies a hurdle: explain which special structural condition on the vertical/supported localization prevents the same uncontrolled lifting phenomenon.

### Keep node length and representation conductor different

For I_n-type semistable geometry, total node/cotangent length can grow like n while the representation conductor remains 1. This is the distinction in manuscript D.20–D.21. A finite-module additive length cannot become a reduced-support conductor merely by renaming it (D.02). Start with an honest thickness-weighted boundary; a reduced-conductor theorem is a separate, stronger goal.

## 6. Proposed mathematical route and acceptance gates

**Gate H0 — Select the actual target and realize it.** Specify the class of arithmetic surfaces and coefficients, the corresponding absolute/supported cohomological realization, and the map to or from the Hodge sector. Distinguish original arithmetic-surface cohomology from the classical total-space Betti H^2. Include an independently defined integral lattice, rational/real comparison, Hodge filtration, polarization, local conditions, and metric; do not install the desired final estimate as a structure field.

**Gate H1 — Actual localization and integral image.** Construct the localization/restriction triangle with its literal maps. Identify kernels, images, finite torsion/index and saturation. For an ideal supported only on vertical fibres, note that its archimedean restriction is an isomorphism: the finite ideal cone carries arithmetic information but does not itself create an archimedean H^{2,0} contribution. An additional absolute/Hodge comparison is required.

**Gate H2 — Quantitative theta comparison.** From the actual geometric map derive a valid finite-rank extension (or its correct enriched/derived analogue); identify the quotient-to-Hodge metric distortion and the integral cosets. Produce a family-uniform upper bound on beta_q, or an averaged-lifting lower bound with explicitly controlled eta and C. The existing D.18/D.19 supply only the conditional final implication.

**Gate H3 — Supported ambient bound.** Independently bound the supported theta quantity by base, finite bad-fibre data and archimedean periods/Green/degeneration. This is analogous to the classical compact-support Leray estimate and cannot be replaced by beta_q control alone. Check all field-discriminant, torsion and thickness terms.

**Gate H4 — Geometric regression.** Test P^1_Z O(1) evaluation at [1:n] (must not produce a false uniform bound); an irrational real Hodge subspace (must not vanish under intersection with the rational lattice); a nonintegral shear (theta defect must persist despite identical determinant norm); and semistable I_n boundary (must not confuse node length with reduced conductor). Test actual residue/Serre signs and metric changes on a fixed original chart and a changed chart.

**Gate H5 — One nontrivial uniform family.** Prefer a semistable genus-one family for the first demonstration, with specified models and exceptional primes. Obtain an actual theta localization estimate with constants uniform in the family (including the permitted base/period/boundary terms), without inserting the target height as an unbounded comparison constant. Do not claim the universal genus-three BMY theorem from this experiment.

**Gate H6 — Translate and assess coefficients.** Consume common Faltings/DRR–Mumford integral determinant, duality and metric comparisons to turn the theta bound into an intersection or height inequality. Distinguish a weaker Hodge-derived inequality from the independent Kodaira–Spencer/BMY requirement. Assess whether more positivity or polarization is genuinely necessary only after an honest inequality has emerged.

The first engineering change should be a **producer/consumer inventory**, not a broad refactor: map existing SerreLambda/Čech and harmonic donors to H0/H1; link current Lattice Gaussian and soft machinery to H2; reserve new code for the geometric comparison maps and the missing estimates. No new full theta framework should be created in parallel to the one already in RequestProject/Lattice.

## 7. Relationship to existing literature (precedent, not an imported theorem)

- van der Geer–Schoof, *Effectivity of Arakelov divisors and the theta divisor of a number field*: theta-valued arithmetic section dimensions and Riemann–Roch ([arXiv](https://arxiv.org/abs/math/9802121)).
- Borisov, *Convolution structures and arithmetic cohomology*: objects/duality behind arithmetic cohomology ([arXiv](https://arxiv.org/abs/math/9807151)).
- Bost, *Theta invariants of Euclidean lattices and infinite-dimensional Hermitian vector bundles over arithmetic curves*: exact-sequence theta inequalities and extensions ([arXiv](https://arxiv.org/abs/1512.08946)).
- Osipov, *Grothendieck–Serre Duality and Theta-Invariants on Arithmetic Surfaces*: an arithmetic-surface theta/duality precedent (source should be inspected at theorem level before reuse).
- Bost–Charles, *Arithmetic surfaces and theta invariants*: surface-level theta bounds, intersection applications and asymptotics; these do not themselves prove our fixed-object Parshin lifting bound ([preprint](https://www.math.ens.psl.eu/~charles/Surfaces_ArXiv.pdf)).
- Parshin (1990), *On the application of ramified coverings in the theory of Diophantine equations*: original Hodge/localization and separate Kodaira–Spencer/BMY routes.

The explicit project-local [25 October discussion record](DISCUSSION_RECORD_2026-10-25_SWITCH_LINE_AND_TRANSLATION_BLOCKS.md) identifies the unmet comparison with coherent Hodge lattices, the finite-prime and uniform archimedean problems, and the need to avoid calling field-cost or support-length lower bounds an upper height bound.

## Verdict

The theta-valued Hodge direction is **worth reopening**, but not as a new generic formalism. Its existing numerical and finite-Hermitian backbone is mature enough to support a sharply formulated project. The proposed substantive milestone is **(i) one actual metrized, integral Hodge-localization comparison and (ii) one nontrivial, uniform control of its theta lifting defect, together with an independent ambient supported bound**. Until then, the proposed transfer to Parshin remains open, regardless of how many formal consequences are established from assumed localization data.
