# Foundations-first reconciliation: theta affine vanishing, arithmetic Leray, and Parshin's proof

Date: 31 October 2026
Branch: codex/parshin-branch
Status: Research/roadmap correction; source-level audit and explicit proof-obligation ledger. **No new Lean proof, independent analytic comparison, or Parshin/BMY inequality is claimed.**

## Purpose and correction

This note records the discussion after the 31 October audit of vertical localization and a rereading of the project's **earliest** arithmetic theta and iterated adelic–Dolbeault constructions.

**Withdraw the earlier claim that affine-base vanishing explains why Parshin's argument cannot be imitated.** Affineness is used by the project, not bypassed as an objection. The early theory already constructs higher theta channels, proves specific theta vanishing statements, and supplies a genuine arithmetic-base hypercohomology/Leray spectral sequence. Asking for these foundations to be constructed again repeats work.

**Do not make the opposite mistake:** the existence of the arithmetic Leray spectral sequence does not, by itself, give the **independent Betti/compact-support size estimate** that Parshin uses. We must identify the cohomology object whose size admits such an estimate and show the Hodge lattice enters it with controlled integral/metric loss.

The correct starting point is the ORIGINAL theory, with its two polarities, rather than an alternative cohomology functor. Existing Artin–Verdier/Selmer and Berkovich/p-adic comparisons are possible additional realizations and suppliers of maps, not replacements for its Dolbeault construction.

## 1. Source hierarchy and verified scope

### Earliest working manuscripts (project historical material)

- **theta_ampleness_v1.tex**, July 2026, sections “Cohomology lattices and the three numbers,” “Elementary vanishing at large twists,” and torsion refinement. Its large-twist vanishing is proved from relative geometry, affine-base Leray, and generic Serre vanishing; it explicitly warns that torsion can persist even for Zhang-ample Hermitian bundles.
- **theta_cohomology_v2.tex**, July 2026, sections “The three numbers, defined directly,” “Evaluation; positivity,” “Large-twist collapse,” and “Poisson composed with Serre.” It constructs Gaussian zero-mode theta channels via harmonic/tube/wrapped-torus operations, before using duality. Some metric isometry/trace normalization inputs in the duality theorem are explicitly labeled ASSERTED; do not silently upgrade them.
- **arithmetic_cohomology_iterated_heat_v67.tex** (also archived with the suffix (2)), iteration 67, 21 July 2026, sections “A genuine base-adelic hypercohomology object,” “Hypercohomology edge theorem,” and “Independent top degree.” The v67 repair retracts a prior unconstructed two-dimensional adelic/nuclear space and instead applies the established ONE-dimensional arithmetic adelic resolution to the independently defined perfect complex \(Rf_*L\).

These are historical project files consulted for this audit. Their titles here are provenance, **not claims that these exact files are present on this GitHub branch or were newly checked by Lean**.

### Consolidated repository foundations

Read from the pinned main and Parshin trees:

- [Main: consolidated manuscript](../../zhou_arithmetic_cohomology.tex): F.01, C.01–C.10, geometric realization packet, base/surface adeles, T.01–T.06, D.01 and D.18–D.19. Its **input theorems and their implementation status must be kept distinct**.
- [Actual compact cone algebra](../../RequestProject/Lattice/ConeAlgebra.lean), [compact cohomology normal form](../../RequestProject/Lattice/CompactCohomology.lean), and [compact–discrete duality](../../RequestProject/Lattice/CompactDuality.lean).
- [Theta definitions](../../RequestProject/Lattice/Defs.lean), [Poisson and lattice RR](../../RequestProject/Lattice/Gaussian.lean), [three surface theta rows](../../RequestProject/Lattice/ThetaRows.lean), and [Gaussian quotient](../../RequestProject/Lattice/GaussianQuotient.lean).
- [Price and the original theta infrastructure](PRICE_EXISTING_THETA_AND_PARSHIN_FOUR_QUESTIONS_2026-10-31.md).
- [Vertical coefficient localization](DOLBEAULT_VERTICAL_LOCALIZATION_AND_SHARP_THETA_REDUCTION_2026-10-31.md), together with [Claude's audit](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/ab896c908a21036cd07c627bcba347703ca58b04/docs/Parshin/NOTE_2026-10-31_AUDIT_OF_PRICE_AND_VERTICAL_LOCALIZATION_NOTES.md).

The existing Lean modules establish a number of **algebraic/numerical** propositions. The manuscript's analytic/harmonic and geometric identifications retain their own hypotheses and must not be represented as a newly end-to-end kernel-certified Parshin theorem.

## 2. Affine vanishing: what was ALREADY proved and what it does not say

Let \(S=\operatorname{Spec}O_K\), \(f:X\to S\) be a regular arithmetic curve of genus \(g\), and \(L\) a line bundle of generic degree \(d_L\).

The ordinary coherent fact

\[
H^p(S,\mathcal M)=0\quad(p>0,\;\mathcal M\text{ quasi-coherent})
\]

is true; it is the **reason** the coherent Leray spectral sequence computes

\[
H^1(X,L)=\Gamma(S,R^1f_*L).
\]

It is not a reason to discard higher **arithmetic** or **theta** cohomology.

The original large-positive-twist result is:

\[
N d_L>2g-2
\quad\Longrightarrow\quad
\begin{cases}
H^1(X_K,L_K^{\otimes N})=0,\\
h_\theta^2(X,\overline{L}^{\otimes N})=0,\\
h_\theta^1(X,\overline{L}^{\otimes N})
 =\log\#H^1(X,L^{\otimes N})_{\mathrm{tors}} .
\end{cases}
\tag{2.1}
\]

The last term **need not vanish** merely from the generic degree inequality; vertical torsion may survive. Under genuine relative ampleness, relative Serre vanishing removes \(R^1f_*(E\otimes A^N)\) for sufficiently large \(N\). With Zhang-ampleness, the early layered-Gaussian notes also apply Price effacement to the **dual section lattice**; this is an ample-ray statement and must not be extrapolated to arbitrary coefficients.

The original theta_ampleness_v1 gives a semistable nodal example in which a positive-genus, componentwise-degree-zero vertical subcurve forces nonzero torsion in \(H^1(X,N L)\) along an infinite progression. Its “eventual h1-vanishing” characterization has a specifically marked unresolved descent direction. Distinguish its fully proved necessity from that conditional sufficiency.

**Critical range check.** The intended Hodge-height coefficient is

\[
L_0=f^*\mathfrak d_K^{-1},\qquad
\deg (L_0|_{X_K})=0,\qquad
H^1(X_K,L_0)\simeq H^1(X_K,\mathcal O_{X_K})
\]

with dimension \(g>0\). Thus (2.1) does **not** eliminate the target. For \(g\ge2\), even \(L=\omega\) has degree \(2g-2\), exactly the boundary rather than the strict inequality of (2.1). High twists are useful diagnostics and tools for RR, but returning from \(N\gg0\) to \(N=1\) requires actual quantitative control of metric/subleading terms; otherwise the desired \(\bar\omega^2\) simply reappears.

## 3. The original arithmetic Leray theorem is also ALREADY available

The iteration-67 construction begins with the independently defined perfect complex

\[
P_L=Rf_*L\in\operatorname{Perf}(O_K),\qquad
P_L\simeq [P^0\to P^1].
\]

Apply the standard **one-dimensional** arithmetic adele complex of \(S\) to the two terms, obtaining

\[
\mathscr B_L^{p,q}
=\mathbb A^p_{\mathrm{ar},S}(P^q),\qquad p,q\in\{0,1\}.
\]

Its archimedean enhancement is the original Dolbeault realization of the same perfect complex. The filtered total complex has

\[
\boxed{E_2^{p,q}=H^p_{\mathrm{ar}}(S,R^q f_*L)
\Longrightarrow \mathbb H_{\mathrm{ar}}^{p+q}(X,L).}
\tag{3.1}
\]

Because both indices range over \(0,1\), the spectral sequence degenerates at \(E_2\); it yields

\[
\boxed{\mathbb H_{\mathrm{ar}}^2(X,L)
 \simeq H^1_{\mathrm{ar}}(S,R^1f_*L)}
\tag{3.2}
\]

and the canonical, generally **nonsplit as metrized data**, middle extension

\[
0\to H^1_{\mathrm{ar}}(S,R^0 f_*L)
\to\mathbb H^1_{\mathrm{ar}}(X,L)
\to H^0_{\mathrm{ar}}(S,R^1 f_*L)\to0.
\tag{3.3}
\]

For a projective \(O_K\)-module \(M\), the arithmetic base degree-one group is the compact adelic quotient with connected archimedean factor \(M_\infty/M\); for finite torsion \(T\), \(H^1_{\mathrm{ar}}(S,T)=0\), and \(H^0_{\mathrm{ar}}(S,T)=T\). These are **not ordinary quasi-coherent groups**. In the consolidated C.05–C.10 theory the corresponding top compact-polarity normal form is \(F_\infty/F\), where \(F=H^1(X,L)_{\mathrm{fr}}\).

For \(L_0=f^*\mathfrak d_K^{-1}\), the coefficient involution satisfies \(L_0^\star=\omega\). Hence the existing compact–discrete duality identifies

\[
H^2_{\mathrm{cmp}}(X,L_0)^\wedge
\simeq H^0(X,\omega),
\qquad
h_\theta^2(X,L_0)=h_\theta^0(H^0(X,\omega)).
\tag{3.4}
\]

This locates the Hodge-height lattice in the **existing** cohomology. Do not identify a compact torus with its discrete character lattice. Also, the v67 base-adelic bicomplex, the consolidated mapping-fibre implementation, and the étale Artin–Verdier/Selmer realization are not thereby asserted to be canonically identical as full **metrized** complexes: establish the needed comparison at the claimed strength.

**Conclusion of Sections 2–3:** neither affine theta vanishing nor an arithmetic Leray spectral sequence is absent. Both are original ingredients.

## 4. Parshin's genuine two-sided proof and the first unfilled arrow

For a complex family \(Y\to B\), with bad-fibre divisor \(D\), \(U=Y-D\) and \(B^\circ=B-S\), Parshin uses

\[
H_c^2(U,\mathbf C)\xrightarrow{j}H^2(Y,\mathbf C)
\to H^2(D,\mathbf C).
\tag{4.1}
\]

The boundary is Hodge type \((1,1)\) in degree two, hence the extreme Hodge sector \(H^{2,0}(Y)\oplus H^{0,2}(Y)\) lies in \(\operatorname{im}j\). Ordinary dimension gives

\[
2h^{0,2}(Y)\le b_c^2(U).
\tag{4.2}
\]

**Separately**, Parshin computes/controls the right side using compact-support topology and Leray on the punctured base with the **Betti local system** \(R^1f_*\mathbf C\):

\[
b_c^2(U)\le 2g(2g(B)+\#S)+3.
\tag{4.3}
\]

No bound follows merely from the existence of the Leray spectral sequence; (4.3) uses independent topology/Euler/duality information. The classical Hodge proof and the stronger Miyaoka–Yau coefficient-3 proof are distinct; a weaker arithmetic Hodge-type coefficient is a legitimate first target.

The precise comparison matrix is:

| Classical proof ingredient | Existing arithmetic donor | What is still NOT a theorem |
| --- | --- | --- |
| Hodge sector encoding geometry | C.05–C.10 and (3.4): Hodge lattice as character of top compact polarity | Quantitatively compatible comparison to the right independently supported realization |
| Leray on a base | Iteration-67 spectral sequence (3.1) and base-adelic arithmetic cohomology | Independent theta-size bound for the relevant supported object |
| Compact-support localization \(j\) | Prior Artin–Verdier/Selmer complexes; geometric residue/nearby cycles; ideal-indexed maps | Actual Hodge-to-supported map with integral conditions, correct filtration and bounded norm |
| Numerical dimension/exactness | Original h0/h1/h2 and Price; existing Gaussian quotient machinery | Geometric contractivity/finite indices and correction bounds for that map |
| RR/Noether translator | Existing theta Euler, Faltings/DRR/Mumford/Quillen donors | Norm/sign/comparison identifications for the same geometric map and final inequality |

**The first unfilled arrow is not (3.1).** It is the Hodge-to-supported comparison in (4.1), in the specific arithmetic realizations that could actually supply an independent Leray/Euler bound.

## 5. Why the already-proved arithmetic Leray is insufficient as a bound

Equation (3.2), applied to \(L_0\), has on the right the **same** metrized module \(M=R^1f_*L_0\) whose trace dual is the Hodge lattice. It is therefore a faithful expression of the target, not an independent upper bound for it.

A diagnostic with no geometry falsely hidden in the notation:

Let \(S=\operatorname{Spec}\mathbf Z\) and let \(M_t=\mathbf Z\) with generator norm \(e^t\). For every \(t\), \(H^1_{\mathrm{ar}}(S,M_t)\) is topologically a circle. But

\[
h_\theta^1(M_t)
=\log\sum_{n\in\mathbf Z}e^{-\pi e^{-2t}n^2}
=t+o(1)\quad(t\to+\infty).
\tag{5.1}
\]

Thus neither the topological group, its rank, affineness, nor (3.2) controls the metric size. The metric on a real Hodge bundle in the geometric problem is **not arbitrary**; exploiting its geometric constraints is what the next theorem must do. This example is a logical test, not a counterexample to a geometric bound.

Do not rewrite the right-hand side of (3.2) as “bounded topological cohomology” merely because it is an arithmetic base cohomology group. In classical Parshin, the bound is on **Betti compact support** of a local system on the punctured base, which is not the coherent \(R^1f_*L\) equipped with the original height information.

## 6. Reclassification of the 31 October vertical-localization results

For an effective vertical Cartier divisor \(D\), the original integral-to-Dolbeault mapping fibre gives a **coefficient** triangle

\[
\mathcal C(L(-D))\to\mathcal C(L)\to R\Gamma(D,L|_D).
\tag{6.1}
\]

For \(L=L_0\) under the stated semistable/connectedness hypotheses, the existing duality computes its finite degree-two kernel and the exact finite-index change of

\[
\Lambda=H^0(X,\omega)\subset\Lambda_D=H^0(X,\omega(D)).
\]

These results are correct and useful: graph/component formulas, thickening bounds, theta/dual-theta index partition, and spectral cochain inequalities can be retained.

**But (6.1) is not (4.1).** In particular \(D\) and \(2D\) have the same open complement while they produce distinct coefficient objects and different Hodge-lattice indices. For \(D=nX_v\), the index is \((Nv)^{ng}\), independent of stable-node smoothing thickness at that place. The graph/component and cotangent/Quillen terms carry different local information and cannot be conflated.

The vertical localization supplies a coherent/Hodge graded-piece calculation. It does not transfer the Hodge sector into an **independently controlled Betti/étale compact-support object**. Its proposed remaining estimate involving \(h_\theta^1(P_D^1)+\kappa_D-b_D\) can be tautological for a minimal resolution: the right side contains the original Hodge size. Do **not** count this as completion of Parshin's localization or quantitative Leray step.

## 7. Price, exactness and the remaining quantitative cost

Price's numerical cohomology [Price] and the project's original theta theory already provide a controlled form of exactness. For an admissible exact sequence of Euclidean lattices

\[
0\to N\to E\to W\to0
\]

there is the exact defect formula and universal bound

\[
\beta=h^0(N)+h^0(W)-h^0(E),\qquad
0\le\beta\le h^1(N).
\tag{7.1}
\]

Existing work also supplies torsion-aware cochain inequalities and the stronger incidence bound \(\beta_\Gamma\le\frac12\log\tau(\Gamma)\) for an actual graph-incidence sequence.

These tools remove the need to invent a new scalar arithmetic dimension. They **do not** assert unconditional quotient monotonicity or invariance of raw Gaussian cochains under arbitrary algebraic quasi-isomorphisms. Metric quotient, saturation, real/period comparison, and torsion may have nontrivial costs. The geometric map must justify which inequality applies.

## 8. Minimal real proof obligation, not another infrastructure project

Fix a declared class of arithmetic curves/surfaces and the genuine Hodge input

\[
\Lambda_X=H^0(X,\omega),\quad
L_0=f^*\mathfrak d_K^{-1}.
\]

A *useful* next theorem has TWO genuinely new assertions, with explicit maps:

**(A) Hodge-to-supported comparison.** Construct a natural map/filtered comparison from the relevant existing adelic–Dolbeault/compact-polarity Hodge piece to the actual arithmetic **open-complement** supported realization (or a common period/derived realization), with the correct local conditions, finite indices, torsion, and Hodge metric. Show the relevant boundary obstruction vanishes, or identify its exact controlled correction. A formal triangle of coefficient twists is insufficient.

**(B) Independent supported-size bound.** Establish a numerical/metric bound on that SAME supported realization by the permitted base and boundary data, without using the desired \(h_\lambda\) or \(\bar\omega^2\) on the right. This can be a Price numerical Leray estimate with controlled cochains, a signed determinant/cancellation argument, or a different proven geometric estimate. Its proof must use information not already equivalent to the Hodge lattice's height.

The target is then an **inequality between two realizations of one geometric phenomenon**, not another definition. Existing Artin–Verdier/Selmer, semistable p-adic comparison, Berkovich skeletons, and Quillen/Green data may supply the maps and controlled terms, but published rational comparison alone is not an integral theta-norm estimate.

### Explicit stop / regression tests

1. **Large twist vs critical coefficient:** reproduce (2.1), but verify that it is not applied to \(L_0\) of degree zero. Keep finite torsion when relative ampleness has not removed it.
2. **Base metric scaling:** (5.1) must not yield an impossible uniform height bound from affine Leray alone.
3. **Vertical divisor vs open complement:** \(D\) and \(2D\) must not be identified as the same coefficient object, even though their open complement is identical.
4. **Split multiplicative \(I_m\):** the representation conductor exponent may remain one, while node thickness is \(m\) and a full-fibre theta index contributes only \(g\log Nv\). A claimed full-boundary comparison must retain the missing thickness through the appropriate determinant/nearby-cycle metric, not rename the index.
5. **Rank/metric exactness:** check that any factorization belongs to the relevant contractive/quantitatively controlled morphism category and respects the actual quotient metric.
6. **Avoid tautology:** test whether the proposed ambient bound still holds information beyond \(h^0(\Lambda)\) after the harmonic normal form; reject presentations whose “independent” bound is merely a restatement of the target.

### First research deliverable

Write down ONE complete **classical-to-arithmetic map-level comparison** for a semistable genus-one test or a specified genus-three family:

- classical Betti localization \(H_c^2(U)\to H^2(Y)\to H^2(D)\), with the extreme Hodge sector and the actual Leray support;
- early theta/Dolbeault and iteration-67 base-adelic realizations of \(\Lambda_X\);
- the open-complement arithmetic supported/Artin–Verdier or comparable realization and its local conditions;
- one explicit comparison map between these and one exact sequence carrying its kernel, saturation and signed metric loss;
- an independently controlled ambient term or an explicit statement of the first unbounded contribution.

A source-level diagram is a research milestone. Label each arrow “constructed,” “published input with hypotheses,” or “still unproved.” Do not insert a hypothesis equivalent to the desired inequality or claim a Hodge/Betti equivalence merely because both are called compact support.

## 9. Answer to the four questions, corrected

1. **Why does original Parshin work?** Hodge-boundary annihilation produces a lift to geometric Betti compact support; a **second, independent** compact-support/Euler/Leray computation bounds the ambient Betti dimension; RR/Noether translates the result.
2. **What analogues are missing?** **Not** arithmetic theta invariants, affine theta vanishing, adelic–Dolbeault cohomology, base arithmetic Leray, or lattice numerical exactness. Missing are the *appropriate* open-complement supported comparison and quantitative properties of the actual map, including the independent ambient metric estimate.
3. **What is missing after assembly?** An actual, non-tautological, integral-and-metrized Hodge-to-supported comparison together with an independent numerical bound on its target, not merely a vertical coefficient-triangle computation.
4. **Technical or architectural?** The base architecture is viable and already contains the necessary kinds of objects. The remaining task is a **specific theorem of comparison plus a global quantitative theorem**. It is not a failure of affine geometry or a need to rebuild theta cohomology, but neither follows formally from existing degeneration/duality/vanishing results.

## 10. References and evidence level

- [Original theta v1/v2] theta_ampleness_v1.tex and theta_cohomology_v2.tex, July 2026. These were read from the project's earlier manuscript archive for the current discussion; some analytic normalization claims are explicitly conditional.
- [Iteration 67] arithmetic_cohomology_iterated_heat_v67.tex, 21 July 2026; base-adelic bicomplex and hypercohomology edge theorem. Mathematical derivation in the manuscript, **not** a fresh Lean build receipt.
- [Consolidated source] [zhou_arithmetic_cohomology.tex](../../zhou_arithmetic_cohomology.tex), especially C.01–C.10, T.01–T.06, quantitative dimension and the localization discussion.
- [Price] T. McMurray Price, *Numerical Cohomology*, Algebraic Geometry 4 (2017), 136–159; https://arxiv.org/abs/1509.05797 . Its numerical lattice delta-functor is a genuine theorem, but a full higher-dimensional derived extension is not supplied by that paper.
- [Parshin] A. N. Parshin, *On the application of ramified coverings in the theory of Diophantine equations*, Math. USSR-Sb. 66 (1990), 249–264; https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&option_lang=rus&paperid=1608&what=fullteng .
- [Claude] [31 October audit](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/ab896c908a21036cd07c627bcba347703ca58b04/docs/Parshin/NOTE_2026-10-31_AUDIT_OF_PRICE_AND_VERTICAL_LOCALIZATION_NOTES.md), which correctly identifies the vertical coefficient twist as distinct from Parshin's Betti localization.

**No claim of proof of the arithmetic Parshin/Szpiro/BMY inequality, canonical metrized comparison with the Artin–Verdier complex, or new Lean-checked declarations is made here.**
