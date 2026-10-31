# Price, the existing theta library, and the four Parshin questions

Date: 31 October 2026.

**Status:** mathematical analysis and documentation. This note contains proofs of finite-dimensional deductions, not new Lean declarations or a fresh kernel-validation receipt. No claim of mathematical novelty is made. It does not prove the arithmetic Parshin inequality.

**Publication scope:** one new note on `codex/parshin-branch`; no merge of main, Claude, IUT or Muse, and no change to existing Lean source.

**Inspected revisions:** main `ebf5dd54181dd79c9b51484058c8e41057255f02`; Parshin `e627c4ccbaceab30ababdb4e73b14b78df8ccd09`; relevant Claude branch `836bc45a415764c15a1510502196f27423c01e52`. The latest relevant Claude head returned by the branch listing was still 836bc45. The original theta-definition history points to the 1 October import `2777471f40eb178f82870062970658610d6c4ed6`.

## Executive correction

The project did not need to be told to invent arithmetic theta invariants. They were present in its initial imported foundations. Nor is the lack of ordinary vector-space dimension an obstruction to numerical homological algebra: Price supplies an appropriate rank and numerical delta-functor on Euclidean lattices.

Two earlier descriptions must be corrected:

1. “There is no arithmetic exactness/size calculus” was too strong and is withdrawn.
2. “Price's rank calculus automatically transfers to our derived adelic localization object” would be too strong in the opposite direction. Actual geometric metrics, integral saturation, torsion, and comparison with numerical ranks remain relevant.

The right task is **to use the existing theta invariants on the actual adelic Hodge-localization diagram and prove the needed metric comparisons and quantitative estimates**. It is not to rebuild theta cohomology, or to wait for an entirely new universal theory of arithmetic surfaces.

This note goes beyond that diagnosis. It gives:

- a direct Poisson proof of the universal bound `beta <= h_theta^1(kernel)` and its stronger two-sided minimum form;
- all six numerical exactness inequalities, expressed using the existing lifting defect;
- a torsion-aware bound for cohomology of a finite Hermitian integral complex, including an explicit operator-norm penalty;
- an explicit test showing why raw theta-rank cohomology of an arbitrary algebraically acyclic complex is not automatically zero;
- a concrete sufficient arithmetic Hodge–Leray reduction, identifying which numerical step is proved and which geometric statement remains.

The approved target remains adelic, retaining full finite-node thickness and archimedean Faltings delta. Do not replace it by reduced conductor/abc, revive the retired Soule short-extension route, or require the sharp coefficient 3 before obtaining a weaker Hodge-type result.

## 1. Existing infrastructure: reuse, do not rename or rebuild

The following definitions and results were read on the pinned main revision:

| Existing file | Existing content | Scope |
| --- | --- | --- |
| `RequestProject/Lattice/Defs.lean` | `dualLattice`, `theta`, `h0`, `h1` | The actual Euclidean lattice invariants |
| `RequestProject/Lattice/Gaussian.lean` | `poisson_gaussian_shift`, `theta_poisson`, `lattice_riemann_roch`, `shifted_theta_le` | Poisson, numerical duality, covolume Euler identity and shifted Gaussian bound |
| `RequestProject/Lattice/GaussianQuotient.lean` | `quotSize`, `bostDefect`, `gaussian_quotient`, `average_lifting`, `smoothing_defect` | Exact Gaussian disintegration and conditional lifting estimates |
| `RequestProject/Lattice/ThetaRows.lean` | `thetaH0`, `thetaH1`, `thetaH2`, `numerical_degree_reversal`, `theta_euler` | The three associated-graded surface theta channels, including finite torsion |
| `RequestProject/Lattice/DeligneRR.lean` | `relative_drr`, `absolute_drr_degree` and related algebra | Numerical deductions; its header explicitly distinguishes these from coherent Picard-groupoid isomorphisms |

For `A=H^0(X,L)`, `F=H^1(X,L)_fr`, `T=H^1(X,L)_tors`, the existing surface quantities are

$$
 h^0_\theta=h^0(A),\qquad
 h^1_\theta=h^1(A)+h^0(F)+\log\#T,\qquad
 h^2_\theta=h^1(F).
$$

This is the intended arithmetic-base/relative-cohomology convolution at the numerical level. Price's lattice `h^1` is not a new surface `h^1`, and the fact that his lattice theory has no nonzero degrees >=2 does not remove the project's existing surface `h^2`.

The GitHub history of `Defs.lean` returns the 1 October imported snapshot above; `ThetaRows.lean` was also fetched at that revision and has the same blob SHA as the inspected current main file. Thus the user's correction about the starting infrastructure is confirmed by source history, not merely terminology.

The inspected `ThetaRows` theorem is explicitly a theorem about metrized rows and their numerical dual partners. It is not, by its statement alone, numerical exactness for every geometric localization triangle. This is a statement-level distinction, not a claim that the project has no higher cohomology.

The new deductions below should be added as consumers of these definitions. The reviewed files do not expose the entire six-term Price sequence in the form below; this is not an exhaustive assertion that no related lemma exists anywhere in the repository.

## 2. What Price supplies, precisely

Source [P] was read in the primary PDF, including page images for its rank definitions, lattice category, resolution theorem and explicit formulas.

- Definition 2.1 defines numerical exactness using nonnegative successive alternating sums.
- Definition 2.2 defines a numerical delta-functor as functions on objects satisfying those exactness inequalities.
- Sections 4 and 8 give a left-exact numerical rank on lattice morphisms, with `rk(g f) <= min(rk(f),rk(g))`.
- Definitions 7.5–7.9 and Proposition 7.13 specify the metric category: morphisms are norm-nonincreasing; exact lattice sequences have the subspace and quotient metrics and saturated kernel.
- Theorem 10.14 constructs an effaceable numerical delta-functor on lattices.
- Theorem 11.5 and Poisson identify its values with the EXISTING formulas `h0(L)=log Theta_L(1)` and `h1(L)=h0(L#)`, with higher lattice degrees zero and Euler characteristic `-log covol(L)`.
- Remark 10.15 explicitly permits proving the six-term inequalities directly from the formulas. We can use that shorter route instead of implementing every tight resolution first.

A numerical delta-functor is not literally a long exact sequence of vector spaces, nor does it assert a canonical scalar rank for every induced higher-degree geometric morphism. The numerical zig-zag lemma has epsilon-additivity hypotheses; the tight-resolution limiting procedure is part of the proof, not something that can be dropped when replacing its resolutions by arbitrary complexes.

Published theorems may be retained as explicit mathematical inputs while they are not in Lean. That is different from assuming the new Parshin estimate. Conversely, a source theorem about free Euclidean lattices must not silently erase torsion from an arithmetic complex: Price's categorical cokernel is the torsion-free quotient by the saturated image. The project already has explicit log-cardinality terms precisely where this distinction matters.

## 3. Question 1: what makes the original proof work?

Let `f:Y -> B` be a semistable fibration of complex curves, with smooth projective total surface, fibre genus g and base genus b. Write S for the bad-fibre set, D=f^{-1}(S), U=Y-D, s=#S.

### 3.1 A functorial Hodge-sector statement

The extreme sector

$$
W=H^{2,0}(Y)\oplus H^{0,2}(Y)
$$

has dimension `2p_g(Y)`. Restriction to D kills this sector because the boundary degree-two cohomology has type (1,1). This uses compatible Hodge structures and the actual restriction map, not only a dimension count.

### 3.2 Localization turns it into a subquotient

The exact sequence

$$
H_c^2(U,\mathbf C)\xrightarrow{j}H^2(Y,\mathbf C)
\longrightarrow H^2(D,\mathbf C)
$$

gives `W subset im(j)`. For `E=j^{-1}(W)` and `N=ker(j)`,

$$
0\to N\to E\to W\to0,
\qquad 2p_g(Y)\le b_c^2(U).
$$

Ordinary dimension needs no preferred integral splitting and no bound on a lifting operator.

### 3.3 The ambient quantity is bounded independently

Parshin's Lemma 1 gives

$$
b_c^2(U)\le 2g(2b+s)+3.
$$

Its ingredients are compact-support Euler characteristic, duality, and Leray over the punctured base. The relative H1 local system has rank 2g. A finite-cell description of the base gives a bounded number of cochain coordinates, and vector-space dimension ignores the sizes of the monodromy entries.

### 3.4 The size is related to the geometric target

For the elliptic proof, `chi(O_Y)<=p_g(Y)-b+1` and `12chi(O_Y)=Delta`. In the nonisotrivial case `b_c^2(U)<=2(2b+s)-1`. Combining gives

$$
\Delta\le12s+6(2b-2)+18.
$$

This is the second-method coefficient in Parshin's table, not the stronger Kodaira–Spencer coefficient. For higher genus, relative Riemann–Roch and Noether translate a Hodge-size bound into a relative canonical self-intersection bound. Parshin's Remark 4 lists a weaker Hodge-method coefficient `6g` under its stated hypotheses. The coefficient 3 belongs to the stronger Miyaoka–Yau input and is not a prerequisite for trying the Hodge route.

**Dependency chain:** actual localization + Hodge-boundary annihilation -> size comparison -> independent Leray/cochain bound -> RR/Noether translation. Equality formulas alone do not replace the two inequalities, but numerical exactness can replace the appropriate ordinary-dimension steps.

## 4. Direct numerical refinement: the defect is a connecting rank

All lattices in Sections 4–8 are free Euclidean lattices. An admissible exact sequence means

$$
0\longrightarrow N\longrightarrow E\xrightarrow{q}W\longrightarrow0
$$

with subspace metric on N and quotient metric on W. Define `h(L)=log Theta_L(1)` and `h1(L)=h(L#)` using the repository's existing functions. Put

$$
\beta=h(N)+h(W)-h(E).
$$

### Proposition 4.1 — direct duality formula and universal bound

$$
\boxed{
\beta=h^1(N)+h^1(W)-h^1(E),\qquad
0\le\beta\le\min\{h(W),h^1(N)\}.
} \tag{4.1}
$$

**Proof.** The shifted-theta bound, applied to the fibres of q, gives `beta>=0`, exactly as in `gaussian_quotient`. Covolumes multiply in the admissible sequence. Subtract the three lattice Riemann–Roch formulas to obtain the equality with the h1 expression. The dual sequence is admissible and starts with an isometric integral injection `W# -> E#`. Hence `h1(W)<=h1(E)`, yielding `beta<=h1(N)`. Finally N embeds isometrically into E, so `h(N)<=h(E)` and `beta<=h(W)`. This proof only needs Poisson, the actual dual exact sequence, and lattice inclusion; it does not require the full ranked-category theorem.

At temperature t, the same statement holds with `h_t(L)=log Theta_L(t)` and `h_t^1(L)=log Theta_{L#}(1/t)`. Equivalently scale all metrics by sqrt(t). The dual sequence exchanges temperature t with 1/t and has the same beta.

### Proposition 4.2 — all six inequalities at once

The successive alternating sums of

$$
h(N),h(E),h(W),h^1(N),h^1(E),h^1(W),0,\ldots
$$

are

$$
h(N),\quad h(E)-h(N),\quad\beta,\quad
h^1(E)-h^1(W),\quad h^1(W),\quad0,0,\ldots.
$$

Every term is nonnegative by the preceding argument. This directly recovers Price's numerical exactness for this lattice sequence. In particular, beta is exactly the numerical rank occupying the connecting position from h0(W) to h1(N). No actual vector space or additional connecting morphism is asserted by this interpretation.

Thus the earlier defect was not an unexplained failure of arithmetic cohomology. It is an existing cohomological correction:

$$
\boxed{h(W)\le h(E)-h(N)+h^1(N).} \tag{4.2}
$$

If the kernel dual-theta tail is epsilon, (4.1) gives the averaged bound `beta<=log(1+epsilon)` without requiring epsilon<1. The existing `smoothing_defect` remains useful because it also bounds every individual fibre's lifting ratio. A small average defect is weaker than that pointwise conclusion.

For an actual graph-incidence sequence we may combine results, rather than replace the graph theorem:

$$
\boxed{\beta_\Gamma(t)\le
\min\{\tfrac12\log\tau(\Gamma),\ h_t(W),\ h_t^1(N)\}.} \tag{4.3}
$$

The graph bound can be far stronger when the kernel's dual mass grows with the edge lengths. No universal kernel-tightness hypothesis is required if the graph estimate applies.

## 5. A further result: a torsion-aware arithmetic cochain bound

This is a finite-dimensional deduction, intended to approximate the role of the classical cochain-size bound. It is not a claim that an arbitrary geometric adelic complex already has the finite model and metrics specified here.

Let

$$
C^{q-1}\xrightarrow{d_{q-1}}C^q\xrightarrow{d_q}C^{q+1}
$$

be a complex of finite-rank free integral lattices with given Euclidean metrics. Set

$$
Z=\ker d_q,\quad B=\operatorname{im}d_{q-1},\quad
\widetilde B=Z\cap\operatorname{span}_{\mathbf R}B.
$$

Let `T=tilde B/B`, a finite group, and `H_fr=Z/tilde B` with the actual quotient metric. Thus `H^q(C)=Z/B` has torsion T and free quotient H_fr. Define

$$
p^0(H^q(C))=h(H_{\rm fr})+\log\#T.
$$

This is the same free-plus-torsion convention already used in the project's theta rows.

### Proposition 5.1 — weak cochain estimate

If the preceding differential has operator norm at most one, then

$$
\boxed{
 p^0(H^q(C))\le h(C^q)+h^1(C^{q-1}).
} \tag{5.1}
$$

No torsion-freeness of H^q is assumed.

**Proof.** Apply (4.2) to the admissible sequence

$$
0\to\widetilde B\to Z\to H_{\rm fr}\to0.
$$

It yields

$$
h(H_{\rm fr})\le h(Z)-h(\widetilde B)+h^1(\widetilde B)
=h(Z)+\log\operatorname{covol}(\widetilde B).
$$

Covolumes here are in the span of B. Since `#T=[tilde B:B]`, adding log#T gives

$$
p^0(H^q(C))\le h(Z)+\log\operatorname{covol}(B)
=h(Z)+h^1(B)-h(B). \tag{5.2}
$$

The map `d_{q-1}:C^{q-1}->B` is surjective as an integral map and is contractive with B's subspace metric. Its adjoint gives an injective contractive integral map

$$
B^\#\hookrightarrow(C^{q-1})^\#.
$$

Indeed its values are integral by the trace/evaluation pairing, it is injective because the original map is onto the real span, and its norm is at most one. Injection plus contraction gives `h1(B)<=h1(C^{q-1})`. Also `h(Z)<=h(C^q)` by isometric inclusion, and `h(B)>=0`. Substitution in (5.2) proves (5.1). Zero-rank cases use covolume one and theta mass one.

The sharper expression (5.2) should be retained when cancellation is useful. The coarser (5.1) is only a sufficient estimate.

### Proposition 5.2 — explicit noncontractive correction

Let `n_{q-1}=rank_Z C^{q-1}` and choose any

$$
A\ge\max\{1,\|d_{q-1}\|\}.
$$

Then

$$
\boxed{
 p^0(H^q(C))\le h(C^q)+h^1(C^{q-1})+n_{q-1}\log A.
} \tag{5.3}
$$

**Proof.** Rescale the source lengths by A, leaving its integral group unchanged, so the differential becomes contractive. If L is a rank-n lattice, Poisson gives

$$
\Theta_{L/A}(1)
=A^n\operatorname{covol}(L)^{-1}\Theta_{L^\#}(A^2)
\le A^n\Theta_L(1).
$$

Therefore `h1(A C^{q-1})<=h1(C^{q-1})+n_{q-1}log A`. Apply (5.1) with the rescaled source. The rescaling is charged in the displayed bound; it does not modify the physical Hodge metric of the target.

These statements also hold at any common temperature after scaling the complex. They do not give a theta size to a p-adic vector space; a genuine integral lattice with its real metric must first be identified.

### Interpretation

The arithmetic analogue of “cohomology is bounded by cochains” is available, but includes a dual cochain term and differential norm. The previous diagnosis that arithmetic ranks alone cannot control torsion was correct; the stronger suggestion that there is no appropriate cochain bound was not.

For `[Z --m--> Z]` with fixed unit metrics, `p0(H^1)=log m`. Formula (5.3) charges exactly the possible scale through `log A=log m`, in addition to the fixed theta terms. If the source has norm m, the map is contractive and that same cost is carried by h1 of the source. Thus the example supports the corrected inequality rather than obstructing numerical cohomology.

This estimate applies directly to a chosen finite Hermitian model. It does not assert model-independence of its right side. For an upper bound it is enough to construct ONE geometric model whose right side is controlled and whose cohomology metric is the required Hodge metric, or to prove and charge a comparison with that metric. Proving a universal higher-dimensional numerical derived functor is not a prerequisite for this use.

## 6. Two boundaries of the rank shortcut

### 6.1 Rank of a quotient map is not automatically size of its target

Price's rank of q is

$$
\operatorname{rk}_\theta(q)=h(E)-h(N)=h(W)-\beta.
$$

Thus `rk(q)<=h(E)` does not by itself imply `h(W)<=h(E)`. The missing term is exactly the numerical connecting rank beta, not a logical contradiction with Price.

If the actual Hodge inclusion `i:F->A` factors as `j u` through a supported lattice C, and both factors are morphisms in the contractive lattice category, then

$$
h(F)=\operatorname{rk}_\theta(i)
\le\operatorname{rk}_\theta(j)\le h(C)
$$

when i is injective. This is a useful route. But an algebraic or rational factorization does not supply a contractive integral u. A bound `||u||<=M` yields instead the elementary estimate `h(F)<=h(C)+rank_Z(F)log max(1,M)`, with finite denominator/index costs if appropriate. These are geometric estimates on the original map.

The old example `q_n(x,y)=x+ny` remains a valid warning: its quotient has length scale `(1+n^2)^(-1/2)`, and its kernel's h1 grows like `0.5log(1+n^2)`. Numerical exactness accounts for that growth. It does not rule out an adelic construction.

### 6.2 An exact Hermitian complex need not be raw theta-rank acyclic

Take `E=Z^2` with norm

$$
\|(a,b)\|^2=(a-\tfrac12 b)^2+b^2.
$$

Let N be the first coordinate, and let W be the quotient by N. Both endpoint lattices are standard Z; inclusion and quotient are contractive, with the admissible metrics. The integral three-term complex

$$
N\longrightarrow E\longrightarrow W
$$

is acyclic. Nevertheless `beta=2h(Z)-h(E)>0`: the b=1 fibre is a nonintegral translate of Z, whose Gaussian sum is strictly smaller than the unshifted one; every other fibre is at most its product value.

Using the raw rank-cohomology definition `h_bullet^q=nul(d_q)-rk(d_{q-1})`, the last degree has

$$
h_\bullet^2=h(W)-\operatorname{rk}_\theta(q)=\beta>0,
$$

while the earlier two values are zero. Thus this raw construction is not invariant under arbitrary algebraic quasi-isomorphisms. This is consistent with Price: his lattice invariants are obtained via his controlled resolution/limiting construction, not by declaring arbitrary acyclic complexes numerically invisible.

This does not refute the project's row invariants or their ordinary coherent meaning. It specifies why one must not apply Price to any Cech, mapping-cone or adelic presentation and call the result automatically the same theta hypercohomology. For the present programme, a theorem for the actual finite diagram, its prescribed harmonic metrics and explicit defects is sufficient; no wholesale replacement of the architecture is required.

## 7. Question 2: which arithmetic analogues are actually missing?

The corrected inventory is as follows.

| Classical ingredient | Arithmetic tools already present or available | Precise remaining task |
| --- | --- | --- |
| Cohomological size and numerical exactness | Existing h0/h1, theta rows, Poisson, Price | Expose the required diagram-level consequences using the same definitions; do not rebuild the scalar theory |
| Global compact support/localization | Existing Artin–Verdier/Selmer constructions and adelic descent notes | Attach the correct metric/coherent realization and actual local conditions to the same global restriction map |
| Hodge realization and duality | Original coherent/de Rham objects, harmonic metrics, trace/Serre work, published p-adic comparisons | Identify the arithmetic counterpart of the total-degree-two Hodge contribution and prove its boundary-annihilation/lift statement |
| Passage to an image or subquotient | Price rank/connecting inequalities and the bounds above | Verify integral saturation, quotient-versus-Hodge metric and operator norms, including any comparison defects |
| Leray/ambient estimate | Numerical cochain bound (5.3), graph estimate, finite-index and analytic donors | Produce a boundary-controlled metrized presentation or an equivalent numerical Leray estimate for the ACTUAL supported object |
| Translation to canonical height/self-intersection | Existing theta Euler, determinant and RR/Noether infrastructure | Consume the exact normalized geometric comparison without inventing a new remainder metric |

The complex fibre of an arithmetic surface is a curve. Its relative Hodge filtration cannot simply be renamed `H^{2,0}` of a complex surface. The candidate must involve the arithmetic base/coefficient system and the correct total degree. This is a precise realization problem; it does not imply that no relevant cohomology exists.

An irrational real Hodge subspace need not meet the integral lattice in a full lattice. Retain the existing soft/filtered realizations or construct a genuine coherent-lattice comparison; do not introduce rationality by fiat.

The project's existing torsion terms must survive every step. In the finite coefficient or lattice-free part, exactness must be stated in the correct category. Integral comparison theorems cannot be replaced by rational period-ring isomorphisms with the torsion forgotten.

Established compact-support p-adic comparison theorems remain legitimate external inputs to the mathematical diagram. They do not assume the new height inequality. General foundational reimplementation may stay off the engineering critical path without removing these maps from the architecture.

## 8. Question 3: after assembly, what precisely is the missing step?

There are two connected geometric certificates, not an undefined request for a new “arithmetic dimension.”

### 8.1 Hodge-to-supported comparison with its actual metrics

Let F_X be the independently defined Hodge lattice/realization whose size enters the desired height. The actual boundary map and Hodge inclusion must be constructed. In compatible complexes, a lift is encoded by a real/integral comparison homotopy satisfying `r i=d h+h d`, with integral torsion and denominator obstructions retained.

The approved global ideal-indexed system and compact-support/Selmer comparison supply the setting. Neither a field named `hodgeLift` nor definition of F_X as the kernel of r proves the intended geometric identification. A full universal Hodge theory is not required; one valid comparison for the declared class can be enough.

### 8.2 A boundary-controlled metrized presentation

Let `C_X` be an actual finite integral model of the supported realization in the relevant degree q, with its specified metrics. The right side

$$
\mathcal M_q(C_X)=
 h(C_X^q)+h^1(C_X^{q-1})+
 n_{q-1}\log\max(1,\|d_{q-1}\|)
$$

is a concrete sufficient upper bound for `p0(H^q(C_X))`, by Section 5. Thus a precise candidate for the missing Leray estimate is

$$
\mathcal M_q(C_X)+\mathcal E_{\rm cmp}(X)
\le d\left(\alpha_g B^*(X)+\gamma_g d_K+C\right). \tag{8.1}
$$

Here the comparison cost is an explicitly computed sum of actual metric/index terms, not a definition by the target height. `B*` is the allowed full finite thickness plus the archimedean Faltings delta with a fixed genus-dependent shift if necessary to make it nonnegative. For example the preceding note records `delta_F+2g log(2pi^4)=24J_theta+2phi>=0`. This note does not change that normalization or remove delta from the permitted data.

The termwise estimate (8.1) is sufficient, not necessary. It may discard important cancellations. A sharper filtered, signed Euler, or graph/component bound is equally acceptable if proved on the same realization. No assertion is made that separate absolute bounds for every cochain term are always the optimal route.

### 8.3 Conditional reduction to the height

For clarity, suppose a free Hodge lattice F_X has rank r over O_K and an independently proved isometric determinant identification `det F_X ~= lambda^a`, a>0. Suppose the geometric comparison proves

$$
h(F_X)\le p^0(H^q(C_X))+\mathcal E_{\rm cmp}(X).
$$

If the determinant comparison itself has a norm defect, include its correctly signed contribution explicitly in the error budget instead of claiming it is an isometry.

Poisson and the trace-discriminant normalization give

$$
a h_\lambda
=\frac{h(F_X)-h^1(F_X)}d+\frac r2d_K
\le\frac{\mathcal M_q(C_X)+\mathcal E_{\rm cmp}(X)}d+\frac r2d_K.
$$

Consequently (8.1) yields

$$
h_\lambda\le\frac{\alpha_g}{a}B^*(X)
+\frac{\gamma_g+r/2}{a}d_K+C/a. \tag{8.2}
$$

This is the numerical assembly, now explicitly proved under the stated geometric comparisons. The power a and rank r are determined by the geometry, not adjustable parameters. No actual Hodge-to-compact-support embedding with these properties is claimed to have been constructed here.

Using `12h_lambda=w+B-4g log(2pi)`, (8.2) gives a finite-thickness self-intersection estimate with boundary coefficient `12alpha_g/a-1`, up to the fixed genus shift and the displayed field term. A coefficient-3 result asks for alpha_g/a<=1/3. The first Hodge-route result need not meet that target: any justified weaker finite coefficient in a specified nontrivial higher-genus class would be progress.

**The remaining theorem is therefore a quantitative arithmetic Hodge–Leray comparison: the original Hodge contribution must be accessible inside the supported realization, and a model-dependent or invariant numerical estimate for that SAME realization must be bounded by the allowed data.** Price and the existing lattice library supply the numerical mechanics; they do not independently construct this particular geometric model or establish (8.1).

## 9. What changes in the assessment of Claude's latest note?

The inspected latest relevant note is [Claude's 30 October diagnosis](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/836bc45a415764c15a1510502196f27423c01e52/docs/Parshin/NOTE_2026-10-30_WHAT_IS_STILL_MISSING_FOR_PARSHIN.md).

Keep these points:

- RR/Noether equality and a lower bound on w do not alone prove an upper bound.
- The permitted archimedean term is delta_F; the programme is not an unstated reduced-conductor claim.
- Genus one is a full-thickness calibration; higher genus contains the new inequality.
- The sharp coefficient 3 is not forced by a Hodge-only strategy.
- Local graph and conductor estimates need an actual global comparison before they can be summed into the desired conclusion.

Refine these points:

- The obstruction is not that the Hodge side has numerical size while all arithmetic analogues on the other side can only have rank. Price provides a genuine numerical calculus, and the project already implements its theta values. Finite Galois-cohomological Euler formulas also concern cardinalities, though they do not automatically bound an individual global term.
- The old quotient-monotonicity no-go does not prohibit numerical exactness. It predicts a nonzero connecting term, now identified as beta and bounded by h1 of the kernel.
- There is a concrete cochain upper bound, not only abstract equality or lower-bound information. What remains is geometric control of its inputs and their compatibility with the desired Hodge metric.
- Reimplementing a general p-adic Hodge library, or building a general theta theory again, is not the next step. Use narrow established inputs and prove the actual comparison and estimates.

## 10. Question 4: technical difficulty or architectural issue?

The best diagnosis is **a realization and quantitative-comparison problem within an already viable architecture**. It is not a demonstrated architectural impossibility, and not merely a final Lean rewrite either.

1. **Finite numerical algebra:** largely available. Proposition 4.1, the six-term inequalities, and the weak cochain estimate are proved mathematically here from existing ingredients. Packaging them in Lean is ordinary mathematical formalization, not a need for a new invariant.
2. **Geometric attachment:** actual lattices, compatible metrics, local conditions, saturation, and the Hodge-boundary map have to be identified. Some parts may be demanding comparison proofs; their status must be checked on the concrete diagram rather than inferred from broad terminology.
3. **Uniform estimate:** proving (8.1) or an appropriately sharper signed/filtered version in the declared class is a substantive geometric theorem. Price's abstract tight resolutions do not produce a uniform boundary-sized model at zero cost. If geometric kernels are tight, h1 is small; otherwise graph bounds or other estimates may control the actual connecting contribution without tightness.
4. **Statement choice:** recovering the sharp Miyaoka–Yau coefficient is a further quantitative strengthening. It should not be confused with the existence of any nontrivial Hodge-derived inequality.

It is an architectural error to forget metrics/torsion and then expect theta invariance under arbitrary algebraic quasi-isomorphisms. The correction is to retain and compare that data on the actual diagram, not to abandon the project. Conversely, identifying the correct diagram does not automatically bound its global metric size.

## 11. Concrete next actions and acceptance criteria

### Numerical implementation without rebuilding

Reuse `Lattice/Defs`, `Gaussian`, `GaussianQuotient`, and `ThetaRows`. The natural next consumer lemmas are the direct dual-defect identity, its universal upper bound, the six-term partial sums, and the torsion-aware finite-complex bound. Suggested names, NOT claims of existing declarations, are:

- `bostDefect_le_h1_kernel`;
- `bostDefect_eq_dual`;
- `theta_six_term_numerical_exact`;
- `theta_cohomology_le_cochains_with_torsion`.

The original geometric quotient/dual map must be produced in any specialized consumer. Supplying the final beta inequality as a field would defeat the point. The actual graph theorem remains useful as a sharper alternative bound.

### First geometric deliverable

For one declared semistable higher-genus class, specify the supported realization and the Hodge object, and write the exact integral diagram with its metrics. Produce the actual comparison or exhibit its remaining obstruction. Identify which finite cochain terms, dual terms and norm factors in (5.3) arise from graph, component and global pieces. Do not call an abstract symbolic C_X a completed construction.

Then attempt a bound for those actual quantities using the permitted full finite and archimedean data, retaining cancellations where the termwise weak estimate is too coarse. This is a sharply defined arithmetic analogue of Parshin's Leray step. The original ideal-filtered system, trace/codifferent normalization and Quillen/Noether translation remain in use.

### Regression tests

- Primitive quotient x+ny: numerical exactness holds; beta can grow and is paid by kernel h1.
- Half-integral shear: exact algebraic complex, positive raw rank-cohomology defect; reject automatic quasi-isomorphism descent.
- Multiplication by m: retain log m torsion and the operator norm or source-dual metric cost.
- Irrational Hodge sector: do not replace it by a full rational lattice that does not exist.
- Graph bridge and loop: do not infer that zero incidence defect means zero thickness or bounded ambient metric.
- Genus-one Noether: a calibration, not evidence for a new higher-genus upper bound.

## 12. Source and verification ledger

**Primary mathematical sources read in this refinement**

[P] Thomas McMurray Price, *Numerical Cohomology*, Algebraic Geometry 4 (2017), 136–159; [arXiv:1509.05797v2](https://arxiv.org/abs/1509.05797v2). Definitions 2.1–2.2, 4.14–4.17, 7.5–7.13; Sections 8–10; Theorems 10.14 and 11.5; Remark 10.15. The PDF page images were checked to resolve inequality symbols and the cutoff k>=2, which are imperfectly parsed in text.

[Pa] A. N. Parshin, *On the application of ramified coverings in the theory of Diophantine equations*, Math. USSR-Sbornik 66 (1990), 249–264; [primary scan](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&option_lang=rus&paperid=1608&what=fullteng). Printed pp.253–255, especially Remark 4, Lemma 1, and the second method of Theorem 1, were checked in page images. The original estimates and their scope are kept distinct from the proposed arithmetic transfer.

**Project sources**

[Initial] [1 October import](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/2777471f40eb178f82870062970658610d6c4ed6); `Defs.lean` history and `ThetaRows.lean` at that revision.

[Main] [Pinned lattice directory](https://github.com/ChangweiZhou/arithmetic-cohomology/tree/ebf5dd54181dd79c9b51484058c8e41057255f02/RequestProject/Lattice). Source bodies were inspected; no fresh build was performed.

[Adelic] [Adelic construction and graph estimate](ADELIC_PARSHIN_CONSTRUCTION_AND_SKELETAL_BOUND_2026-10-29.md).

[Metric] [Refined comparison and metric budget](ADELIC_PARSHIN_REFINED_COMPARISON_AND_METRIC_BUDGET_2026-10-30.md). Its use of theta/Green/Quillen normalizations is retained, but this note corrects any reading that makes coefficient 3 a prerequisite or treats new scalar theta definitions as missing.

[Claude] The pinned latest relevant note is linked in Section 9. No later relevant Claude note was present at the inspected branch head.

**Verification distinction:** Sections 4–6 contain complete paper-level finite-dimensional arguments. A numerical spot check gave beta approximately 0.01273775721 for the half-integral unit shear, agreeing with strict positivity; the proof does not rely on that floating-point value. No new Lean certification, general numerical spectral sequence, canonical higher-dimensional theta delta-functor, or arithmetic Parshin theorem is claimed.

## Final answer to the four questions

1. The classical proof combines functorial Hodge-boundary annihilation, localization, dimension/rank exactness, an independently bounded Leray/cochain description, and RR to translate back to geometry.
2. The numerical invariants and a suitable lattice exactness calculus are NOT missing. What needs verification/construction is their realization on the actual global adelic Hodge-localization diagram with its prescribed integral structures, torsion and metrics, followed by numerical Leray/ambient control.
3. After the numerical algebra is assembled, the remaining step is a boundary-controlled metrized presentation or equivalent signed/filtered estimate for the same supported object, together with the actual Hodge comparison. Formulae (5.3) and (8.2) make the reduction concrete.
4. This is not an architectural failure caused by real-valued dimensions. It is an already well-specified numerical framework whose geometric attachment and uniform estimates still contain substantive work. Do not rebuild the framework; prove the comparison and estimate that the original Parshin argument needs.
