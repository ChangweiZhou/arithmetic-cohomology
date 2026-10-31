# Dolbeault vertical localization: exact finite kernels and a sharper theta reduction

Date: 31 October 2026.

**Status:** paper-level deductions from the project's stated foundations, with explicit proofs and reproducible finite-dimensional checks. This is not a Lean verification receipt, a claim of literature novelty, or a proof of the global arithmetic Parshin inequality. No Lean sources are changed. Standard geometric foundations and the actual metric normalization remain explicit inputs.

**Base snapshot:** `codex/parshin-branch` at `e2855893fff859d8159a9eae33247ccdc04b8805`. The manuscript's C.01–C.10, geometric realization packet, localization paragraph, and T.01–T.06 were reread. The latest relevant Claude branch still pointed to `836bc45a415764c15a1510502196f27423c01e52` when checked. This work does not merge another branch.

This continues the [Price/theta note](PRICE_EXISTING_THETA_AND_PARSHIN_FOUR_QUESTIONS_2026-10-31.md), but starts with the ORIGINAL integral-to-Dolbeault mapping fibre. It does not construct a competing compact-support theory.

## 0. Results and their scope

The following parts of the proposed programme can be proved now:

1. Vertical coefficient localization gives a triangle of the existing Dolbeault mapping fibres. Its cohomology sequence is strictly exact between the actual compact/finite groups.
2. For the codifferent coefficient, the degree-two localization map has **exactly** the kernel `H^1(D,L0|D)`. Its character dual is the actual inclusion `H^0(omega) -> H^0(omega(D))`.
3. For a reduced split nodal subcurve, this finite kernel is computed by component genera plus graph cycles; the torsion in the OTHER cohomological degree is computed by disconnectedness. For a thickened vertical divisor there is a linear maximum-multiplicity bound.
4. The primal and dual theta changes add to the logarithm of the exact index. There is no unidentified archimedean metric loss in this particular vertical comparison.
5. The finite-complex bound can be sharpened from `rank(source)*log operator norm` to the sum of logarithms of the expanding singular values, and the unused source kernel can be removed.
6. For the ACTUAL Hodge target, its polarity gives a still simpler sufficient estimate: bound the dual theta size of degree one of a geometric two-term model, with its harmonic comparison. The known finite index enters with a MINUS sign.

These statements complete a relative finite-boundary calculation. They do not bound the absolute global Hodge size by boundary data. Section 9 identifies the remaining estimate on a concrete, existing model rather than an unspecified new Hodge object.

## 1. Geometric and metric conventions

Let `S=Spec O_K`, `d=[K:Q]`, and let `f:X -> S` be projective, flat, regular and semistable, with geometrically connected fibres of genus g. All statements involving an arbitrary line L use the manuscript's foundations F.01. For the specialization to the Hodge target use

$$
f_*O_X=O_K,\qquad R^1f_*O_X\text{ finite locally free of rank }g.
$$

These hold for the stated nodal, geometrically reduced and connected family; see [S1]. An arbitrary model outside these hypotheses must retain the possible torsion and base-change correction.

Write `omega=omega_{X/O_K}`, `c=d_K^{-1}` for the codifferent IDEAL (not the normalized discriminant number), and

$$
L_0=f^*\mathfrak d_K^{-1},\qquad
\Lambda=H^0(X,\omega),\qquad M=H^1(X,L_0).
$$

Use the fixed conjugation-invariant harmonic metrics and the trace/Serre normalization in the manuscript. The same convention counts all complex embeddings. A later comparison with Faltings's precise Arakelov normalization must use the existing normalization donor; this note does not identify differently normalized metrics by name.

The original compact-polarity complex is

$$
\mathcal C(L)=\operatorname{Fib}\bigl(P_L\longrightarrow D_\infty(L)\bigr),
\qquad P_L\simeq R\Gamma(X,L).
$$

In the existing cochain signs it has terms `P^0`, `P^1 plus D^0`, `D^1`, with differentials `(d_P,-u0)` and `(u1,dbar)`. Functorial comparisons are made in compatible complexes (or their enhanced derived category), not by assigning arbitrary cones in a bare triangulated category.

The manuscript proves, under F.01,

$$
H^0_{\rm cmp}(X,L)=0,\quad
0\to A_\infty/A\to H^1_{\rm cmp}(X,L)\to T_L\to0,\quad
H^2_{\rm cmp}(X,L)=F_\infty/F,
$$

where `A=H^0(X,L)`, `T_L=H^1(X,L)_tors` and `F=H^1(X,L)_fr`. These are compact Hausdorff groups. Character duality is

$$
H^i_{\rm cmp}(X,L)^\wedge\simeq H^{2-i}(X,L^\star),
\qquad L^\star=L^{-1}\omega f^*\mathfrak d_K^{-1}.
$$

In particular `L0^star=omega`, so

$$
\boxed{H^2_{\rm cmp}(X,L_0)^\wedge=\Lambda,
\qquad h^2_\theta(X,L_0)=h^0_\theta(\Lambda).} \tag{1.1}
$$

The compact torus and its discrete character lattice are not being identified with each other. Formula (1.1) uses precisely the existing two polarities and their numerical duality.

## 2. Vertical localization of the original mapping fibre

Let D be an effective vertical Cartier divisor, and write `L_D=L|D`. Give `L(-D)` the metric obtained from L by the canonical isomorphism at infinity; equivalently the canonical section of the vertical divisor has norm one in this identification. No independent rescaling is allowed.

### Theorem 2.1 — the actual relative triangle

There is a natural triangle

$$
\boxed{\mathcal C(L(-D))\longrightarrow\mathcal C(L)
\longrightarrow R\Gamma(D,L_D)\longrightarrow\mathcal C(L(-D))[1].} \tag{2.1}
$$

**Proof.** The Cartier sequence
`0 -> L(-D) -> L -> i_*L_D -> 0` induces a triangle of original coherent complexes. Since D has empty archimedean fibre, its analytic realization is zero, while the first two analytic realizations are canonically the same Dolbeault complex. Thus the analytic row is the triangle `D_infinity(L) --id--> D_infinity(L) -> 0`. Taking mapping fibres of the natural map between the two rows yields (2.1). One may choose compatible resolutions to make the square commute on the nose; a different compatible choice is related by the project's existing comparison homotopies. The usual cone construction and its signs suffice; no new compact-support theory is used.

The boundary complex is a finite-cohomology object in degrees 0 and 1. Coherent H2 of D is zero because D is a proper scheme of dimension one over an Artinian ring. The resulting sequence is

$$
\begin{aligned}
0\to H^0(D,L_D)&\to H^1_{\rm cmp}(L(-D))\to H^1_{\rm cmp}(L)\\
&\to H^1(D,L_D)\to H^2_{\rm cmp}(L(-D))\to H^2_{\rm cmp}(L)\to0.
\end{aligned} \tag{2.2}
$$

The maps come from the original coefficient maps and the compatible Dolbeault comparison. On cohomology they are continuous maps between compact Hausdorff groups (including finite groups). Their images are closed and their quotient-to-image maps are homeomorphisms. Thus (2.2) is strictly exact at the COHOMOLOGICAL level. This is not a general claim that all unreduced Frechet cochain maps are automatically strict.

### Scope: relative coefficients, not an unproved j_! identification

The construction retains the divisor and its multiplicity. It is not asserted to equal an ordinary `R Gamma_c(X-D, -)` depending only on the open complement. For example, F_v and 2F_v have the same complement, but their maps in (2.2) have different finite kernels, computed below. This is compatible with the project's ideal-indexed approach. Any further comparison with logarithmic/geometric compact supports has to preserve the intended extra coefficient data.

## 3. Exact kernel and Hodge lattice, with no unspecified lifting map

Put

$$
M_D=H^1(X,L_0(-D))_{\rm fr},\quad
T_D=H^1(X,L_0(-D))_{\rm tors},\quad
Q_D=H^1(D,L_0|_D),\quad
\Lambda_D=H^0(X,\omega(D)).
$$

### Theorem 3.1 — exact degree-two finite correction

There are canonical exact sequences

$$
\boxed{0\to M_D\to M\to Q_D\to0,} \tag{3.1}
$$

$$
\boxed{0\to Q_D\to H^2_{\rm cmp}(X,L_0(-D))
\longrightarrow H^2_{\rm cmp}(X,L_0)\to0,} \tag{3.2}
$$

and, by character duality,

$$
\boxed{0\to\Lambda\to\Lambda_D\to Q_D^\wedge\to0.} \tag{3.3}
$$

In particular,

$$
\boxed{[\Lambda_D:\Lambda]=\#H^1(D,L_0|_D).} \tag{3.4}
$$

**Proof.** Coherent localization gives
`H1(X,L0(-D)) -> M -> Q_D -> 0`. The first map is an isomorphism over K. Its kernel is finite; since M is torsion-free, this kernel is exactly T_D. Passing to the free quotient gives (3.1). On the common archimedean vector space the map is the identity after scalar extension, so its compact realization is
`M_infinity/M_D -> M_infinity/M`, with kernel `M/M_D=Q_D`. This proves (3.2) using the original C.07 model. Alternatively, in (2.2) the group H1_cmp(L0) is a connected torus and has zero image in the finite group Q_D. Natural trace duality identifies the character maps with `Lambda -> Lambda_D`, proving (3.3).

An additional coherent description follows from
`0 -> omega -> omega(D) -> omega(D)|D -> 0`: since H1(X,omega) is torsion-free, the finite H0 of the last sheaf maps to zero in H1(X,omega). Hence

$$
\Lambda_D/\Lambda\simeq H^0(D,\omega(D)|_D).
$$

This agrees with (3.3) by the Cartier adjunction/trace pairing. It is not an unrelated comparison between abstract modules of equal size.

**Consequence.** For this particular vertical coefficient triangle, all degree-two compact classes lift, and the complete integral cost is an explicitly known finite group. There is no remaining Hodge-annihilation hypothesis for this map and no need to choose short individual integral lifts. A different filtered/logarithmic Parshin diagram must still be distinguished from this one.

### The other degree: torsion is retained, not dropped

Let

$$
\mathfrak a_D=\prod_v\mathfrak p_v^{n_v},\qquad
n_v=\max_{C\subset X_v}\operatorname{mult}_C(D),
$$

with n_v=0 away from the support. Since every regular semistable fibre is reduced, a global base function vanishes along D exactly when its v-adic valuation is at least n_v. Thus

$$
H^0(X,L_0(-D))=\mathfrak a_D\mathfrak d_K^{-1}.
$$

The coherent sequence gives

$$
\boxed{0\to\mathfrak d_K^{-1}/\mathfrak a_D\mathfrak d_K^{-1}
\to H^0(D,L_0|_D)\to T_D\to0.} \tag{3.5}
$$

The degree-one compact sequence is also exact:

$$
0\to H^0(D,L_0|_D)\to H^1_{\rm cmp}(X,L_0(-D))
\to H^1_{\rm cmp}(X,L_0)\to0.
$$

In particular, log#H0(D) need not equal log N(a_D): the difference is precisely log#T_D. Disconnected and nonreduced boundaries can contribute this term.

## 4. Reduced nodal boundaries: an actual graph/component calculation

Work at one finite place v, with residue field k of order q. Suppose D is a nonempty reduced union of components of the regular semistable fibre, and assume for this formula that the selected normalization components are geometrically connected, all nodes and branches are k-rational (split case). Let Gamma_D be its possibly disconnected dual graph, including self-loops. Let c_D be its number of connected components and g_i the genera of its smooth normalization components. Set

$$
g_D=\sum_i g_i+b_1(\Gamma_D),\qquad
b_1(\Gamma_D)=|E|-|V|+c_D.
$$

### Theorem 4.1 — the exact finite local contribution

$$
\boxed{\#Q_D=q^{g_D},\qquad\#T_D=q^{c_D-1},
\qquad[\Lambda_D:\Lambda]=q^{g_D}.} \tag{4.1}
$$

**Proof.** The normalization sequence is

$$
0\to O_D\to\bigoplus_i\nu_*O_{\widetilde C_i}
\to\bigoplus_{e\in E}k_e\to0.
$$

At a split node, the last map is the difference of the values at the two branches; its exactness follows locally from
`k[[x,y]]/(xy) -> k[[x]] plus k[[y]] -> k`.
Taking cohomology yields

$$
0\to k^{c_D}\to k^{V}\xrightarrow{\delta}k^{E}
\to H^1(D,O_D)\to\bigoplus_iH^1(\widetilde C_i,O)\to0.
$$

The incidence rank is |V|-c_D in every characteristic. Consequently
`dim H1(D,O_D)=sum g_i+b1(Gamma_D)`. The codifferent twist is a one-dimensional base coefficient on k, so does not change these cardinalities. Equation (3.5), with a_D=p_v and H0(D)=k^{c_D}, gives the torsion dimension c_D-1. Finally apply (3.4).

This gives the filtration

$$
0\to H^1(\Gamma_D,k)\to H^1(D,O_D)
\to\bigoplus_iH^1(\widetilde C_i,O)\to0.
$$

The filtration and cardinality are the assertions; a canonical splitting is not claimed. Dually, the finite Hodge-lattice quotient has the component differentials and the graph-residue contribution in the reversed sequence.

For nonsplit fibres retain residue-field degrees and the actual normalization maps. Formula (3.4) and the bounds below remain valid. Do not use an unweighted geometric graph formula over k without descent.

### Genus-three tests

| Boundary in a regular semistable model | c_D | sum g_i | b1 | log index / log q | dim T_D |
| --- | ---: | ---: | ---: | ---: | ---: |
| Full irreducible one-node fibre, normalization genus two | 1 | 2 | 1 | 3 | 0 |
| Only the genus-one component of a separating 1+2 fibre | 1 | 1 | 0 | 1 | 0 |
| Full separating 1+2 fibre | 1 | 3 | 0 | 3 | 0 |
| A reduced exceptional rational chain alone | 1 | 0 | 0 | 0 | 0 |
| Genus-one and genus-two components, disconnected after omitting a rational bridge | 2 | 3 | 0 | 3 | 1 |

An exceptional rational chain therefore contributes no degree-two Hodge-lattice index by itself. This does NOT say that resolving a thick node removes its discriminant contribution. Cotangent-cokernel lengths and the determinant/Quillen normalization are different contributions. Likewise, the finite-field incidence computation here is not automatically the Euclidean lattice incidence sequence to which the earlier spanning-tree theta theorem applies.

## 5. Nonreduced divisors: a linear bound without rebuilding local theory

Write `D=sum_{v,i}n_{v,i}C_{v,i}` on the regular semistable model, and let

$$
m_v=\min_i n_{v,i},\qquad n_v=\max_i n_{v,i},
$$

including coefficient zero for fibre components not in D. Let `a_min=product p_v^{m_v}` and `a_max=product p_v^{n_v}`. Divisor inequalities give

$$
f^*(a_{\min})\le D\le f^*(a_{\max}),
$$

where f*(a) denotes the effective fibre divisor of the ideal. By inclusion of coefficient sheaves and projection formula,

$$
\boxed{\mathfrak a_{\min}^{-1}\Lambda\subseteq\Lambda_D
\subseteq\mathfrak a_{\max}^{-1}\Lambda.} \tag{5.1}
$$

Consequently, writing b_D=log[Lambda_D:Lambda],

$$
\boxed{g\sum_vm_v\log Nv\le b_D
\le g\sum_vn_v\log Nv.} \tag{5.2}
$$

For a full thickened fibre `D=nX_v`, both bounds are equal: `Lambda_D=p_v^{-n}Lambda`, the local quotient has length ng, and
`H1(nX_v,L0)=H1(X,L0) tensor O_{K,v}/p_v^n` locally. Its order is q^{ng}. The degree-zero boundary has length n and T_D=0. These statements follow either from projection formula or from the cohomology of multiplication by a local uniformizer to the n-th power, using the torsion-freeness of M.

One can also prove the upper bound directly from `D<=nX_v`: `H1(nX_v,L0)->H1(D,L0)` is onto because the kernel sheaf has dimension-one support and hence H2=0. Locally, its source is `(O_{K,v}/p_v^n)^g` after choosing a basis.

**Distinguish two multiplicities.** Here n_{v,i} are the coefficients of the CHOSEN boundary divisor on a regular model. They are not the smoothing exponents of the stable nodes. For the reduced whole bad fibre, n_v=1 even if the regular model has a long chain resolving a thick stable node. This relative cohomological comparison does not recover the entire discriminant merely by counting its index.

## 6. Exact theta accounting for the isogeny

Give Lambda and Lambda_D their common harmonic Euclidean metric through the canonical identification at infinity. For t>0 put

$$
C_D(t)=\log\Theta_{\Lambda_D}(t)-\log\Theta_\Lambda(t),
$$

$$
C_D^\vee(t^{-1})=\log\Theta_{\Lambda^\#}(t^{-1})
-\log\Theta_{\Lambda_D^\#}(t^{-1}).
$$

### Theorem 6.1 — finite index is partitioned exactly between the two theta channels

$$
\boxed{C_D(t)\ge0,\quad C_D^\vee(t^{-1})\ge0,
\quad C_D(t)+C_D^\vee(t^{-1})=b_D.} \tag{6.1}
$$

In particular, `0<=C_D(t)<=b_D`, and `C_D(t)->b_D` as t tends to zero and `C_D(t)->0` as t tends to infinity. No monotonicity assertion is needed.

**Proof.** The primal inclusion gives nonnegativity. The dual inclusion is reversed and gives the second nonnegativity. The Poisson identities for two equal-rank lattices in the same metric space have the same temperature factor. Their covolume ratio is exp(b_D), yielding the equality. The limits follow from Poisson and the zero-vector limit of theta.

At t=1 this gives

$$
[h^0(\Lambda_D)-h^1(\Lambda_D)]
-[h^0(\Lambda)-h^1(\Lambda)]=b_D. \tag{6.2}
$$

Equivalently the determinant degree changes by b_D, because the two determinant metrics coincide on the generic fibre at infinity. Thus the finite correction and the theta correction must not be charged twice.

For a reduced split boundary, (4.1) makes the right side exactly `g_D log q`; for a general vertical D, (5.2) supplies the explicit bound. In the project notation,

$$
0\le h^2_\theta(X,L_0(-D))-h^2_\theta(X,L_0)\le b_D.
$$

This is a genuine relative numerical estimate for the original theory. No additional Gaussian lifting defect is required for this finite-kernel torus map: its full-rank character inclusion and the finite index already describe the cost. Other normalization/graph sequences may still have their own Bost defects.

### What this estimate does not say

It bounds the CHANGE in Hodge theta size, not the absolute value. For full fibres, the input and output are explicitly Lambda and a^{-1}Lambda. Relabelling the second as an ambient supported object cannot erase the global information it still contains.

The same calculation shows why `C(L0(-D))` is divisor-sensitive, not automatically an invariant of `X minus supp(D)` alone: replacing a nonempty full fibre D by 2D changes b_D by `g log Nv`. This distinction is part of the ideal-filtered setup, not an objection to it.

## 7. A sharper numerical cochain estimate: pay only for expanding directions

The earlier note proved a cochain bound with a penalty `rank(source) log max(1,||d||)`. That bound is valid but may be unnecessarily expensive. The following refinement uses the same h0, h1 and Poisson definitions.

For an invertible linear map T between Euclidean spaces, let

$$
J(T)=\sum_i\log\max\{1,s_i(T)\},
$$

where the s_i are its singular values. For a general linear map d, use its nonzero singular values, equivalently those of the induced isomorphism from its orthogonal quotient onto its image. The zero map has J=0.

### Lemma 7.1 — spectral theta distortion

If T identifies a lattice L with TL, then

$$
\boxed{h^0(L)\le h^0(TL)+J(T).} \tag{7.1}
$$

**Proof.** Replace T by the positive factor S=(T*T)^{1/2}; orthogonal factors do not change theta. Let S_+ have eigenvalues max(1,s_i). Since S_+^2>=S^2, `Theta(SL)>=Theta(S_+L)`. Poisson gives

`Theta(S_+L) = (det S_+)^{-1} covol(L)^{-1} Theta(S_+^{-1}L#)`.

Because S_+^{-1} is contractive, its dual theta sum is at least `Theta(L#)`. Thus `Theta(S_+L)>=(det S_+)^{-1}Theta(L)`. Combining and taking logarithms proves (7.1).

### Theorem 7.2 — torsion-aware bound using the actual image rank

For a finite Hermitian integral complex near degree q, set

$$
Z=\ker d_q,\quad B=\operatorname{im}d_{q-1},\quad
\widetilde B=Z\cap\operatorname{span}_{\mathbf R}B,
$$

$$
Q=C^{q-1}/\ker d_{q-1},\qquad
\bar d:Q\xrightarrow{\sim}B.
$$

All subspaces have the inherited metric; Q and `H_fr=Z/tilde B` have quotient metrics. The cohomology torsion is `T=tilde B/B`. Then

$$
\boxed{
 h^0(H_{\rm fr})+\log\#T
\le h^0(Z)-h^0(B)+h^1(Q)+J(\bar d).
} \tag{7.2}
$$

In particular this is at most

$$
h^0(C^q)+h^1(C^{q-1})+J(d_{q-1}). \tag{7.3}
$$

**Proof.** Numerical exactness for `0->tilde B->Z->H_fr->0`, together with Poisson, gives

`h0(H_fr)+log#T <= h0(Z)+log covol(B) = h0(Z)-h0(B)+h1(B)`.

The adjoint `bar d*:B# -> Q#` is an isomorphism of integral groups; its singular values are those of bar d. Applying (7.1) gives `h1(B)<=h1(Q)+J(bar d)`. This proves (7.2). Finally Z is an isometric sublattice of Cq, Q# is an isometric sublattice of `(C^{q-1})#`, and h0(B)>=0, proving (7.3).

No smoothness or arithmetic-surface assertion enters this finite-dimensional proof. Torsion is retained exactly. Also

$$
J(d)\le\operatorname{rank}_{\mathbf R}(d)\log\max(1,\|d\|),
$$

which improves on using the full source rank. Formula (7.2) does not charge additional orthogonal source directions in ker(d). For example, adjoining 99 unused source coordinates to multiplication by 7 leaves the refined bound unchanged; the old operator penalty would increase from log 7 to 100 log 7.

This is not a claim of invariance under arbitrary algebraic quasi-isomorphisms. The actual chosen metric complex remains part of the input.

## 8. Apply the correct polarity: the Hodge target needs the dual row

The new cochain inequality controls h0 of cohomology. Our target in (1.1) is h1 of the degree-one coherent FREE row, or equivalently h0 of its character lattice. Do not substitute one for the other.

Let an actual geometric two-term representative

$$
P_D=[P_D^0\xrightarrow{d_P}P_D^1]\simeq R\Gamma(X,L_0(-D))
$$

be equipped with Euclidean metrics. Give `F_D=P_D^1/sat(im d_P)` the quotient metric q. The original geometric harmonic metric h on `M_D=H1(X,L0(-D))_fr` is a separate specified metric. Let

$$
T_{\rm harm}:(F_D,q)\xrightarrow{\sim}(M_D,h)
$$

be the ACTUAL integral cohomology comparison, with no arbitrary scaling, and set `kappa_D=J(T_harm)`.

The dual `F_D#` embeds isometrically into `(P_D^1)#`. Applying (7.1) to the integral adjoint of T_harm gives

$$
\boxed{
 h^0(\Lambda_D)=h^1(M_D,h)
\le h^1(F_D,q)+\kappa_D
\le h^1(P_D^1)+\kappa_D.
} \tag{8.1}
$$

If the chosen finite model's quotient metric is proved to equal the original harmonic metric, kappa_D=0. A purely algebraic quasi-isomorphism does not establish that assertion. The direction of T_harm in the formula is quotient-to-harmonic; reversing it changes which singular values are expanding.

This specialized estimate is often preferable to paying for two full cochain terms. It uses the existing two-term Dolbeault/coherent realization and the polarity appropriate to the Hodge height. The more general estimate (7.2) remains useful for the additional finite, filtered or localization complexes.

## 9. An explicit remaining global estimate, with a favorable finite term

Write `h_lambda=d^{-1} deg_hat(det Lambda)` and `d_K=d^{-1}log|D_K|`. The project normalization gives

$$
h_\lambda=\frac{h^0(\Lambda)-h^1(\Lambda)}d+\frac g2d_K.
$$

Use the exact finite-index identity (6.2) and (8.1). Since h1(Lambda_D)>=0,

$$
\boxed{
 h_\lambda\le
 \frac{h^1(P_D^1)+\kappa_D-b_D}{d}+\frac g2d_K.
} \tag{9.1}
$$

A sharper version retains the additional nonpositive term `-h1(Lambda_D)/d`. All objects in (9.1) now have specified geometric meanings. In particular b_D is computed exactly in Sections 3–5, not guessed or assumed.

Thus one sufficient next theorem, for an explicitly declared class of surfaces, is

$$
h^1(P_D^1)+\kappa_D-b_D
\le d\bigl(\alpha_g\mathcal B(X)+\gamma_g d_K+C\bigr), \tag{9.2}
$$

where `mathcal B` is the allowed full finite-node thickness plus archimedean Faltings delta (with the already recorded fixed genus shift if needed for nonnegativity). A signed or filtered refinement retaining cancellations is equally acceptable. The divisor D, the finite model and its metric must be produced from the geometry; their construction costs cannot be hidden in C.

**Do not lose the minus sign.** b_D is subtracted when returning from Lambda_D to Lambda. Adding it again as an extra positive error wastes a completely known term.

**Do not claim that an arbitrary normal form proves (9.2).** Choosing `P_D^1=M_D` whenever possible makes `h1(P_D^1)` precisely the unknown Hodge theta size again. A useful model must provide independent control through the original geometry, local charts, base, or analytic operators, with their common realization retained.

### A calibration against free gain by thickening

For K=Q and a full fibre twist by p^n, suppose one uses the minimal row M and its dual Lambda. Then the candidate expression becomes

$$
h^1(p^nM)-ng\log p
=h^0(p^{-n}\Lambda)-ng\log p
=-\log\operatorname{covol}\Lambda+h^0(p^n\Lambda^\#).
$$

As n grows, the last term tends to zero; the expression tends to the ORIGINAL arithmetic degree. Thus thickening does not magically manufacture an independent upper bound. The exact index subtraction is correct, but the global metric information is still present in the dual cochain term.

This also explains the present result's scope. The formal vertical lift and its entire finite loss are established here. What remains is a uniform estimate of a concrete dual cochain size and its harmonic comparison, not a missing definition of arithmetic cohomology.

## 10. Relation to the original Parshin proof

The following part of the four-step analogy is now explicit inside the approved framework:

- **Hodge carrier:** the existing `H2_cmp(L0)` has character lattice Lambda, with the project's actual theta duality.
- **Vertical relative lift:** (3.2), derived from the original mapping fibre, is onto, with exactly computed finite kernel. No new vanishing axiom is needed for this particular map.
- **Numerical cost:** (6.1) describes the full finite transition, and (7.2)/(8.1) supplies numerical tools for a geometric model.
- **Leray/ambient bound:** (9.2), or a sharper signed version, is the remaining substantial estimate.

The relative coefficient triangle is not automatically Parshin's entire filtered absolute de Rham localization. Any use of a different logarithmic or compact-support realization has to state and prove that comparison. Nevertheless, it is incorrect to continue listing the current Hodge carrier or this vertical coefficient lift as wholly unconstructed.

The graph and component calculations show what is retained and what is not. Reduced complete bad fibres give `b_D=g sum log Nv`, independent of how many regular-model nodes appear. This is a local relative statement, not a reduced-conductor bound on the absolute height. The full-thickness budget has not been removed from the project. Thick-node cotangent lengths and the archimedean determinant correction remain in their existing geometric roles.

## 11. Implementation targets and checks

No alternative theta definition should be introduced. Consume the existing files:

- `Lattice/ConeAlgebra.lean`, `CompactCohomology.lean`, `CompactDuality.lean` for the cone, strict harmonic model and character comparison;
- `Lattice/Defs.lean`, `Gaussian.lean`, `GaussianQuotient.lean`, `ThetaRows.lean` for the actual theta/Poisson conventions;
- existing coherent, Cartier, trace/Serre and determinant realizations for the actual geometric specialization.

The useful next formal statements are the vertical fibre triangle, the exact finite-kernel specialization, the dual finite-index theta complement identity, and the spectral theta/cochain bound. These are proposed consumers, not declarations claimed already checked in Lean. A symbolic finite group substituted for H1(D,L0) is not the geometric attachment.

The accompanying [regression script](vertical_localization_research/localization_checks.py) uses Python and mpmath. It performs:

- 236 exact finite-field incidence-rank checks on 59 induced subcurve configurations, in characteristics 2, 3, 5 and 7;
- 60 high-precision tests of the primal/dual finite-index theta identity;
- 7 torsion-bearing diagonal cochain/metric tests, including the unused-source-kernel regression.

All passed. The theta complement maximum observed error was approximately `6.14e-91` at 90 decimal-digit arithmetic. After reducing the one-dimensional theta parameter to >=1 by Poisson, the omitted theta tail is at most `5.27e-231`. The tail estimate does not certify floating-point rounding; these numerical tests are not interval proofs. Exact graph tests do not construct an arithmetic surface. The proofs above, rather than numerical sampling, justify the mathematical claims.

The [verification summary](vertical_localization_research/verification_summary.json) records the scope and script hash. Running the script regenerates the fuller case-by-case JSON. No original Lean module, existing note, or other branch is modified by this publication.

## 12. Sources and evidence

**Repository foundations inspected:** `zhou_arithmetic_cohomology.tex` at the pinned Parshin head, especially F.01, C.01–C.10, the geometric realization packet/localization paragraph, and T.01–T.06. Its assertions about actual geometric/harmonic realizations are retained at their stated hypothesis level; inspecting the manuscript or existing algebraic proof bodies is not a fresh geometric Lean certification. The previous [Price/theta note](PRICE_EXISTING_THETA_AND_PARSHIN_FOUR_QUESTIONS_2026-10-31.md) supplies the direct numerical-exactness argument used in Section 7.

**Primary background sources checked in this session:**

- [Stacks, geometrically reduced and connected families, tag 0E1H](https://stacks.math.columbia.edu/tag/0E1H), especially the local freeness and base change of R1 f_*O; [prestable curves, tag 0E6S](https://stacks.math.columbia.edu/tag/0E6S).
- [Stacks, Cartier divisors and invertible sheaves, tag 0C4S](https://stacks.math.columbia.edu/tag/0C4S), for the coefficient sequences, pullbacks and thickening filtration.
- [Stacks, Cartier adjunction, tag 0B4A](https://stacks.math.columbia.edu/tag/0B4A), for the dual restriction-line comparison.
- [Stacks, nodal curves, tag 0C46](https://stacks.math.columbia.edu/tag/0C46), for the local normalization model used explicitly in Section 4.
- [Stacks, distinguished triangles, tag 014P](https://stacks.math.columbia.edu/tag/014P), for the compatible cone formalism.

The numbered theorems in this note are deductions written out here, not assertions that these sources state our precise combined theorem. No novelty or global arithmetic Parshin/BMY result is claimed.

**Bottom line:** a concrete relative localization theorem, its complete finite correction and a sharper numerical reduction are now available on paper within the original theory. The next substantive estimate is (9.2), with the actual model and harmonic comparison supplied by geometry. It is narrower than building another Hodge or compact-support framework, but has not been proved in this note.
