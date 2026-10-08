# Genus-3 mixed two-node cover: finite graph, character ranks, and conditional Quillen/RR ledger

**Research calculation / formalization handoff — 2026-10-08.**  This is a mathematical calculation and a reproducible finite-network verification, **not** a Lean theorem and **not** a constructed semistable maximal-2-cover of curves. The spectral and arithmetic comparisons in §6 are explicitly conditional. Checkpoint inspected: `ChangweiZhou/arithmetic-cohomology`, branch `codex/parshin-ramification`; earlier checked results `PrymCommonCover/BoundaryGraphs.lean`, `PrymSeparatingRR/Pipeline.lean`, `PrymOneNodeBosonization/NodeRR.lean`, and `PrymTripodGreen`.

## 1. Base graph and the proposed maximal-2-cover graph

Let `Γ_{x,y}` have two vertices A and B with genus weights `q(A)=q(B)=1`, one loop of length `x>0` at A, and one bridge of length `y>0` from A to B. Hence `b₁(Γ)=1`, `g(Γ)=3`, and its weighted canonical vertex divisors are `K(A)=3`, `K(B)=1`.

Write the proposed 64-element deck group as `G=H_A ⊕ H_B ⊕ <τ> ⊕ <σ>` with `H_A=H_B=(F₂)²`. Here `τ` is the inertia at the nonseparating node and `σ` is its complementary graph monodromy. Construct the following *finite polarized metric graph*:

- Eight vertices `A(s,u)`, `s∈F₂, u∈H_B`, of genus weight **5**.
- Sixteen vertices `B(s,v)`, `s∈F₂, v∈H_A⊕<τ>`, of genus weight **1**.
- For each sheet `s`, all 32 edges of the complete bipartite `K_{4,8}` from `A(s,u)` to `B(s,v)`, each of length `y`. Across both sheets there are 64 bridge-type edges.
- For each `u∈H_B`, eight parallel edges between `A(0,u)` and `A(1,u)` of length `x/2`. There are 32 loop-type edges in total.

The A-genus five is the expected genus of a degree-eight cover of an elliptic component with total ramification eight at the two node branches (Riemann–Hurwitz: `2g_A-2=8`). The B-genus one corresponds to an unramified degree-four cover of an elliptic component. These are **motivations and proposed geometric identifications**, not a proof that the algebraic maximal-2-cover specializes to this graph.

The combinatorial genus is proved by counting:

```
vertices = 8 + 16 = 24
edges = 32 + 64 = 96
b1 = 96 - 24 + 1 = 73
sum vertex genera = 8·5 + 16·1 = 56
g_cover = 73 + 56 = 129 = 64·(3-1)+1.
```

The A-vertex valence is 16 and K(A)=2·5−2+16=24. The B-vertex valence is 4 and K(B)=2·1−2+4=4. The total K-weight is 8·24+16·4=256. The proposed harmonic projection has local degree eight at each A and four at each B; loop edges carry expansion factor two and bridge edges factor one, giving generic degree 64 in each base direction.

**Two degeneration limits:** as `y→0`, each K₄,₈ sheet contracts to a single vertex of genus 49, leaving 32 edges of length `x/2`: the repo's nonseparating banana model. As `x→0`, each eight-edge A-to-A bundle contracts to a genus-17 vertex, leaving a K₄,₁₆ graph with four genus-17 and sixteen genus-1 vertices: the repo's separating model. Thus both previously checked graphs occur as limiting cases of this proposed graph.

## 2. Exact Green calculation

The 24×24 conductance Laplacian has:

- 64 bridges, conductance `1/y` each;
- four A-to-A vertex pairs, with eight edges of conductance `2/x` each, so total pair conductance `16/x`.

Use parity `s=±` across the two sheets, and constant/traceless components across the four A-indices and eight B-indices. The nonzero Laplacian spectrum decomposes into:

- B-traceless eigenvalue `4/y`, multiplicity 14;
- A-traceless even eigenvalue `8/y`, multiplicity 3;
- A-traceless odd eigenvalue `8/y+32/x`, multiplicity 3;
- symmetric uniform eigenvalue `12/y`, multiplicity 1 (plus the single global constant zero mode);
- the two eigenvalues of the positive matrix

\[
M_- = \begin{pmatrix}8/y+32/x&-\sqrt{32}/y\\-\sqrt{32}/y&4/y\end{pmatrix},
\qquad \det M_-=128/(xy).
\]

Let `G=L⁺` be the *counting-measure* Moore–Penrose pseudoinverse. A calculation from these blocks gives the diagonal entries

\[
d_A=G_{A,A}=\frac{x}{256}+\frac{31y}{576}+\frac{3xy}{64(x+4y)},\quad
 d_B=G_{B,B}=\frac{x}{256}+\frac{17y}{72}.
\]

The A-to-B same-sheet entry is `x/256-y/288`. Consequently, the two types of edge-endpoint effective resistance are

\[
R_0=\frac{x(x+16y)}{64(x+4y)}\quad\text{(A--A loop-type edge)},
\qquad R_1=\frac{y(11x+38y)}{32(x+4y)}\quad\text{(A--B bridge-type edge)}.
\]

Resistance means `r(v,w)=Gvv+Gww−2Gvw`, and is independently computed from the *actual finite 24-vertex Laplacian* in the supplied Python verifier.

## 3. Exact theta, tau, epsilon and sharp negative defect

With canonical weights K(A)=24,K(B)=4, the **ordered** theta is `Σ_{v,w}K(v)K(w)r(v,w)`. The finite-network calculation gives

\[
\boxed{\theta_{\rm cover}(x,y)=\frac{128(4x^2+151xy+396y^2)}{x+4y}.}
\]

For tau we use the standard edge-interpolation energy formula for resistance to a fixed reference vertex p:

\[
\tau=\frac14\sum_e\left[
\frac{(r(u,p)-r(v,p))^2}{\ell_e}+\frac{\ell_e}{3}\left(1-\frac{r(u,v)}{\ell_e}\right)^2\right].
\]

Substitution of the solved finite Green kernel and resistance values yields

\[
\boxed{\tau_{\rm cover}(x,y)
=\frac{241x^2+1312xy+2568y^2}{192(x+4y)}.}
\]

For polarized metric genus 129, the standard electrical epsilon expression is `epsilon=(512/129)tau+theta/258`, giving

\[
\boxed{\epsilon_{\rm cover}(x,y)=\frac{8(337x^2+4936xy+12072y^2)}{387(x+4y)}.}
\]

The cover node volume is `δ_cover=16x+64y`. For the base `τ_base=x/12+y/4`, `theta_base=6y`, `epsilon_base=2x/9+5y/3` and `δ_base=x+y`. Define the intrinsic **graph defect**

\[
T(x,y)=(\delta+\epsilon)_{\rm cover}-64(\delta+\epsilon)_{\rm base}.
\]

The **new finite-network identity** is

\[
\boxed{T(x,y)=-\frac{8(891x^2+4088xy+2856y^2)}{129(x+4y)}<0\quad(x,y>0).}
\]

It can be reorganized as

\[
T(x,y)=-\frac{2376}{43}x-\frac{1904}{43}y
+\frac{1520xy}{129(x+4y)}.
\]

The positive interaction term shows that defects are **not simply additive in the two node lengths**. Nonetheless the strict quantitative bound

\[
\boxed{T(x,y)+\frac{1904}{43}(x+y)
=-\frac{8x(177x+518y)}{129(x+4y)}<0}
\]

holds throughout the positive mixed cone.

Boundary checks:

- `y=0`: `theta=512x`, `tau=241x/192`, `epsilon=2696x/387`, `T=-2376x/43`, matching the repo's nonseparating banana calculation.
- `x=0`: `theta=12672y`, `tau=107y/32`, `epsilon=8048y/129`, `T=-1904y/43`, matching the repo's separating K₁₆,₄ calculation.

## 4. Sixty-three nontrivial character toric-rank census

The finite graph has deck group `G=(F₂)^6`. Let a character χ have restrictions `χ_A`, `χ_B`, `χ_τ`, `χ_σ`. Its graph chain spaces have one bridge-edge orbit always; the loop-edge orbit survives iff `χ_τ=0`; A vertices survive iff `χ_A=0` and `χ_τ=0`; B vertices survive iff `χ_B=0`.

As the cover graph is connected, for every **nontrivial** character,

\[
\boxed{
 b_{1,\chi}=1+\mathbf1_{\chi_\tau=0}
   -\mathbf1_{\chi_A=0,\chi_\tau=0}
   -\mathbf1_{\chi_B=0}.}
\]

Enumeration gives exactly:

| Rank `b_{1,χ}` | Nontrivial χ count |
|---:|---:|
| 0 | 9 |
| 1 | 36 |
| 2 | 18 |

The trivial character contributes graph b₁=1. The total is `1 + 36 + 2·18 = 73`, as required. Conditional on actual equivariant stable Hodge realization and regular frames, the nontrivial determinant Hodge log profile is `36 log L`, and the sum of rank-three symmetric-square source determinant norms has log profile `108 log L`. This is a new *conditional analytic prediction*, **not a proof of the Hodge metric from the finite chain complex**.

## 5. Distinguishing intrinsic cover defect from character-sector anomaly

Write `a₁` for the base Quillen unsquared log norm, `a₂` for the bicanonical target, and `a_η` for the 63 root Quillen logs. For a one-parameter smoothing whose normalized node lengths are `xL` (loop) and `yL` (bridge), de Jong's base graph asymptotic and the usual Hodge cancellation give the conditional **linear coefficients**

\[
a_1\sim (11x/108+2y/9)L.
\]

Suppose the extending *metrized* DRR relations are the correct ones, all individual RR errors are `O(1)`, the 32 loop-ramified labels each have vertical log `-xL/4+O(1)`, and there is no additional bridge vertical term. Then

\[
\begin{aligned}
\sum_\eta v_\eta&=-8xL+O(1),\\
a_2&=\frac{35x+204y}{108}L+O(1),\\
\sum_{\eta\ne0}a_\eta&=\frac{29x+168y}{12}L+O(1),\\
Q_{\rm sectors}:=a_1+\sum_\eta a_\eta&=(68x/27+128y/9)L+O(1).
\end{aligned}
\]

**Separately** the intrinsic cover graph profile gives

\[
Q_{\rm intrinsic}=\Bigl[64(11x/108+2y/9)+T(x,y)/12\Bigr]L+O(1).
\]

Hence the *candidate intrinsic-to-character metric anomaly* has coefficient

\[
\boxed{A_{\rm intrinsic-sector}(x,y)=\frac{T(x,y)}{12}+4x
=-\frac{2(117x^2+992xy+2856y^2)}{387(x+4y)}<0.}
\]

For `y=0` this gives `-26x/43`; for `x=0`, `-476y/129`. The difference between `T/12` and the actual sector candidate is the loop ramification correction `+4x` (plus any unbounded RR/model error not covered by the hypotheses).

The actual corrected packet *after the vertical subtraction* is

\[
\boxed{\operatorname{Cost}_{\rm corrected}
=\left(\frac{31}{108}x-\frac59 y\right)L+O(1)
=\frac{31x-60y}{108}L+O(1).}
\]

The raw packet before vertical correction is

\[
\operatorname{Cost}_{\rm raw}=-\frac{71x+420y}{756}L+O(1).
\]

Although `T(x,y)<0` **for all** positive `x,y`, the corrected cost switches sign at `31x=60y`:

- `(x,y)=(2,1)`: `T<0` but corrected cost `=+L/54+O(1)`.
- `(x,y)=(2,2)`: `T<0` but corrected cost `=-29L/54+O(1)`.

Both use **integral** normalized node thicknesses, with even loop length convenient for the degree-two admissible cover smoothing. Thus strict negativity of this graph defect alone cannot imply a uniformly favorable sign for the corrected BMY packet.

This last observation is a no-go for that *direct inference*, **not** a disproof of an independent global arithmetic estimate or of the BMY conjecture.

## 6. Exact scope and outstanding proof obligations

**Proved/reproduced in this handoff:** all rational finite-graph formulas for the explicitly defined 24-vertex network, graph genus and canonical weights, character rank enumeration, symbolic correction identities. They have six independent numerical finite-Laplacian cross-checks and exact algebraic assertions in `verify_genus3_mixed_graph.py`.

**Not proved:** existence of the actual family of genus-3 curves with its maximal mod-2 cover specializing to the proposed mixed graph; smooth/singular cover component monodromy and ramification model; actual period-map and Quillen estimates for the 129-genus cover; actual equivariant Hodge/spectral decomposition with correct stable frames; bounding the 63 individual metrized RR errors and finite lattices (especially at 2); the global arithmetic BMY height inequality. A genuine intrinsic-to-sector isometry is not supplied by merely subtracting *two independently hypothesized* log profiles.

**Recommended next mathematical falsification test:** realize the mixed graph as an admissible cover (or locate a missing inertia/edge expansion); if that succeeds, construct the actual intrinsic-to-sector metric comparison and check the candidate rational function `A_intrinsic-sector(x,y)`. A discrepancy reveals an unaccounted metric or root normalization; agreement confirms that the strict negative graph defect is not an extra independent RR saving.

## Reproduction

`python verify_genus3_mixed_graph.py`

Requires `sympy` and `numpy`, not Sage or Lean. It constructs the actual 24×24 weighted graph Laplacian and Moore–Penrose pseudoinverse for several positive rational node lengths, computes all resistances and tau/theta directly, and checks them against the symbolic closed formulas. It also checks the exact boundary-limit values, strict-sign decomposition, all 64 graph character ranks and conditional RR algebra.
