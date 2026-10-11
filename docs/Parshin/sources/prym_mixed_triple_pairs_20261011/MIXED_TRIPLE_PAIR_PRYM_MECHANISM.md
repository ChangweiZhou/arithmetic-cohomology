# Continuing the existing Ciani-to-genus-three mechanism: a new mixed-cluster Prym calculation

**Research scope:** the original upper-bound goal remains the Arakelov self-intersection \(\bar\omega_{\mathrm{Ar}}^2\). No assertion about the admissible \(\bar\omega_a^2\), Gross–Schoen heights, Betti-rank lower bounds, or a completed universal BMY bound is made.

**Provenance:** This note *continues*, rather than replaces, the work in `prym_pair_detection_iteration.tex`, `prym_pair_boundary_iteration.tex`, `prym_mixed_packet_iteration.tex`, and `prym_triple_cluster_iteration.tex` (all dated 6 October 2026). Those manuscripts already established the 6-direction two-Prym multiplication detector, ordinary multi-node surjectivity of a four-Prym packet, and exact stable row/column corrections and selected failures for a single three-point cluster. The open mixed local test identified in the fourth note was **one isolated triple plus a disjoint pair**. This note treats that case and also two independent external pairs.

## 1. The precise new local theorem

Let \(R\) be a complete DVR with residue characteristic different from \(2\), uniformizer \(\pi\), and valuation \(v\). Assume a sufficiently large residue field for the stated distinct residue classes (unramified extension permitted). Consider

\[
C_K: y^2=\prod_{i=1}^8(x-a_i),\qquad
  a_i=r^2b_i\ (i=1,2,3),\quad v(r)=n>0.
\]

The three \(b_i\) have pairwise unit differences; \(a_4,\ldots,a_8\in R^\times\). Among these five external roots, all reductions have multiplicity at most two. Thus there may be **zero, one, or two disjoint paired residue clusters**, of *arbitrary independent depths* \(k_1,k_2\); different residual clusters are unit-separated, and no external residual value is zero.

Retain exactly the **fixed four Prym classes** of the 6 October papers:

\[
I_1=\{1,2\},\quad J_1=\{1,3,4,5\},\quad
I_2=\{3,6\},\quad J_2=\{2,3,4,5\}.
\]

**Theorem (mixed triple/pair stable unit minor, with the geometric frames of the earlier papers).** The actual stable bicanonical multiplication packet attached to these four Pryms is surjective. In fact one six-column minor of its stable matrix, using only the three blocks \(I_1,J_1,I_2\), is a unit. Thus

\[
  \operatorname{coker}(M_{\mathrm{st}})=0,
  \qquad\operatorname{Fitt}_0\operatorname{coker}(M_{\mathrm{st}})=R.
\]

The source curve has one separating node of thickness \(n\), and each external colliding pair contributes one nonseparating node of thickness \(2k_i\):

\[
  \delta_1(C/R)=n,\qquad \delta_0(C/R)=2\sum_i k_i.
\]

These are **local geometric and lattice results**, not a global bound on \(\bar\omega_{\mathrm{Ar}}^2\). The geometric realization of the Prym Hodge lattices uses the same explicit double-cover and odd-residue-characteristic degree-two pullback/norm comparisons already invoked in the preceding manuscripts; the new step is the mixed-cluster matrix and the proof that the earlier bases survive the extra ordinary nodes.

## 2. Explicit selected six-column determinant

Write \(\Omega=(dx)^2/y^2\), and let \(f_S(x)=\prod_{i\in S}(x-a_i)\), \(q_{ij}=f_{\{i,j\}}\). Take these **actual columns of the old packet**, in order:

\[
 q_{12}\Omega,\quad xq_{12}\Omega,\quad x^2q_{12}\Omega,
 \quad f_{J_1^c}\Omega,\quad q_{36}\Omega,\quad y\Omega,
 \qquad J_1^c=\{2,6,7,8\}.
\]

For a triple cluster, the earlier note identified the actual stable target basis as

\[
  (r^2,x,x^2,x^3,x^4,y)\Omega.
\]

None of the three source Pryms above has a factor double cover containing all three inner roots. Consequently the selected source Hodge bases acquire **no powers of** \(r\) (the 6 October weight-table cases \(k=1,2\)). A simple external pair collision also does not rescale the usual \(dx/z\) Hodge forms on its nodal factor curves.

The raw even \(5\times\!5\) coefficient determinant factors **over the universal integer polynomial ring** as

\[
 \det M_{\mathrm{raw}}
 =-(a_1-a_6)(a_1-a_7)(a_1-a_8)(a_2-a_3)(a_2-a_6).
\]

The last, odd column is the identity in the \(y\) row. The stable target basis changes the first even row by \(r^{-2}\), giving

\[
\boxed{
\det M_{\mathrm{st}}
 =-(b_2-b_3)(a_1-a_6)(a_1-a_7)(a_1-a_8)(a_2-a_6).
}
\]

Every factor on the right is a unit. Importantly, the determinant contains **no difference between two external roots**. Thus it remains a unit when any one or two disjoint external pairs collide to *arbitrarily high* depth.

The factorization follows without elimination algorithms: quotient \(R[x]_{\le4}\) by \(q_{12}R[x]_{\le2}\); the quotient has rank two, evaluated at \(a_1,a_2\) after passing to the fraction field. The extra columns are \(g=f_{J_1^c}\) and \(q_{36}\). Since \(g(a_2)=0\), the evaluation minor factors. The apparent division by \(a_2-a_1\) cancels exactly; the resulting formula is a polynomial identity over \(\mathbb Z[a_1,\ldots,a_8]\) and therefore remains valid integrally.

## 3. Why the added nodes do not invalidate the previous stable frames

The triple cluster has local equation \(UV=r\) (up to a unit) after the explicitly given tame double-cover normalization. The normalized elliptic tail is \(w^2=\overline G(0)\prod_{i=1}^3(z-\bar b_i)\); the other component is the arithmetic-genus-two double cover \(v^2=x\overline G(x)\), where \(G=\prod_{j=4}^8(x-a_j)\).

At each external colliding pair \(a_i,a_j\), all other branch factors are units in that residue disc. After a unit square-root change the completed equation becomes

\[
  UV=-\frac{(a_i-a_j)^2}{4}\cdot(\mathrm{unit}),
\]

so the node is nonseparating of thickness \(2v(a_i-a_j)\). The discs of these nodes are disjoint from the triple-cluster attachment. The triple-cluster node remains separating with thickness \(v(r)\).

Near the separating node, the earlier stable frame proof uses local dualizing generator \(\theta=dV/V\). The six coefficients of \((r^2,x,x^2,x^3,x^4,y)\Omega\) in \(\theta^2\) are

\[
 4U^2/H^2,\ 4/H^2,\ 4V^2/H^2,\ 4V^4/H^2,\ 4V^6/H^2,\ 4V/H.
\]

These remain regular because \(G(0)\) is a unit, *even if some roots of* \(G\) *collide away from zero*. Near the added ordinary nodes, the raw double-cover adjunction gives the usual regular bicanonical sections, without additional vertical rescalings.

On the special fiber, the main component (possibly nodal) has arithmetic genus two, and the elliptic tail has genus one. The five restrictions \(x\Omega,x^2\Omega,x^3\Omega,x^4\Omega,y\Omega\) span the main \(H^0(\omega_D^2(2P))\) of dimension five, while \(r^2\Omega\) supplies the independent regular elliptic-tail section. The matched quadratic residue condition has codimension one in dimensions \(5+2\), giving rank six. Independence and Nakayama identify the stable target basis. This uses the same elementary two-chart dualizing construction as the isolated-triple paper, now noting the outer ordinary nodes are disjoint.

The three selected Prym factors are double covers with **only ordinary double-root collisions** in their factor branch polynomials; none has a three-root cluster in a single factor. Over odd residue characteristic, the old bases \(dx/z\), \(x\,dx/z\) (when the factor has genus two) remain actual dualizing Hodge bases across several disjoint nodes. The fixed-degree power-of-two pullback/norm comparison is an integral isomorphism at these odd places. Consequently no unrecorded column factor enters the selected six columns.

**Caveat:** these stable-model comparisons are paper-level arguments using precisely the same geometric inputs as the earlier Prym papers. The separate symbolic checker verifies the raw/stable matrix identities and unit minors but is not a scheme-theoretic proof of those inputs.

## 4. Why this follows the three original constraints — and where it stops

1. **Target is unchanged.** The requested output is an *upper bound* on the true Arakelov \(\bar\omega_{\mathrm{Ar}}^2\); no term involving Yuan's \(\bar\omega_a^2\) has been substituted for it. No new global upper bound is claimed here.
2. **Existing savings mechanism, not a new black box.** The same finite collection of Prym blocks and the same integer Fitting/minor mechanism supply an actual stable **unit minor**, even when a separating tail and up to two nonseparating nodes coexist. There is zero local determinant-index cost in this stratum. This extends the previous *finite lattice* step, without introducing new abelian quotients or invoking an external height theorem.
3. **Do not confuse local savings with the height theorem.** Unlike Ciani's three elliptic quotients, the two-dimensional Pryms are **not** factors of a fixed-degree isogeny onto the genus-three Jacobian. Therefore the unit determinant does not give \(h_F(J)\le\sum h_F(P_S)+O(1)\), nor a global bound for \(\bar\omega_{\mathrm{Ar}}^2\). What is still needed, and cannot be assumed, is a signed upper metric comparison on the determinant line of the multiplication packet that yields an independently controlled upper estimate for the actual Hodge height. Merely calling this term an \(O(1)\) error would repeat the earlier mistake.

The next *specific* investigation should keep the same Prym packet and test its metrized determinant on **one explicit rational one-parameter nonhyperelliptic smoothing of the above stable stratum**, with finite model costs from this theorem already zero. One must calculate the actual Hodge/Quillen metric change, not replace it by a DGH height lower bound or a Gross–Schoen identity.

## 5. Verification and limits

`verify_mixed_triple_pairs.py` checks the universal five-by-five factorization with SymPy and **1,386 exact DVR regressions**, across residue characteristics 5, 7, 11, triple depths 1–3, exterior pair depths 1–3 and 1–2, and all 26 patterns (zero, ten single pairs, fifteen double-pair partitions) wherever residue field cardinality permits. Every tested normalized stable selected determinant is a unit.

**Not checked or claimed:** characteristic two, nested or overlapping external clusters, arbitrary stable genus-three boundary strata, uniformly bounded adelic packet norms, a Ciani-style fixed-degree Jacobian isogeny in the generic case, or a full \(\bar\omega_{\mathrm{Ar}}^2\) upper bound. There is no new Lean build and no GitHub write in this iteration.
