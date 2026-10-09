# Genus 3 — Iteration XIX: a plane-quartic Petri theorem, a complete finite-place classical argument, and a delta-only acceptance gate

**Date:** 8 October 2026, US Eastern. **GitHub read-only:** `ChangweiZhou/arithmetic-cohomology`, branch `codex/parshin-ramification`, latest inspected `a4852ae512ff8872b74a4d74f2eda43508193a4c` (new developments may arrive later). **Scope:** a precisely identified single arithmetic curve. No claim of a general BMY theorem or a new Lean build. We independently reran the XVI and XVII exact test programs from copies; see `finite_repeat.log` and `analytic_repeat.log`.

## 1. The concrete curve and the actual question

Let

\[
F_t(X,Y,Z)=X^4+Y^4+Z^4-XYZ(X+Y+Z)+tX^2Y^2,
\quad t=10031,
\]
\[\mathcal X=V(F_{10031})\subset\mathbb P^2_{\mathbb Z}.\]

We wish to prove \(W(\mathcal X)<3D(\mathcal X)\), where \(W\) is the Arakelov self-intersection of the relative dualizing sheaf and \(D\) is the sum of stable node thicknesses times log residue-field sizes. The definitions MUST be held fixed: it is not an assertion about every genus-three curve, a Gross–Schoen nonnegativity conjecture, or a bare plane-discriminant polynomial.

## 2. New structural lemma: Petri multiplication is an integral isomorphism

**Theorem (standard projective-cohomology argument, spelled out).** Let \(R\) be a ring and let \(\mathcal C\subset \mathbb P^2_R\) be an effective Cartier divisor of degree four whose equation \(F\) is a nonzerodivisor in the fibers. Then
\[
\omega_{\mathcal C/R}\simeq\mathcal O_{\mathcal C}(1),\quad
\pi_*\omega\simeq R\{X,Y,Z\},\quad
\pi_*\omega^{\otimes2}\simeq R\{X^2,XY,XZ,Y^2,YZ,Z^2\}.
\]
Moreover the natural Petri map
\[\mu:\operatorname{Sym}^2\pi_*\omega\longrightarrow\pi_*\omega^{\otimes2}\]
is an isomorphism with determinant \(\pm1\) over \(R\). Hence all Horikawa cokernel lengths **vanish** on this entire locus.

**Proof.** Relative adjunction for the Cartier hypersurface gives \(\omega_{\mathcal C/R}\cong(\omega_{\mathbb P^2_R/R}\otimes\mathcal O(4))|_{\mathcal C}=\mathcal O_{\mathcal C}(1)\). The two sequences
\[
0\to\mathcal O_{\mathbb P^2_R}(-3)\xrightarrow{\times F}\mathcal O(1)\to\mathcal O_{\mathcal C}(1)\to0,
\]
\[
0\to\mathcal O_{\mathbb P^2_R}(-2)\xrightarrow{\times F}\mathcal O(2)\to\mathcal O_{\mathcal C}(2)\to0
\]
and \(H^1(\mathbb P^2_R,\mathcal O(n))=0\) for all \(n\) identify the global sections with the indicated free monomial modules, compatibly with base change. The six products \(X^2,XY,XZ,Y^2,YZ,Z^2\) become the six quadratic coordinate monomials. The representing matrix is the \(6\times6\) identity. QED.

For the particular \(\mathcal X\), these hypotheses follow from flatness of the homogeneous Cartier divisor, discussed below. Consequently **there is no hidden integral Petri index at p=2 or any of the other bad primes**. Smooth hyperelliptic special fibers cannot occur while this stable plane-quartic presentation remains valid: their canonical multiplication map would fail to be an isomorphism.

**Proof status:** the projective-cohomology and adjunction inputs are standard mathematical theorems, and the monomial matrix has been independently generated and checked exactly in `verify_iteration_xix.py`. The geometric specialization is NOT yet a Lean theorem about the actual `\mathcal X`.

## 3. Finite-place model from certificates, WITHOUT Macaulay equality or modular forms

The GitHub XV theorem `homogeneous_critical_candidate_zero` is an all-fields certificate: every nonzero homogeneous critical point in odd characteristic requires divisibility of
\[
N(t)=4t(t+2)Q(t)A(t)^2,\quad Q=16t^2+88t+125,\quad
A=2048t^4-9728t^3+2880t^2+30456t-30375.
\]
The XVI Lean theorem independently certifies every prime factor of \(N(10031)\), every geometric singular point over the algebraic closure of the residue field, and nondegeneracy of the quadratic tangent cones; the subsequent local ideal extension now proves actual \(F\notin\mathfrak m^2\) for every one of the 14 residual points.

The complete list is
\[
\begin{array}{c|c}
p & \text{number of geometric nodes}\ 
\hline
2 & 2\\
7,79,127,1297,1433,1241957 & 1\text{ each}\\
2029,77878579,131159911&2\text{ each}
\end{array}
\]
All 14 are rational in their corresponding residue field. Each node has a nondegenerate tangent cone and regular total-space local ring, as supplied by the new actual-localization Lean certificate. No other singular points exist, including over extension fields.

**Ordinary classical geometric implications (not yet connected in Lean):**

1. Since \(F\) is primitive and has coefficient 1 on \(X^4\), \(\mathcal X\) is a relative effective Cartier divisor of \(\mathbb P^2_{\mathbb Z}\). Its fibers have constant Hilbert polynomial; in particular \(\mathcal X\to\operatorname{Spec}\mathbb Z\) is proper and flat. Fiber genus is \((4-1)(4-2)/2=3\).
2. A plane curve with only finitely many nodes as singularities is reduced. **Every fiber is geometrically irreducible:** a reducible degree-four plane curve has (by Bézout) at least 3 intersections, counted with multiplicity, between any nontrivial partition into two factors. If all singularities are ordinary nodes, each such intersection has multiplicity exactly 1. Our fibers have at most two nodes, a contradiction. The characteristic-zero fiber is smooth by the all-fields critical-point exclusion.
3. At each closed residual node, the ambient local ring is regular of dimension 3; the exact local polynomial has \(F\in\mathfrak m\setminus\mathfrak m^2\). Thus the quotient local ring is regular of dimension 2. Everywhere else the morphism is smooth, so the total space is regular.
4. Every special fiber is nodal and the relative dualizing sheaf \(\mathcal O_{\mathcal X}(1)\) is relatively ample. Therefore this is already a regular **stable** arithmetic genus-three model. The standard étale/complete local characterization of a nodal family gives \(uv=\varpi^n\cdot\mathrm{unit}\) at each node. Regularity of the total space forces \(n=1\); for \(n\ge2\) the local equation belongs to \((u,v,\varpi)^2\). No blow-up, unknown exceptional component, or factor of two is needed.
5. Its finite stable boundary is thus the **actual** node ledger (not an unidentified Macaulay resultant):
\[
D=\sum_{p}n_p\log p =\log N,\quad
N=278537663119442642741297307285782794475636820681644954668.
\]

This discharges the scheme-geometric *mathematical proof* by standard theorems plus actual exact point data, as opposed to assuming `D=log N`. It remains a Lean integration gate. A separate formal theorem is needed to turn the local ideal certificates into the regular stable `ProjectiveSpectrum` object and to identify the boundary line divisor.

## 4. Archimedean input from actual analytic branch contractions

The independent XVII verifier proves the exact rational majorants, not just experimental roots. For \(e=t^{-1/2}\le1/100\), near \(x=\pm1\) put \(y=ez\) and use the center \(z_0=i\sqrt2\). Near \(x=0\) put \(x=eu\) and use the center \(\zeta=(1+i)/\sqrt2\). On the specified closed discs of radius 1/10, the Newton-like maps have Lipschitz bounds \(3/28\) and \(3/8\), mapping the discs strictly into themselves. Banach and the holomorphic implicit-function theorem give **three actual holomorphic graph branches**, with \(F_y\ne0\) and explicit uniform \(F_y\) upper bounds.

Push forward area from two discs of radius \(1/100\) and one of radius \(e/100\). The six ordered products have joint volume \(6\pi^3\cdot10^{-12} e^2\). The already Lean-certified evaluation determinant lower bound gives \(\lvert\det E\rvert>e^2/96\). Andréief gives
\[
\det G_{\rm patch}>\frac{\pi^3}{96^2\cdot10^{12}}e^6
> c\,t^{-3},\qquad c=\frac{3}{1024\cdot10^{12}}.
\]
By the local formula \(\frac i2\int (f\,dx)\wedge\overline{f\,dx}=\int|f|^2dA_x\), the compact Hodge Gram dominates this patch Gram in Loewner order. The integral monomial basis in §2 is \((x\,dx/F_y,y\,dx/F_y,dx/F_y)\), up to a unimodular permutation. Thus for the actual Faltings determinant norm
\[
\det G_{\rm Hodge}>c\,t^{-3},\qquad
h_F(C_{10031})<\frac32\log t-\frac12\log c.
\]

**Proof status:** the exact rational inequalities were rerun. Banach, the holomorphic implicit-function theorem, the change-of-variables of the Hodge integral, and determinant positivity are classical steps with explicit hypotheses; these specific actual graph maps have not yet been Lean-constructed. The calculation uses the correct \(t\to+\infty\) regime, not the unrelated \(t\to0\) plumbing limit.

## 5. New independent delta-only bottleneck: \(\delta_F>-118\) suffices

The **general arithmetic Noether identity** for a regular semistable arithmetic surface over \(\mathbb Z\), in the Faltings Hodge metric and ordinary Arakelov metric, reads
\[
12h_F=W+D+\delta_F-12\log(2\pi)\quad(g=3).
\]
This is a standalone known theorem, **not a conjectural BMY inequality**. We checked the metric \(\frac i2\int\omega\wedge\bar\omega\) against the primary open-access de Jong 2018 paper, §3–4, and the Faltings–Noether identity directly against Wilms's Oberwolfach 2016 note, p.2175. We do not infer any genus-3 BMY from either author's paper.

Combining §§3–4 with Noether:
\[
\begin{aligned}
W-3D
&=12h_F-4D-\delta_F+12\log(2\pi)\\
&<18\log t-6\log c-4\log N+12\log(2\pi)-\delta_F\\
&=: B_{10031}-\delta_F.
\end{aligned}
\]
The precisely computed threshold is \(B_{10031}\approx-131.1969442521045\). **This number is illustrative, not part of the proof.** An elementary rational certificate is enough to obtain the rigorous inequality
\[
\boxed{W-3D<-118-\delta_F(C_{10031}).}\tag{*}
\]
**Rational proof:** the checked polynomial bound \(N\ge2^{26}t^{12}\), the exact Gram constant \(c=3/(2^{10}10^{12})\), \(t\ge10^4\), and \(\pi<4\) give
\[
B_{10031}< -48\log10-6\log3-8\log2.
\]
Now \(\log10>9/4\), \(\log3>1\), \(\log2>1/2\). For explicit \(\log10>9/4\), use \(e<11/4\) and \(\exp(1/4)<13/10\), obtained from the factorial-series geometric-tail majorants \(e<87/32\), \(e^{1/4}\le31/24\). Hence \(\exp(9/4)<(11/4)^2(13/10)=1573/160<10\). The other logarithm inequalities follow from \(e<3\) and integrating \(1/x>1/2\) on [1,2]. Thus
\(48\log10+6\log3+8\log2>48\cdot9/4+6+8/2=118\), establishing (*).

**Consequence: it suffices to independently certify the single-curve numerical inequality**
\[
\boxed{\delta_F(C_{10031})>-118.}\tag{DeltaOnly}
\]
This is far weaker than the **published general bound** \(\delta_F(X)>-2g\log(2\pi^4)\), which for \(g=3\) is approximately \(-31.63\). That general theorem alone would yield approximately \(W-3D<-99.56\), but the key novelty is that one can *replace it entirely* by a single independent certified spectral/theta evaluation on the explicit genus-three curve. This is a viable route if external analytic theorems are to be independently audited rather than trusted wholesale.

### How to certify DeltaOnly without Wilms's theorem

1. Build a certified complex algebraic curve period matrix (interval arithmetic on periods/holomorphic differentials with a symplectic homology basis).
2. Use a rigorously justified Faltings delta representation (via the determinant of the Laplacian, or a theta-integral identity whose proof is separately audited). Bound truncation and quadrature errors, controlling the theta divisor if using log-theta.
3. Produce a machine-checkable rational interval with lower endpoint strictly greater than -118; then apply (*). This numerical computation is **not done in this iteration**. No unverified floating-point delta estimate is presented as proof.

The arithmetic Noether identity remains an explicit known external theorem regardless of which delta proof is chosen. Reproving the Noether theorem is a different, much larger task.

## 6. What this resolves, and what it does not

- The fixed plane model excludes hyperelliptic/Petri special-fiber anomalies **for a structural reason**: the integral multiplication matrix is literally the identity. It is therefore unnecessary to drag Horikawa/\(\chi_{18}\) data into the fixed example.
- The finite boundary has a direct stable-node argument, without requiring any global Macaulay resultant equality, assuming the recorded verified critical/ideal certificates and standard projective geometry.
- A single weak delta inequality, not a genus-three analytic height conjecture, is sufficient to close the bound after the proven Gram patch estimate.
- **Not claimed:** an end-to-end Lean theorem, a new proof of Faltings–Noether, an independent spectral certificate for the one curve, or an all-curves BMY theorem. Generalizing from one plane-quartic locus to all genus-three curves would require new estimates near the smooth hyperelliptic divisor, boundary collisions, and nontrivial integral model changes.

## 7. Next precise Lean targets

**Finite algebra priority:** formalize the relative Cartier flat plane family, projective adjunction, the two exact sheaf sequences, the rank-three/rank-six coordinate identifications, and the literal Petri identity. Connect the 14 existing `LocalizedNodeCotangent` certificates to actual regular local quotients and thickness-one stable nodes. Then identify the actual boundary as `logarithmicNodeLedger`.

**Analytic priority:** formalize the two actual Banach maps and the holomorphic implicit graphs from XVII, their finite pushforward graph measures, the six product-box mass, the Hermitian order comparison and canonical residue forms.

**Independent evidence option:** compute the one-curve δ_F with certified interval errors. The threshold is only `-118`; a proof here avoids relying on Wilms's sharp bound for the final sign. The complete `Noether` identity and Faltings metric convention must still be imported explicitly and audited.

**Do not:** claim general BMY, replace geometric objects by scalar fields assuming their conclusion, or infer all-\(M_3\) results from an open/dominant six-dimensional slice.
