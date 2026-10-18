# From Ciani's three elliptic quotients to intrinsic genus-three Jacobian energy

> **Correction:** See [the erratum on Arakelov versus admissible metrics](ERRATUM_OMEGA_AR_VS_OMEGA_ADMISSIBLE.md). It retracts the proposed height transfer; the elementary graph identities alone do not establish the Arakelov upper bound. These notes are documentation, not Lean-certified results.

**Scope and status (10 October 2026).** Mathematical proof of an intrinsic non-archimedean toric estimate for every semistable genus-three curve; a precise description of what remains to transport this estimate to an upper bound for the **global Faltings height**. This note neither proves nor assumes an arithmetic Bogomolov–Miyaoka–Yau inequality for general genus-three curves. In particular, generic Betti-rank statements are not used as height upper bounds.

## 1. The integral planar-cycle theorem

Let \(C/K_v\) be a smooth genus-three curve with semistable model and connected weighted dual graph \(\Gamma=(V,E)\). Give every edge its normalized node thickness \(\ell_e>0\) (or the corresponding metrized-skeleton length). Write

\[\delta_0(\Gamma)=\sum_{\substack{e\in E\\ e\text{ is not a bridge}}}\ell_e,\qquad r=b_1(\Gamma).\]

Then \(r\le3\), because \(3=\sum_{w\in V}g_w+b_1(\Gamma)\). Every finite graph of first Betti number at most three is planar: a subdivision of \(K_{3,3}\) has first Betti number four and a subdivision of \(K_5\) has first Betti number six, so Kuratowski's nonplanar obstructions cannot occur.

Fix an orientation of the edges and a planar embedding. Let \(c_1,\ldots,c_r\in H_1(\Gamma,\mathbb Z)\) be the oriented boundaries of all bounded faces. These form a **unimodular integral basis** of the cycle lattice: in the cellular chain complex for \(S^2\), the boundaries of all faces have exactly one relation (their oriented sum), and deleting the outer face removes that relation. Every nonbridge edge has coefficient \(0,\pm1\) in each \(c_i\) and occurs in at most two of the \(c_i\). A bridge has zero coefficient in every cycle.

Define the positive definite period (monodromy) matrix

\[Q_\Gamma=(Q_{ij}),\qquad Q_{ij}=\sum_{e\in E}\ell_e c_i(e)c_j(e).\]

**Theorem 1 (universal genus-three tropical simultaneous bound).** There exists a unimodular integral cycle basis with

\[\boxed{\operatorname{tr}Q_\Gamma=\sum_i\sum_e\ell_e c_i(e)^2\le2\delta_0(\Gamma).}\tag{1}\]

The coefficient is **2**, not the naive upper bound 3 from an arbitrary fundamental-cycle basis. There is no division by 2, so this graph theorem is characteristic-independent. It applies equally to semistable reduction at residue characteristic 2.

**Proof.** Exchange the order of summation. Every nonbridge edge occurs in at most two face boundaries; bridge coefficients vanish. Thus \(\sum_i c_i(e)^2\le2\) on nonbridges, and equals zero on bridges. Summing \(\ell_e\) proves (1). □

By Baker–Rabinoff's canonical isomorphism between the skeleton of \(J(C)^{\rm an}\) and \(\operatorname{Jac}(\Gamma)\) as principally polarized tropical abelian varieties, \(Q_\Gamma\) is the actual **toric monodromy pairing** of the Jacobian, expressed in this particular integral basis. Its trace is not invariant under arbitrary \(GL_r(\mathbb Z)\) changes of basis; the theorem asserts the **existence** of a geometrically specified bounded-energy integral frame.

## 2. Pointwise tropical theta control

For \(x\in\mathbb R^r/\mathbb Z^r\), define the intrinsic squared lattice-distance energy

\[E_\Gamma(x)=\frac12\min_{n\in\mathbb Z^r}(x-n)^TQ_\Gamma(x-n).\]

This definition is independent of the integral basis, provided coordinates and \(Q\) are transformed together. Choose representatives \(|x_i|\le1/2\). For each edge, at most two of the coefficients \(c_i(e)\) are nonzero and they have absolute value one. Hence \(|\sum_i x_ic_i(e)|\le1\), while on bridges the sum vanishes. Choosing \(n=0\) in the minimum proves

\[\boxed{0\le E_\Gamma(x)\le\tfrac12\delta_0(\Gamma)\quad\text{for all }x.}\tag{2}\]

This is a **uniform, pointwise theta-energy bound** on the tropical Jacobian. It is strictly stronger in type than merely bounding a trace: it applies simultaneously to all tropical difference points. Writing the (one possible sign-convention) tropical Riemann theta function as

\[\vartheta_Q(z)=\max_{n\in\mathbb Z^r}\{n^Tz-\tfrac12n^TQn\},\]

completion of squares gives the exact formula

\[\vartheta_Q(Qx)=\frac12x^TQx-E_\Gamma(x).\tag{3}\]

The actual non-archimedean Riemann theta function tropicalizes to this construction up to the standard choice of scalar and additive constant (Foster–Rabinoff–Shokrieh–Soto). **Do not** identify (2) with the entire local theta *line-bundle* height without specifying the Raynaud extension, the abelian quotient and the theta-section normalization.

## 3. Optimality of the factor 2 for the face-basis mechanism

Take the planar tetrahedral graph \(K_4\) with four genus-zero vertices. It is the stable dual graph of a totally degenerate genus-three curve: each rational component meets three other components. Embed the graph with one triangular outer face. Give each of the three outer edges length \(\varepsilon\) and each of the three interior spokes length \(L\). The three bounded-face boundaries produce

\[Q=\begin{pmatrix}2L+\varepsilon&-L&-L\\-L&2L+\varepsilon&-L\\-L&-L&2L+\varepsilon\end{pmatrix},\]

with eigenvalues \(\varepsilon,3L+\varepsilon,3L+\varepsilon\). Thus

\[\operatorname{tr}Q=6L+3\varepsilon,\quad\delta_0=3L+3\varepsilon,\quad
\frac{\operatorname{tr}Q}{\delta_0}\longrightarrow2\quad(L/\varepsilon\to\infty).\]

The face-basis coefficient 2 is sharp for this construction. Moreover, its eigenvalue ratio tends to infinity, showing why a **bounded trace does not supply a balanced orthogonal basis or uniform coercivity**.

## 4. Exact comparison to Ciani: what has generalized, what has not

On Ciani, three actual elliptic quotient maps pull back unit Tate-circle forms and yield

\[2\sum_i\ell(E_i)=\sum_e\ell_e\sum_i b_i(e)^2\le4\delta_0(\Gamma).\]

The output \(\sum_i\ell(E_i)\) is the sum of **stable elliptic discriminant lengths**, which can be fed into elliptic modular-discriminant formulas and fixed-degree isogeny height comparison. The new general formula (1) instead controls \(\operatorname{tr}Q_\Gamma\), the integral toric period energy on the **undivided Jacobian**. These are not identical quantities, and one must **not** replace \(\sum_i\Delta_{E_i}\) by \(\sum_v\operatorname{tr}Q_v\log Nv\) inside a Faltings-height inequality without proving a separate transfer theorem.

The universal geometric data suitable for transfer are Yuan's metrized pullback

\[j^*\bar\Theta=2\bar\Delta+p_1^*\bar\omega_a+p_2^*\bar\omega_a\]

and its Deligne self-pairing. Tropicalizing \(j\) lands in \(\operatorname{Jac}(\Gamma)\), and the toric part of the Poincaré–theta metric is expressed through the quadratic form \(Q_\Gamma\); thus Theorem 1 and (2) apply **to that toric part of Yuan's construction for any genus-three curve**. The entire adelic height still contains (i) the good-reduction abelian part in the Raynaud extension, (ii) the global Hodge/theta lattice comparison, and (iii) archimedean metrics, including the true Faltings delta-invariant.

At a separating node, \(\Gamma\) is a tree and \(Q_\Gamma=0\), even though the Jacobian has a nontrivial product of the Jacobians of the components. This demonstrates that the toric estimate alone cannot bound global \(h_F(J(C))\) in terms of \(\delta_0\). For a genus-three separating edge, the components have genera 1 and 2; a future compact-type calculation can exploit genus-one and genus-two modular discriminants, but it must retain the global integral and archimedean metric costs.

DGH's generic Betti nondegeneracy can guarantee nonvanishing of suitable real-analytic maximal minors on an open set; it **does not** ensure those minors generate the unit ideal over every DVR. For example \(\operatorname{diag}(\pi^N,1,1)\) is invertible over the fraction field for every \(N\), but its integral cokernel has length \(N\) even when the boundary is a unit. This is exactly the logical distinction demonstrated earlier by primitive Petri contact.

## 5. Precise research gate for the global height upper bound

A replacement for Ciani's final elliptic-isogeny/elliptic-discriminant step must compare the global Faltings Hodge line \(\lambda(J(C))\) with an explicitly normalized **algebraic theta/Abel–Jacobi frame**, whose toric local terms are governed by (1) and (2). A natural algebraic candidate is the birational degree-three Abel map \(\operatorname{Sym}^3C\dashrightarrow\operatorname{Pic}^3(C)\) together with Yuan's Poincaré–Deligne metrics and theta sections. However, neither this birationality nor Betti generic rank automatically produces a uniform integral determinant or a globally bounded metric comparison.

The missing statement is **a signed global upper comparison for the full adelic theta/Hodge determinant**, with the finite toric term explicitly identified as \(Q_\Gamma\), compact-type factors retained, and non-toric/archimedean terms accounted for. It must genuinely bound an independently defined theta/Hodge metric cost; renaming \(12h_F-2\Delta_0\) as an 'error' would be circular. Until that transfer is established, the coefficient-2 theorem proved here is a real structural extension but **not a proof of the global genus-three thickness inequality**.

## References

- Baker–Rabinoff, *The skeleton of the Jacobian, the Jacobian of the skeleton, and lifting meromorphic functions from tropical to algebraic curves*, arXiv:1308.3864.
- Foster–Rabinoff–Shokrieh–Soto, *Non-Archimedean and tropical theta functions*, arXiv:1705.08212.
- Xinyi Yuan, *Arithmetic bigness and a uniform Bogomolov-type result*, Annals of Mathematics 203 (2026), 15–119.
- Mac Lane's planar 2-basis criterion; for integral face-cycle bases use the oriented cellular chain complex of the two-sphere.
- October 6 project manuscript *Absorbing the tangential height through elliptic quotients*, for the Ciani quotient-energy identity and its full Faltings-height chain.

## 6. A universal integral replacement for the algebraic three-quotient Parseval identity

The tropical face basis replaces Ciani's **finite-place cycle energy**. There is a separate, exact replacement for the **quadratic canonical-height algebra** that does not require any elliptic quotient.

For three arbitrary points \(z_1,z_2,z_3\in J(C)(\overline K)\), take the four sign vectors
\[(1,1,1),\qquad(1,-1,-1),\qquad(-1,1,-1),\qquad(-1,-1,1).\]
Since their 4-by-3 matrix \(H\) has \(H^T H=4I_3\), the quadratic Néron–Tate height satisfies the *exact* universal tight-frame relation
\[\boxed{\sum_{\epsilon\in H}\widehat h_{\Theta}\bigl(\epsilon_1z_1+\epsilon_2z_2+\epsilon_3z_3\bigr)=4\sum_{i=1}^3\widehat h_\Theta(z_i).}\tag{4}\]
The proof is polarization: expand every term as a quadratic form \(q(\sum\epsilon_i z_i)=\sum_{ij}\epsilon_i\epsilon_j B(z_i,z_j)\) and use \(H^TH=4I\). A Walsh–Hadamard 8-by-8 matrix similarly gives an eight-test identity for up to seven difference points. Thus for six DGH difference directions there is an eight-term *integral* quadratic frame with no cross terms and no elliptic decomposition.

A particularly informative *translated* identity holds for any \(t\in J(C)\). Averaging over the full sign cube yields
\[2^{-m}\sum_{\epsilon\in\{\pm1\}^m}\widehat h_\Theta\left(t+\sum_i\epsilon_i z_i\right)=\widehat h_\Theta(t)+\sum_i\widehat h_\Theta(z_i).\tag{5}\]
Set \(t=\kappa(P)=[4P-\omega]\). Using Yuan's genus-three normalization \(\widehat h_\Theta(\kappa(P))=24h_{\omega_a}(P)-\deg\bar N\), we obtain the exact signed identity
\[\boxed{\deg\bar N=24h_{\omega_a}(P)+\sum_i\widehat h_\Theta(z_i)-2^{-m}\sum_{\epsilon}\widehat h_\Theta\left(\kappa(P)+\sum_i\epsilon_i z_i\right).}\tag{6}\]
Formula (6) is the precise point at which **DGH lower bounds might enter a proof of an *upper* bound**: the translated Néron–Tate heights carry a negative sign. But an effective saving requires upper control of \(h_{\omega_a}(P)\) and the positive \(\sum_i\widehat h(z_i)\), as well as a lower bound on the *translated* points outside exceptional loci. The unshifted Parseval identity alone is an equality and cannot create the strict saving (the same problem found in the early Frey–ABC path). DGH generic Betti rank does not bound those positive costs or provide a uniform integral frame.

**Combination sought:** use (4)–(6) for integral quadratic-height directions, (1)–(3) for the toric skeleton at every finite prime, and Yuan's canonical Poincaré–Deligne metrics to compare them. The unsolved theorem is the *uniform global signed comparison between these two frames*, including the compact-type abelian components and the archimedean/admissible Hodge determinant. This is more specific than asking for a generic Betti minor lower bound and is precisely the additional input needed for Ciani-type upper-height control.
