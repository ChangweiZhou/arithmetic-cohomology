# Parshin--Petri research iteration: exact cancellation of collapsing-fibre Plücker losses

**9 October 2026 (America/New_York).**  Repo checked: [`ChangweiZhou/arithmetic-cohomology`](https://github.com/ChangweiZhou/arithmetic-cohomology), branch `codex/parshin-ramification` at `a009fce554a839` (main at `f1df98525e83`). **Research target remains the original hyperelliptic-height / reduced-node question.** The Picard family below is a deliberately *zero-geometric-margin* regression for a proposed global determinant mechanism; it is not a replacement for the target.

**Proof status.** The exact finite-dimensional algebra, determinant identities and asymptotic norm limit below are proved mathematically and independently reproduced by `verify_correlated_wedge.py`. Smoothness and root convergence use standard elementary analytic facts. **No fresh Lean theorem or scheme/Arakelov geometry was constructed in this iteration.** A related algebraic determinant-character theorem and ordered-row-minor convention already exist in `Petri_branch.Plucker` and earlier Parshin modules. The link from these coordinate evaluation norms to the global Arakelov witness remains open.

## 1. Why the previous reasoning was incomplete

The last iteration on the unit-centre double-conic pencil showed that the **coordinate-normalized** complex Plücker norms need not deteriorate even when the auxiliary fibre discriminants grow. However, the desired inequality is a global signed inequality involving the actual stable Hodge and Petri lattices, codifferents, and compatible Hermitian metrics. A pointwise compact bound on one coordinate packet is not itself such an inequality.

To test whether the proposed mechanism can survive the *tightest* thickness configuration, use a Picard pencil whose generic boundary is separating and for which the coefficient-three geometric defect saturates. A naively selected evaluation packet *does* degenerate badly even though the complex curve itself approaches a smooth nonhyperelliptic limit. The correct correlated quotient, however, cancels that auxiliary degeneracy exactly.

## 2. Statement of the new explicit theorem

Consider the smooth Picard quartic
\[
 C_t:\quad y^3=x^4+x+t,\qquad t>0.
\]
Put
\[
 x=t^{1/4}X,\qquad y=t^{1/3}Y,\qquad
 \lambda=t^{-1/3},\quad\varepsilon=t^{-3/4}.
\]
The complex curve is then
\[
 C_\varepsilon:\quad Y^3=X^4+1+\varepsilon X.
\]
Its smooth limit is \(C_0:Y^3=X^4+1\). The branch-quartic discriminant \(256-27\varepsilon^4\) is nonzero for \(0\le\varepsilon\le1\), and the point at infinity is smooth as well.

Fix \(\rho=e^{\pi i/3}\), so \(\rho^2-\rho+1=0\). For \(b\in\{0,1,\rho\}\), consider the fibre \(y=b\), equivalently \(Y=\lambda b\). Its four scaled \(X\)-coordinates are the roots of
\[
 X^4+\varepsilon X+1-\lambda^3 b^3=0. \tag{2.1}
\]
For all sufficiently large \(t\), these 12 points are distinct and can be indexed by \(X_{i,b}(t)\), \(i=0,1,2,3\), with
\[
 X_{j,b}(t)\longrightarrow \zeta_j
 :=e^{\mathrm i(\pi/4+j\pi/2)},\qquad j=0,1,2,3,\quad \zeta_j^4=-1.
\]

For each row point \(p=(X,\lambda b)\), put \(u_p=\sqrt{1+|X|^2+\lambda^2|b|^2}\). Form the **standard increasing-index** exterior-power evaluation matrices
\[
 E_1(t)_p=\frac{(1,X,\lambda b)}{u_p}\in\mathbb C^3,
 \qquad
 E_2(t)_p=\frac{(1,X,X^2,\lambda b,\lambda bX,\lambda^2b^2)}{u_p^2}\in\mathbb C^6,
\]
with all 12 rows. Let \(\mathsf P(E)=\sqrt{\det(E^*E)}\), equivalently the Euclidean norm of the vector of all **increasing-index** maximal row minors.

**Theorem (correlated collapsing-fibre limit).** As \(t\to+\infty\),
\[
 \boxed{
 \begin{aligned}
 \mathsf P(E_1(t))&=6\sqrt2\,t^{-1/3}(1+o(1)),\\
 \mathsf P(E_2(t))&=3\,t^{-4/3}(1+o(1)),\\
 \frac{\mathsf P(E_2(t))}{\mathsf P(E_1(t))^4}
  &\longrightarrow\frac1{1728}>0.
 \end{aligned}}
 \tag{2.2}
\]
The constant \(1/1728\) belongs to the chosen *unweighted monomial coordinate frames*, Fubini--Study point normalization, and increasing-index exterior convention. It is **not** claimed to be a modular invariant.

In particular, neither individual Plücker norm has a uniform positive lower bound, but the correlated quotient has a positive finite limit.

## 3. Proof: exact symmetric-square cancellation

Define \(\widetilde E_1,\widetilde E_2\) by replacing every appearance of \(\lambda b\) in the **numerator** by \(b\), while **leaving the same row denominator** \(u_p\). Then, exactly,
\[
 E_1=\widetilde E_1\operatorname{diag}(1,1,\lambda),\qquad
 E_2=\widetilde E_2\operatorname{diag}(1,1,1,\lambda,\lambda,\lambda^2).
\]
Therefore the elementary rule \(\mathsf P(EM)=|\det M|\mathsf P(E)\) gives
\[
 \mathsf P(E_1)=\lambda\mathsf P(\widetilde E_1),\qquad
 \mathsf P(E_2)=\lambda^4\mathsf P(\widetilde E_2), \tag{3.1}
\]
because \(\det\operatorname{Sym}^2\operatorname{diag}(1,1,\lambda)=\lambda^4\). This is the specific determinant-character relation that permits correlated cancellation.

The four roots of \(X^4+1\) are simple. Thus the roots of (2.1) converge to them. Each \(u_p\to\sqrt2\), and the limit matrices have rows on the \(4\times3\) grid \((\zeta_i,b)\):
\[
 \widetilde E_{1,\infty}:\;\frac{(1,\zeta_i,b)}{\sqrt2},\qquad
 \widetilde E_{2,\infty}:\;\frac{(1,\zeta_i,\zeta_i^2,b,b\zeta_i,b^2)}2.
 \tag{3.2}
\]
Both have full column rank. Explicitly, if a quadratic polynomial
\(A(X)+bB(X)+cb^2\), with \(\deg A\le2,\deg B\le1\), vanishes on the grid, then for each fixed \(\zeta_i\) it vanishes at three distinct \(b\)'s, so \(A(\zeta_i)=B(\zeta_i)=c=0\). Four distinct \(\zeta_i\)'s force \(A=B=0\). The same argument for affine-linear polynomials proves rank three.

### Exact Gram determinants

For \(b=0,1,\rho\), one has
\(\sum_b b=1+\rho\), \(\sum_b|b|^2=2\), and \(|1+\rho|^2=3\). Also \(\sum_i\zeta_i^k=0\) for \(k=1,2,3\), and \(|\zeta_i|=1\). Thus
\[
 \widetilde E_{1,\infty}^*\widetilde E_{1,\infty}
 =\begin{pmatrix}6&0&3+\sqrt3 i\\0&6&0\\3-\sqrt3 i&0&4\end{pmatrix},
 \quad \boxed{\det=72}. \tag{3.3}
\]
For the quadratic matrix, permute columns into the \(\zeta\)-character blocks \((1,b,b^2)\), \((\zeta,b\zeta)\), and \((\zeta^2)\). Character orthogonality makes the unweighted Gram block diagonal. Its three block determinants are respectively
\[
 4^3 |\operatorname{Vand}(0,1,\rho)|^2=64,\quad
 4^2\bigl(3\cdot2-|1+\rho|^2\bigr)=48,\quad
 12.
\]
Each quadratic evaluation row has the overall denominator 2, so the Gram determinant is divided by \(4^6\). Therefore
\[
 \boxed{\det(\widetilde E_{2,\infty}^*\widetilde E_{2,\infty})
       =\frac{64\cdot48\cdot12}{4^6}=9}.\tag{3.4}
\]
Continuity of finite-dimensional Gram determinants and (3.1) prove (2.2), since
\(\sqrt9/(\sqrt{72})^4=3/72^2=1/1728\).

### A selected minor proves nondegeneracy without Gram analysis

Take three distinct \(\zeta_0,\zeta_1,\zeta_2\). For quadratic rows at
\((\zeta_0,0),(\zeta_1,0),(\zeta_2,0),(\zeta_0,1),(\zeta_1,1),(\zeta_0,\rho)\), the unweighted selected determinant factors as
\[
 -(\zeta_0-\zeta_1)^2(\zeta_0-\zeta_2)(\zeta_1-\zeta_2)\ne0.
\]
For the canonical rows \((\zeta_0,0),(\zeta_0,1),(\zeta_1,0)\), the selected determinant equals \(\zeta_0-\zeta_1\ne0\). Their absolute quotient \(|\det E_2^{\rm sel}|/|\det E_1^{\rm sel}|^4\) at the *unweighted grid* equals \(\sqrt2\). This is an independent algebraic full-rank certificate; it is not the exact **full Plücker** quotient \(1/1728\).

## 4. Warning: the existing Lean packet uses *ordered* minors

`RequestProject/Parshin/Petri_branch/Plucker.lean` defines a row-minor vector indexed by all functions \(\mathrm{Fin}\,r\to\mathrm{Fin}\,m\), not just increasing row subsets. Repeated indices contribute zero, but each nonzero unordered minor occurs \(r!\) times. Hence for a rank-\(r\) evaluation matrix
\[
 \mathsf P_{\rm ordered}(E)=\sqrt{r!}\,\mathsf P(E).
\]
Consequently the actual limit under the repository's present ordered-minor convention is
\[
 \boxed{\lim_{t\to\infty}
 \frac{\mathsf P_{\rm ordered}(E_2)}{\mathsf P_{\rm ordered}(E_1)^4}
 =\frac{\sqrt{6!}}{(3!)^2}\cdot\frac1{1728}
 =\frac{\sqrt5}{5184}.}\tag{4.1}
\]
This conversion is a *normalization*, not a new arithmetic factor. It must be retained when linking the algebraic Lean object to a genuine Hermitian exterior power.

## 5. What the cancellation implies—and does not imply

Since all 12 row norms in these coordinate/Fubini--Study conventions are bounded above by one, applying Hadamard separately to the whole Plücker vectors gives fixed upper bounds, while the true norms vanish. The corresponding individual logarithmic losses grow as
\[
 L_1(t)=\frac13\log t+O(1),\qquad
 L_2(t)=\frac43\log t+O(1).
\]
Nevertheless \(L_2-4L_1=O(1)\). This provides a **one-sided analytic estimate for the *correlated* ratio**, rather than merely a product-formula identity or a separate norm bound. It is exactly the type of correction needed to stop auxiliary evaluation-point collisions from destroying an otherwise sharp determinant estimate.

The result persists, with a generally different positive limit constant, if we replace the Euclidean source metrics by positive definite Hermitian Gram matrices \(G_1(t),G_2(t)\) converging to positive definite limits, and the row metrics by any compatible positive continuous point weights. Indeed the quotient is multiplied by
\[
 \frac{(\det G_1(t))^2}{\sqrt{\det G_2(t)}},
\]
which remains bounded above and below. Smooth-family Hodge and bicanonical metrics are candidates for such a realization; **the actual stable arithmetic-lattice and analytic/Quillen comparison remains a separate theorem to be constructed**.

The determinant cancellation does **not** bound the finite hyperelliptic contact height for arbitrary genus-three curves, and it does **not** prove any positive linear radical lower bound for the four sequences in the original question. It resolves only an *auxiliary complex-evaluation degeneration* in a family chosen because its separating boundary has zero geometric margin in the thickness convention. The original reduced-node target additionally carries \(3(D-R)\); no part of that is controlled by this theorem.

## 6. Reuse of existing mechanisms and one next acceptance gate

The new mechanism is a combination of three pieces already present in the repository:

1. **Integral common packet / full minors** (`Petri_branch.Plucker`, `UnitCentre.Content`): determinant ideals and complex minor scaling are computed for the *same* map.
2. **Symmetric-square determinant character** (`Horikawa.SymmetricSquare`): \(\det(\operatorname{Sym}^2 M)=(\det M)^4\), the reason the two logarithmic divergences cancel.
3. **Smooth compact limit and Gram metrics** (`PicardXLF`, `PicardXLG` and the existing Prym Gram-metric adapter): source and evaluation metrics can be compared only after one coordinate/frame normalization is fixed.

**Single next gate (no new examples):** Form an actual morphism between the global **Hermitian determinant lines** of canonical and bicanonical evaluation of a fixed finite flat divisor, retaining the different/codifferent and stable-lattice transitions. Prove the analytic-to-algebraic norm comparison and identify the rank-six map with the genuine Petri multiplication. In the Picard degeneration the normalized correlated norm must converge to a positive constant despite the separate exponents \(1/3,4/3\). In the original double-conic family it must also account for the nonzero finite Petri order at 5. Only then test the original reduced-conductor target; do not extrapolate from this compact test to it.

**Stop condition:** If the same determinant line cannot absorb the finite trace/different correction, or if its genuine Hodge/Quillen metric has a new uncancelled logarithmic term, report the residual term explicitly. Do not insert the desired bound as a Lean interface field.

## 7. Reproduction

Run

```bash
python verify_correlated_wedge.py
```

The verifier checks the universal selected-minor polynomial identities, determinant-character exponent, exact limiting Gram determinants \(72\) and \(9\), the factorial conversion, and numerical convergence for \(t=10,100,10^3,10^4,10^6\). All symbolic assertions are exact SymPy calculations. The numerical table is an independent regression, not a proof of the limiting theorem.

**GitHub:** read-only checkout inspection; no repository changes or new Lean build were performed. `main` remains at `f1df98525e83`; the Parshin branch was `a009fce554a839` when checked.
