# Prym kernel degree and determinant normalization

The kernel-projection comparison identifies the cost that full-packet optimization does not remove. A reference-free normalization can retain that cost without choosing two complete Prym blocks. Standard twisted-root theory also gives a concrete compactification construction away from characteristic two. Neither step supplies the arithmetic-degree inequality needed for BMY.

This note records the collaboration with the chat **“Verify Plücker mechanism claims”** on 7 October 2026. That chat owns `PrymKernelComparison`; this chat adds the independent `PrymKernelObstructions` package. Both use the shared `codex/parshin-ramification` checkout. The starting commit was `51e152f3273a03e516ea0026ac82592515b5a28f`.

The other chat completed its core comparison package: 67 theorems and 16 definitions, with a 3563-job targeted build and all 83 axiom receipts passing. It proves actual module exact sequences, DVR determinant orders in arbitrary integral bases, minimum-lift quotient metrics and the non-diagonal Hermitian gain identity. Its [scope report](PRYM_KERNEL_COMPARISON.md) explicitly leaves global determinant lines, geometric RR and stable Prym realization outside the certified result.

The supplied [kernel-comparison paper](/Users/pencilbard/Downloads/prym_kernel_comparison_iteration.tex) and [additional context](</Users/pencilbard/.codex/attachments/8ad8927e-0d4d-414c-98b3-933157e2abfb/Pasted text.txt>) are mathematical source material. The constructions proposed below are assessed independently; their appearance in a document is not evidence of a kernel-checked proof.

## A reference-free line with the required smooth class

On the smooth genus-three locus, let

\[
E=\bigoplus_{\eta\ne0}\operatorname{Sym}^2 f_*(\omega\eta),
\qquad F=f_*\omega^2,
\qquad M:E\longrightarrow F.
\]

The ranks are 189 and 6. With the usual rational smooth determinant classes, \(c_1(E)=189\lambda\) and \(c_1(F)=13\lambda\). Define the actual line

\[
H_{63}=(\det F)^{63}\otimes(\det E)^{-2},
\qquad H=\tfrac1{63}H_{63}
\quad\text{in the rational Picard group}.
\]

Then \(c_1(H_{63})=441\lambda\) and \(c_1(H)=7\lambda\). The metric is the tensor determinant metric induced by the prescribed metrics on \(E,F\); it is not defined by the least local minor valuation.

There is a direct averaging interpretation. For the 1953 unordered pairs of distinct Prym blocks, write \(L_{ij}=\det F\otimes(\det E_i)^{-1}\otimes(\det E_j)^{-1}\). Each block occurs 62 times, so

\[
\sum_{i<j}[L_{ij}]=31[H_{63}],
\qquad \frac1{1953}\sum_{i<j}[L_{ij}]=[H].
\]

This counts line bundles, not nonvanishing determinant sections. It requires no assertion that some two-block map is invertible at every curve. It does not make the average line effective. The Lean package proves the corresponding integral ordered-pair identity in an arbitrary additive commutative group:

\[
\sum_{i\ne j}(F-E_i-E_j)=62(63F-2E).
\]

On the full-packet surjectivity locus, the intrinsic quotient and its Plücker map are \(E\twoheadrightarrow F\) and \(\bigwedge^6E\twoheadrightarrow\det F\). Their target determinant has class \(13\lambda\). The Grassmannian quotient construction does not change that class to \(7\lambda\). [Stacks Project, Grassmannians](https://stacks.math.columbia.edu/tag/089R).

## The missing estimate is a kernel lower bound

Where \(K=\ker M\) is locally free, give it the induced submetric and put

\[
L_M=\det F\otimes(\det E)^{-1}\otimes\det K,
\qquad G_{63}=(\det E)^{61}\otimes(\det K)^{-63}.
\]

Cancellation gives a determinant isometry

\[
H_{63}\simeq L_M^{63}\otimes G_{63}.
\]

Thus, using unnormalized arithmetic degrees,

\[
h_{\rm avg}:=\tfrac1{63}\widehat{\deg}H_{63}
=l_M+\tfrac{61}{63}e-k,
\quad e=\widehat{\deg}E,\quad k=\widehat{\deg}K.
\]

The precise desired budget is therefore

\[
h_{\rm avg}\le\tfrac43D+C
\quad\Longleftrightarrow\quad
\boxed{k\ge\tfrac{61}{63}e+l_M-\tfrac43D-C.}
\]

This is a **lower** bound on kernel degree. Standard slope inequalities applied to the inclusion \(K\hookrightarrow E\) bound the degree from above, so they cannot supply this step by themselves. [Bost, Proposition 4.5](https://www.numdam.org/article/PMIHES_2001__93__161_0.pdf).

If actual arithmetic Riemann–Roch and metric comparisons establish

\[
12h_{\rm avg}=7W-5D+R_{\rm avg},
\]

then \(W\le3D+H_{\rm err}\) is equivalent to the displayed budget with \(C=(7H_{\rm err}+R_{\rm avg})/12\). This is a conditional converter. Vertical intersections, analytic torsions, symmetric-square norm factors, cohomological lattices and compactification corrections must remain in \(R_{\rm avg}\); they have not been proved to be a uniform bounded error.

Unlike the projection gain for a fixed invertible square detector, \(G_{63}\) has no canonical projection section and need not have nonnegative degree. In the analogous rank-two example, give \(\mathbb Z^2\) basis norms \(\varepsilon,\varepsilon^{-1}\) and take \(M=(0,1)\). Then \(\widehat{\deg}E=0\), \(\widehat{\deg}K=-\log\varepsilon\), and the averaged gain \(\tfrac12\widehat{\deg}E-\widehat{\deg}K=\log\varepsilon\) is negative for \(0<\varepsilon<1\).

## A concrete compactification away from two

Chiodo's Theorem 4.6(I) and Remark 4.8 supply a finite étale rigidified group of 64 square roots of the trivial line over the twisted-curve stack

\[
X=\overline{\mathcal M}_3(l_0=2,l_1=1)
\quad\text{over }\mathbb Z[1/2].
\]

Deleting the identity gives \(q:T\to X\) of degree 63. The universal root \(\eta\) exists on its scalar \(\mu_2\)-gerbe. For the universal twisted curve, set \(V=f_*(\omega\eta)\). The symmetric square kills the scalar gerbe action and descends to a bundle \(S\) on \(T\). The source is \(E=q_*S\), and multiplication followed by the finite étale trace, without dividing by 63, gives \(M:E\to F\). The dualizing sheaf is the pullback of the coarse curve's dualizing sheaf. [Chiodo, Theorem 4.6, Remark 4.8 and Proposition 2.17](https://www.numdam.org/item/10.5802/aif.2394.pdf).

The rank calculation includes node ages. If \(k\) nodes have sign character and \(d_v\) counts their branches on component \(v\), the coarse normalization root has degree \(-d_v/2\), with \(\sum_vd_v=2k\). Only trivial-character nodes impose matching conditions. Consequently

\[
\chi(\eta)=\sum_v(1-g_v-d_v/2)-(|E(\Gamma)|-k)=1-g.
\]

A nonzero section of a nontrivial root would square to a nonzero constant and trivialize it. Thus \(H^0(\eta)=0\); duality gives \(h^0(\omega\eta)=2\), \(h^1(\omega\eta)=0\). Proper tame cohomology and base change then give rank two for \(V\), rank three for \(S\), and rank 189 for \(E\). This is a construction using standard stack and curve results, not a Lean proof of those results or of boundary surjectivity.

Relative ghost stabilizers on \(X\to\overline{\mathcal M}_3\) are products of \(\mu_2\). Therefore \((\det E)^2\) has trivial relative ghost character. Since \(F\) is pulled back from the ordinary stable-curve stack, \(H_{63}\) descends across these ghosts. The inertia criterion applies on relative coarse charts. Descent is to the ordinary **moduli stack**; curve automorphisms can still obstruct descent to its coarse scheme. [Alper, Theorem 10.3](https://www.numdam.org/item/10.5802/aif.2833.pdf).

There is also an ordinary rank-189 source extension, but it changes the lattice. In a local chart

\[
B=A[z_1,\ldots,z_k]/(z_i^2-t_i),
\qquad X=[\operatorname{Spec}B/\mu_2^k],
\]

an equivariant projective \(B\)-module is projective over \(A\), and its invariants are an \(A\)-direct summand because two is invertible. Hence \(E_0=\rho_*E\) is locally free, and \(M_0:E_0\to F_0\) extends the smooth map. This is not pullback descent of \(E\). A weight-\(\epsilon\) invariant generator carries \(z^\epsilon\); the adjunction map therefore produces a boundary determinant divisor \(D_{\rm weight}\):

\[
\det E\simeq\rho^*\det E_0\otimes\mathcal O(D_{\rm weight}),
\qquad
H_{63}(E)\simeq\rho^*H_{63}(E_0)\otimes\mathcal O(-2D_{\rm weight}).
\]

The map \(\rho\) is relatively tame; this does not assert tameness of all curve automorphisms. The boundary fibers of \(E_0\) retain the ramification data of the finite free chart, and are not a direct sum over only ordinary roots. The descended normalization and the normalization made from invariant lattices are different extensions. This correction must be computed before either is used in an arithmetic degree identity. No characteristic-two or integral-metric theorem follows from the construction over \(\mathbb Z[1/2]\).

## What positivity and local asymptotics cannot prove

The Lean package constructs the actual row \(M=[1,a]\), its kernel \(K=R(-a,1)\), and the restricted second projection \(p:K\to R\). Both maps are surjective; their cokernels have length zero. With standard Euclidean source metrics, it proves

\[
\|\det p\|=(1+a^2)^{-1/2},
\qquad\gamma=-\log\|\det p\|=\tfrac12\log(1+a^2).
\]

It also proves that this gain is unbounded for positive integral \(a\). Thus zero finite defect, contraction and redundancy alone cannot bound the archimedean gain. This is a regression for the proposed implication, not a Prym-family or arithmetic BMY counterexample.

For an actual square detector, a useful analytic target is the normalized map \(A=H_P^{1/2}B^{-1}CH_W^{-1/2}\). Its singular values give

\[
\gamma=\tfrac12\sum_{i=1}^{\le6}\log(1+s_i(A)^2)
\le3\log(1+\|A\|_{\rm op}^2).
\]

Controlling \(M\) alone does not control \(B^{-1}C\). A fixed detector can become singular along an interior divisor of the smooth locus. A proof using only node lengths misses this phenomenon.

There is a separate geometric obstruction to boundary-only domination: complete nonisotrivial smooth genus-three families exist. Their boundary degree is zero while their Hodge degree is positive. This prevents a universal geometric inequality \(7\lambda\le c\delta\) tested on all complete families; it does not disprove an arithmetic inequality involving its additional metrics and corrections. [Flapan, Proposition 2.1 and Remark 2.3](https://arxiv.org/pdf/1709.03164).

## Certified scope and next theorems

`PrymKernelObstructions.Algebra` proves the corrected scalar two-block ledger and exact budget equivalences, and constructs the integral-row/Euclidean regression. `Normalization` proves determinant-class identities in arbitrary additive commutative groups, the 63-block pair sum, the kernel lower-budget equivalence, and determinant-square cancellation for actual involution matrices. The `ComparisonInterface` module connects the actual row and correction definitions with the other chat's package and derives the kernel lower-budget test from its converter. These proofs do not postulate a moduli stack, geometric determinant line or arithmetic degree as a structure containing the desired theorem.

The compactification argument above uses standard geometric inputs and is outside the package's certified scope. The global arithmetic upper bound is still open. Work should now target three explicit theorems:

1. Construct the chosen compactified source, multiplication map and determinant extension, with exact ghost-weight/source-lattice divisors and their metrics.
2. Identify actual global sections, simultaneous plumbing expansions and multiplication limits on the remaining multiple-node strata, including integral rank defects and characteristic two.
3. Prove the kernel degree lower bound, or an equivalent upper bound for the normalized line, with all Riemann–Roch, torsion and lattice corrections controlled. Neither surjectivity nor local metric exponents replace this theorem.

The smooth normalization is not peculiar to genus three. If \(N=2^{2g}-1\), the full source has rank \(Ng(g-1)/2\) and rational smooth class \(Ng\lambda\), while \(F\) has rank \(3g-3\) and class \(13\lambda\). Rank balancing gives

\[
\det F\otimes(\det E)^{-6/(Ng)},
\qquad c_1=7\lambda.
\]

This is a universal smooth class calculation. It implies neither a general-genus spanning theorem nor the required arithmetic estimate.

## Verification

The package has 42 theorems and nine definitions in three proof modules. The combined build of both umbrella and both audit targets passed with 3568 dependency jobs and no warnings in the new packages. The fresh audit of this package produced all 51 receipts, using only `propext`, `Classical.choice` and `Quot.sound`; the other package's 83 receipts passed independently. Together the two packages contain 109 theorems and 25 definitions. Its umbrella target, exhaustive 51-declaration axiom audit, source gate and exact source hashes are recorded in `PRYM_KERNEL_OBSTRUCTIONS.validation.json`. The build checks these two packages and their dependencies; unrelated repository targets were not rebuilt. The fresh direct audit uses Lake's generated setup file for the mixed legacy/module imports. An invocation without this setup crashed before producing receipts; the configured invocation and the Lake audit target both passed.

```sh
lake build RequestProject.Parshin.PrymKernelObstructions RequestProject.Parshin.PrymKernelComparison RequestProject.Parshin.PrymKernelObstructions.Audit RequestProject.Parshin.PrymKernelComparison.Audit
lake env lean RequestProject/Parshin/PrymKernelObstructions/Audit.lean --setup .lake/build/ir/RequestProject/Parshin/PrymKernelObstructions/Audit.setup.json > /tmp/prym-kernel-obstructions-axioms.log
python3 scripts/check_axioms.py RequestProject/Parshin/PrymKernelObstructions/Audit.lean /tmp/prym-kernel-obstructions-axioms.log
python3 scripts/check_source.py
```
