# Genus-three iteration XVII — three actual holomorphic branches by contraction; a resultant-free path for the single arithmetic curve

**Date:** 2026-10-08 (US Eastern).  **Source:** `ChangweiZhou/arithmetic-cohomology`, branch `codex/parshin-ramification`, inspected at `65e4bb4ad57acf315f7b9c72e1f03365c5d9edef`. **Publication:** no GitHub changes made in this iteration. **Scope:** a self-contained classical analytic lemma with exact rational inequalities and a newly simplified finite-prime argument relying on the already-published Lean XV obstruction. No claim of a new Lean build, full projective scheme formalization, or general genus-three BMY theorem.

## 0. Fixed equation and mathematical target

For an integer \(t\ge10^4\) consider the ternary quartic

\[
F_t(X,Y,Z)=X^4+Y^4+Z^4-XYZ(X+Y+Z)+tX^2Y^2.
\]

In this iteration we ultimately take **\(t=10031\)**. The existing Lean XV package proves the *genuine* projective-Jacobian obstruction in odd characteristic:

> For a field \(K\) with \(2\ne0\), any nonzero projective critical vector of \(F_t\) forces \(4t(t+2)Q(t)A(t)^2=0\) in \(K\), where \(Q=16t^2+88t+125\) and \(A=2048t^4-9728t^3+2880t^2+30456t-30375\).

Its theorem is `ArithCoh.Parshin.IterationFifteen.homogeneous_critical_candidate_zero`. **This implication alone is enough to rule out every unlisted odd bad prime for the fixed parameter. The normalized Macaulay discriminant identity is *not* logically required.** The fixed-prime finite certificates from XVI were independently rerun in this iteration.

The new advance is to remove the **existence and derivative-nonvanishing premises** for the three patches used by `IterationFifteen.pencil_residue_determinant_lower`, by a Banach-contraction construction with exact rational bounds.

## 1. A uniform analytic lemma in the regime \(t\to+\infty\)

Set \(e=t^{-1/2}\), so \(0<e\le1/100\), and let \(\rho=1/100\). Throughout, complex absolute values are ordinary Euclidean moduli.

### 1.1 The two outer branches

For \(|x-\sigma|\le\rho\) with \(\sigma\in\{+1,-1\}\), put \(y=ez\). This turns the **actual** equation \(F_t(x,y,1)=0\) into

\[
P_o(x,z,e)=x^4+1+x^2z^2-exz(x+1)-e^2xz^2+e^4z^4=0.
\]

Take \(z_0=i\sqrt2\). On \(B_o=\{|z-z_0|\le1/10\}\), the elementary inequalities

\[
\begin{gathered}
7/5<\sqrt2<71/50,\quad |x|\le101/100,\quad |x^2-1|\le201/10000,\quad |z|\le38/25
\end{gathered}
\]

give the following **strict uniform rational majorants**:

\[
\boxed{|P_o(x,z_0,e)|<\tfrac18,\qquad
|\partial_zP_o(x,z,e)-2z_0|<\tfrac3{10}.}\tag{1.1}
\]

The `genus3_iteration_xvii_contract_verify.py` certificate expands the triangle bounds over \(0<e\le\rho\), \(|x\mp1|\le\rho\) and \(|z-z_0|\le1/10\), using *only* rational arithmetic. Neither a root nor an implicit-function bound is assumed.

Define the explicit Newton-like **contraction**

\[
T_{o,x,e}(z)=z-\frac{P_o(x,z,e)}{2z_0}.
\]

Since \(|2z_0|=2\sqrt2>14/5\), (1.1) and the fundamental theorem of calculus along each segment give

\[
\mathrm{Lip}(T_{o,x,e}|_{B_o})<\frac{3/10}{14/5}=\boxed{\frac3{28}}<1.
\]

At the center and then throughout the ball,

\[
|T_{o,x,e}(z)-z_0|
<\frac{1/8}{14/5}+\frac3{28}\cdot\frac1{10}
=\boxed{\frac{31}{560}}<\frac1{10}.
\]

Thus \(T_{o,x,e}\) maps the **closed** ball strictly to its interior, and Banach's fixed-point theorem constructs exactly one \(z=z_\sigma(x,e)\in B_o\) satisfying \(P_o=0\). The derivative is nonzero there since

\[
|\partial_zP_o|>|2z_0|-3/10>5/2.
\]

The holomorphic implicit-function theorem, together with uniqueness on overlaps, makes \(x\mapsto z_\sigma(x,e)\) holomorphic on the open disc. Also \(|z|<38/25\) and \(|\partial_zP_o|<4\). Since \(\partial_zP_o=e\partial_yF_t(x,ez,1)\), the *actual* \(F_{t,y}\) is nonzero and satisfies \(|F_{t,y}|<4/e\).

### 1.2 The inner branch

For \(|u|\le\rho\), set \(x=eu\), \(y=z\). The actual curve becomes

\[
P_i(u,z,e)=z^4+1+u^2z^2-euz(z+1)-e^2u^2z+e^4u^4=0.
\]

Let \(\zeta=(1+i)/\sqrt2\), so \(|\zeta|=1\) and \(\zeta^4=-1\). On \(B_i=\{|z-\zeta|\le1/10\}\), straightforward triangle bounds give

\[
\boxed{|P_i(u,\zeta,e)|<\tfrac1{3000},\qquad
|\partial_zP_i(u,z,e)-4\zeta^3|<\tfrac32.}\tag{1.2}
\]

Apply

\[
T_{i,u,e}(z)=z-\frac{P_i(u,z,e)}{4\zeta^3}.
\]

Here the reference derivative has norm **exactly 4**. Hence

\[
\mathrm{Lip}(T_i|_{B_i})<\boxed{\frac38},\qquad
|T_i(z)-\zeta|<\frac{1/3000}{4}+\frac38\cdot\frac1{10}
=\boxed{\frac{451}{12000}}<\frac1{10}.
\]

Banach again gives a unique root, and \(|\partial_zP_i|>4-3/2=5/2\) makes it a holomorphic branch. Since \(\partial_zP_i=F_{t,y}(eu,z,1)\), its actual gradient is nonzero and bounded above by 6. Also \(9/10<|z|<11/10\).

**Status:** These are classical mathematical proofs, with all numerical majorants independently checked by exact rational arithmetic. Formalization of Banach fixed-point application and holomorphic IFT to the specified actual polynomials is the next Lean producer; no Rouché theorem is needed.

## 2. Make the finite patch measure rather than assuming its mass

Define the three disjoint physical \(x\)-discs:

\[
D_+=\{|x-1|<\rho\},\quad D_-=\{|x+1|<\rho\},\quad
D_0=\{|x|<e\rho\}.
\]

Use the holomorphic graphs

\[
\gamma_\pm(x)=(x,e z_\pm(x,e)),\qquad
\gamma_0(x)=(x,z_i(x/e,e)).
\]

Let \(dA_x\) denote Euclidean planar area and construct the actual *finite* Borel measure on \(\mathbb C^2\)

\[
\mu=\sum_{j=+, -,0}(\gamma_j)_*\bigl(\mathbf 1_{D_j}\,dA_x\bigr).
\]

The selected graph images are pairwise disjoint because their \(x\)-discs are disjoint. The branch gradients are bounded *away from zero*, so all three actual residue coefficient functions \(f=(x,y,1)/F_{t,y}\) have pairwise integrable products against \(\mu\).

Each outer branch carries measure \(\pi\rho^2\); the inner carries \(\pi e^2\rho^2\). The union of the six differently ordered products of the three graphs therefore has product-measure mass **exactly**

\[
\boxed{6\pi^3\rho^6 e^2}.\tag{2.1}
\]

The existing Lean theorem `pencil_residue_determinant_lower` applies *without any extra nonvanishing premise* and yields \(|\det E|>e^2/96\) on each ordered product. `HodgePatch.GramIntegral.andreief` and the six-permutation support then give

\[
\det G_\mu>\frac{\pi^3\rho^6}{96^2}e^6
>\boxed{\frac{3}{1024\cdot10^{12}}t^{-3}}.
\]

Finally, on a smooth complex plane quartic the residue forms \(x\,dx/F_y,y\,dx/F_y,dx/F_y\) extend to a global canonical basis. The compact Hodge pairing is the integral over the *whole curve*, so its Gram matrix dominates \(G_\mu\) in Loewner order. Determinant monotonicity for positive semidefinite Hermitian matrices gives the same strict lower bound for the genuine compact Hodge Gram matrix.

**This bridge has no invented global \(|dx|^2\) measure on \(\mathbb C^2\)**. It uses only finite pushforwards from genuine 2-real-dimensional graph patches. The required geometric Hodge identification and pushforward lemma have not been compiled in Lean.

## 3. Finite arithmetic side — no universal resultant theorem needed for t=10031

The current **Lean XV theorem** `homogeneous_critical_candidate_zero` proves

\[
\text{odd }p,\ \operatorname{Sing}(C_{10031}\otimes\overline{\mathbb F}_p)\ne\varnothing
\quad\Longrightarrow\quad p\mid\Delta_{\mathrm{cand}}(10031).
\]

The complete integer factorization is

\[
\begin{aligned}
10031&=7\cdot1433,\qquad 10033=79\cdot127,\\
Q(10031)&=1297\cdot1241957,\\
A(10031)&=2029\cdot77878579\cdot131159911.
\end{aligned}
\]

The script `genus3_iteration_xvi_verify.py`, **freshly rerun during iteration XVII**, establishes all factors prime, verifies the exact projective singular schemes via finite-field Gröbner bases, their nondegenerate Hessians, and the 14 explicit \(F\bmod p^2\) witnesses. The 10 bad primes and geometric node multiplicities are

\[
\begin{array}{c|c}
p&n_p\\\hline
2&2\\
7,79,127,1297,1433,1241957&1\text{ each}\\
2029,77878579,131159911&2\text{ each}
\end{array}
\]

For every listed node an integral lift has \(v_p(F)=1\); this establishes regularity of the **total** surface at that point by \(F\notin(p,u,v)^2\). Every unlisted odd prime is smooth by the previous Lean obstruction; \(p=2\) is classified explicitly. Standard flatness, relative adjunction and the nodal-curve criterion therefore identify the integral projective quartic as a regular stable genus-three model over \(\mathbb Z\). The finite boundary is *computed directly* from node counts:

\[
D=\sum_p n_p\log p
=\log\bigl(4t(t+2)Q(t)A(t)^2\bigr)\quad(t=10031),
\]

**without using the universal identity** \(\mathrm{Disc}_{\mathrm{plane}}(F_t)=\Delta_{\mathrm{cand}}(t)\). This is a shorter and logically independent finite-place route. The scheme-level passage is standard classical algebraic geometry but remains to be formalized for the actual projective family.

The exact sequence \(0\to\mathcal O_{\mathbb P^2_\mathbb Z}(-3)\to\mathcal O(1)\to\omega_{\mathcal C/\mathbb Z}\to0\), together with \(H^1(\mathbb P^2_\mathbb Z,\mathcal O(-3))=0\), identifies the integral basis \(X,Y,Z\) of \(H^0(\mathcal C,\omega)\); no unsupplied index comparison is needed for this fixed plane model.

## 4. Published Noether/Wilms normalization and strict saving

Published versions of the Faltings arithmetic Noether formula and the Wilms lower bound use:

\[
\begin{aligned}
12h_F&=W+D+\delta_F-12\log(2\pi)\qquad(g=3,K=\mathbb Q),\\
\delta_F&>-6\log(2\pi^4).
\end{aligned}
\]

The Faltings metric on \(\det\pi_*\omega\) comes from \(\frac i2\int\omega_i\wedge\overline{\omega_j}\), so with the above literal integral basis
\(h_F=-\tfrac12\log\det G_{\rm Hod}\), with no unknown variable-dependent Hodge comparison constant. The published primary references were checked independently:

- Robert Wilms, [Oberwolfach Report 38/2016, pp. 2175–2176](https://ems.press/content/serial-article-files/46641), including both displayed formulas.
- Yuan–Zhang, *Effective bound of linear series on arithmetic surfaces*, introduction, natural Hodge/Faltings metric and arithmetic Noether formula.

With \(c=3/(1024\cdot10^{12})\), the analytic and finite bounds give
\(h_F<\tfrac32\log t-\tfrac12\log c\) and \(D\ge12\log t+26\log2\). Thus

\[
\begin{aligned}
W-3D
&<-30\log t-6\log c-104\log2
  +12\log(2\pi)+6\log(2\pi^4)\\
&=-30\log t+72\log10-26\log2-6\log3+36\log\pi\\
&<-48\log10+40\log2
 <-8\log2<0
\end{aligned}
\]

for \(t=10031>10^4\), using \(\pi<4\) and \(\log10>\log2\). The constants are unchanged from XVI; the **new contribution is removing the analytic root-existence hypothesis and the universal resultant dependency**.

### Status discipline

- **New this iteration:** explicit outer/inner contraction maps with strict rational self-map/Lipschitz bounds; exact verifier script; source-level realization of the patch-measure construction; independent finite-prime re-audit; elimination of universal discriminant equality from the fixed-case proof dependency graph.
- **Already in GitHub Lean:** critical-nonvanishing implication for every odd residue field, gradient/numerator estimates, six-patch integral Gram consumer, Noether scalar deduction, characteristic-two polynomial calculations; older XIII/XIV local polynomial theorems.
- **Standard published geometry/analysis used in the classical proof:** Banach, holomorphic IFT, plane adjunction, flatness/nodality/regular local ring and node-counting stable boundary, Hodge norm, Andréief, arithmetic Noether and Wilms.
- **Still not Lean-certified:** the present analytic branch and measure maps, scheme-level fixed regular stable model, concrete integral Hodge frame realization, global pairing identification, and end-to-end `W(C_10031)<3D(C_10031)`; supplied computational witnesses are external exact verification, not imported Lean axioms.
- **General genus 3:** not proved; a single favorable arithmetic curve and a dominant six-parameter slice do not imply a uniform bound on \(M_3\).

## 5. Minimal Lean handoff

1. In `IterationSeventeen/OuterContraction.lean` and `InnerContraction.lean`, define **the actual polynomial maps** and the fixed-point functions, prove the two majorant pairs (1.1),(1.2) using the rational ledger, derive simple zeros and holomorphic gluing. Reuse the existing Mathlib/HodgePatch Banach constructions; do not posit a root as an input field.
2. In `IterationSeventeen/GraphMeasure.lean`, construct the actual three pushforward measures and prove their product measure mass (2.1), pairwise integrability and the six-permutation Andréief bound. Reuse `IterationFifteen.pencil_residue_determinant_lower` and `six_patch_gram`.
3. In `IterationSeventeen/FixedFinitePrimes.lean`, begin with `homogeneous_critical_candidate_zero` for all odd p outside the **nine** listed divisors, then certify each finite singular subscheme and node `F/p` unit through exact polynomial certificates; handle p=2 separately. Do not require a general homogeneous discriminant/Macaulay producer.
4. In `IterationSeventeen/StablePlaneQuartic.lean`, instantiate the actual projective family and relative adjunction; prove flat stable geometry, regularity of the total surface, 14 node counts and `D=sum_p n_p log p`, and the rank-three primitive coordinate basis.
5. In `IterationSeventeen/HodgeArithmetic.lean`, prove PSD restriction of the genuine compact Hodge pairing to the graph measures; relate the Faltings determinant norm to the integral coordinate basis with an explicit convention, then use existing arithmetic Noether/Wilms theorems as *named standard imported inputs*, not as hidden postulates.
6. The final theorem target is for the **one actual curve** \(F_{10031}=0\), with `W-3D<-8 log 2`. Audit declaration dependencies and freeze hashes. No `sorry`, `admit`, or abstract fields which simply assert the goal.

### Reproducibility

Run (Python + SymPy 1.14.0):

```
python genus3_iteration_xvii_contract_verify.py
python genus3_iteration_xvi_verify.py
```

The second verification checks all 14 actual finite-node certificates, not a finite-prime sample. Both verification scripts were run successfully in this iteration. These checks do **not** constitute a Lean kernel proof. The fixed GitHub checkout was read-only.
