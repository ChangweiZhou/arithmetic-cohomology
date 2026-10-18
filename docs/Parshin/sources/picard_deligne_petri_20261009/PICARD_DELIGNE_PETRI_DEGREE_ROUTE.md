# Picard thickness inequality through Deligne pairing and the Petri map

**Independent mathematical iteration, 9 October 2026.**  
**Baseline:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification` at `a009fce554a8396e96c0844a7ba53aaa52c3fa13`.  
**Prohibition:** No theorem of Robin de Jong is used, including the genus-three modular-form divisor theorem or Petri-index formulas. The allowed general inputs are determinant of cohomology, relative Serre duality, Deligne pairing and its metric, and continuity of intrinsic Hermitian structures in smooth families.

## Abstract

There is a simpler end-to-end route to the **Picard-family thickness-weighted** inequality than either the primitive modular-form shortcut or the arithmetic Noether route. A general, *integral* determinant-of-cohomology identity and relative Serre duality give

\[
\langle\omega,\omega\rangle\simeq\lambda_2\otimes\lambda_1^{-1},\qquad
\lambda_m=\det Rf_*\omega^m.
\tag{1}
\]

For the genus-three Picard pencil, the canonical multiplication map is generically an isomorphism and has explicitly computed local cokernel $(R/(s))^2$ at every tame separating node. Thus, for its actual arithmetic model,

\[
\langle\omega,\omega\rangle\simeq\lambda_1^3\otimes\mathcal O(I_{\mathrm{Petri}}),\qquad I_{\mathrm{Petri}}=2D_{\mathrm{thick}}.
\tag{2}
\]

The explicitly constructed rational Hodge section $\Sigma=3^{-18}\Delta^2\Omega^9$ has divisor $3D_{\rm thick}$. Taking arithmetic degrees and retaining the (possibly nonzero) **archimedean metric ratio** of (1) gives an exact Picard-family defect formula with no arithmetic Noether theorem and no genus-three modular-form results. The archimedean terms extend smoothly to the compact family $Y^3=X^4+1+\epsilon X$, $0\le\epsilon\le1$, yielding the desired bounded defect and convergence.

**Status:** The argument is a complete *conditional reduction* from the actual stable-model and Hodge/Petri-basis hypotheses (Theorems A and B) to the arithmetic thickness inequality, using the general Deligne determinant-of-cohomology identity. Theorems A and B are supported by the existing paper-level constructions but remain uninstantiated end-to-end in Lean. We do not claim a new Lean build or unconditional scheme-level formalization.

## 1. Precisely what is assumed geometrically

Fix a positive integer $t$ with $3\nmid t$ and put
\[C_t:y^3=x^4+x+t,\qquad \Delta_t=256t^3-27>0.\]
Choose a number field $L$ where a proper flat stable model $f:\mathcal C\to S=\operatorname{Spec}\mathcal O_L$ exists. Let $\omega=\omega_{\mathcal C/S}$. For arithmetic self-intersection, either use the Deligne self-pairing of the stable Gorenstein model or the regular semistable desingularization, with the standard crepant/rational-double-point comparison checked.

**Gate A:** The model has smooth nonhyperelliptic reduction except at the tame places $p\ge5$ dividing $\Delta_t$, where each geometric singularity is a single separating node, with $L$-normalized thickness $n_v=e_vk_p/6$ and genus-two/elliptic components. At $p=3$ it has potential smooth plane-quartic reduction over the explicit XL-E extension; at $p=2$ it has smooth plane-quartic reduction. There are no further singularities.

**Gate B:** The relative Hodge pushforwards
\[E=f_*\omega,\qquad F=f_*\omega^2\]
are locally free of ranks $3$ and $6$, and the geometric Petri multiplication $\nu:\operatorname{Sym}^2E\to F$ has local Smith matrix $\mathrm{diag}(1,1,1,1,s,s)$ at a tame separating node, where $uv=s$ is its smoothing parameter. At every good place it is an isomorphism. This requires actual geometric identification of the six quadratic sections, not merely the previously compiled abstract six-coordinate matrix.

These two gates imply, with normalized weighted arithmetic degrees,
\[
D=D_{\rm thick}(C_t)=\frac16\log\Delta_t,
\qquad I=\deg_{\rm fin}\operatorname{div}(\det\nu)=2D.
\tag{3}
\]

The local proof of the second equality is direct: $\det\nu=s^2$, whence $\operatorname{length}_R\operatorname{coker}\nu=2v_R(s)$; the defect is zero on a smooth nonhyperelliptic plane quartic. No special moduli theorem is needed.

## 2. An **integral** Deligne determinant identity, without taking twelfth roots

For a line bundle $M$ on a proper flat family of curves, denote $\lambda(M)=\det Rf_*M$. The general determinant-of-cohomology description of Deligne pairing gives the natural algebraic isomorphism
\[
\langle M,N\rangle\simeq \lambda(M\otimes N)\otimes\lambda(M)^{-1}\otimes\lambda(N)^{-1}\otimes\lambda(\mathcal O_{\mathcal C}).
\tag{4}
\]
Take $M=N=\omega$. Relative Serre duality for this Gorenstein family identifies $\lambda(\mathcal O_{\mathcal C})\simeq\lambda(\omega)$: indeed $H^0\mathcal O\simeq\mathcal O_S$, $R^1f_*\mathcal O\simeq(f_*\omega)^\vee$, and $R^1f_*\omega\simeq\mathcal O_S$. Thus
\[
\boxed{\langle\omega,\omega\rangle\simeq\lambda_2\otimes\lambda_1^{-1}.}
\tag{5}
\]

The identity is already an actual isomorphism of invertible sheaves, **not merely a class in the Picard group and not a twelfth power**. It does not assert an isometry under the natural $L^2$ and Deligne metrics.

For $E$ of rank three, $\det(\operatorname{Sym}^2E)\simeq (\det E)^4$. Consequently the generically invertible Petri determinant is a section of
\[
\mathscr P:=\lambda_2\otimes\lambda_1^{-4}.
\]
Its effective vanishing divisor $I_{\rm Petri}$ provides an integral isomorphism of lines
\[
\mathscr P\simeq\mathcal O_S(I_{\rm Petri}).
\]
Combine this with (5) to obtain the promised **integral** relation
\[
\boxed{\langle\omega,\omega\rangle\simeq\lambda_1^{\otimes3}\otimes\mathcal O_S(I_{\rm Petri}).}
\tag{6}
\]
The local Petri matrix from Gate B makes $I_{\rm Petri}=2D$ as a divisor, not just numerically.

This recovers the algebraic side of the classical Noether relation directly from the Petri map for our family, but does not require an arithmetic Riemann--Roch or modular-form divisor theorem.

## 3. The independent explicit Hodge section

XL-A/XL-D/XL-E give, again subject to the actual global Hodge realization in Gate B, the nonzero rational section
\[
\Sigma_t=3^{-18}\Delta_t^2\Omega^{\otimes9}\in\lambda_1^{\otimes9}\otimes L.
\]
At a tame Picard node, $\Delta_t=u_\Delta s^6$ and the integral Hodge basis has determinant $\Theta=s\Omega$, so
\[
\Sigma_t=(3^{-18}u_\Delta^2)s^3\Theta^{\otimes9},
\]
with the prefactor a unit. At $3$ the wild frame has $\Omega=9\Omega_{\rm good}$ and $\Delta_t$ is a unit; hence $\Sigma_t=\Delta_t^2\Theta_{\rm good}^{\otimes9}$ is a unit. At every other good prime it is also a unit. Therefore
\[
\boxed{\deg_{\rm fin}\operatorname{div}(\Sigma_t)=3D.}
\tag{7}
\]
The earlier Fitting equality $\operatorname{Fitt}_0(Q_\Sigma)=\operatorname{Fitt}_0(\operatorname{coker}\nu)\operatorname{Fitt}_0(Q_{\rm cot})$ remains a local and global consistency check, since the cotangent defect has divisor $D$.

**Important categorical warning:** The quotients need not be isomorphic. Locally $Q_\Sigma\simeq R/(s^3)$, whereas $\operatorname{coker}\nu\oplus Q_{\rm cot}\simeq (R/(s))^3$; they have the same Fitting ideal but different annihilators in general. The usable global objects are determinant lines and divisor ideals, not an asserted module isomorphism.

## 4. The metrized arithmetic identity that replaces Noether

At complex places put the natural Faltings $L^2$ metric on $\lambda_1=\det f_*\omega$ and the natural $L^2$ metric on $\lambda_2=\det f_*\omega^2$, using the intrinsic Arakelov metric of $\omega$. Equip $\langle\omega,\omega\rangle$ with its intrinsic Deligne metric. Their ratio under the algebraic isomorphism (5) is a positive real scalar on the complex fibre; write
\[
B(C)=\log\frac{\|\phi(\ell)\|_{\lambda_2\lambda_1^{-1},L^2}}{\|\ell\|_{\langle\omega,\omega\rangle,\rm Deligne}},
\tag{8}
\]
independent of the nonzero local line element $\ell$. There is **no claim** that $B(C)=0$. The ratio is intrinsic and continuous (indeed smooth on a smooth family after standard analytic regularity) in the complex moduli parameter.

Write $h=\widehat{\deg}\bar\lambda_1$, $h_2=\widehat{\deg}\bar\lambda_2$, $W=\widehat{\deg}\langle\bar\omega,\bar\omega\rangle$, all divided by $[L:\mathbb Q]$, and let $P(C)>0$ be the product-normalized archimedean norm of the **actual** Petri determinant. The rational-section arithmetic degree formula applied to (6) gives
\[
\boxed{h_2-4h=2D-\log P(C).}\tag{9}
\]
Taking degrees in (5) with the metric ratio (8) gives
\[
\boxed{W=h_2-h+B(C).}\tag{10}
\]
Finally the explicit section (7), with $S(C)=\|\Sigma_t\|_\infty>0$, gives
\[
\boxed{9h=3D-\log S(C).}\tag{11}
\]
Eliminate $h_2,h$: from (9) and (10), $W=3h+2D-\log P+B$; from (11), $3h=D-\frac13\log S$. Consequently
\[
\boxed{W-3(D+\delta_F(C))=B(C)-\log P(C)-\frac13\log S(C)-3\delta_F(C).}
\tag{12}
\]
This is the new terminal formula. It does not invoke arithmetic Noether, general arithmetic Grothendieck--Riemann--Roch, an integral Mumford twelfth-root comparison, a Quillen/Faltings isometry, or any special genus-three modular-form divisor statement. It does require the general determinant-of-cohomology--Deligne pairing identity (4) and the stated intrinsic metric definitions.

## 4.1 Explicit Petri norm from finite Hodge and bicanonical Gram matrices

There is no spectral-determinant computation hidden in $P(C)$. Fix any ordered basis $e_1,e_2,e_3$ of $H^0(C,\omega)$ and order the six quadratic products $e_ie_j$ for $i\le j$. Let $G_1$ be the $3\times3$ Hermitian Gram matrix of $e_i$ under its natural $L^2$ pairing and let $G_2$ be the $6\times6$ Gram matrix of the six products under the $L^2$ pairing on $H^0(C,\omega^2)$ induced from the Arakelov metric.

Equip $\operatorname{Sym}^2 H^0(C,\omega)$ with the **quotient** Hermitian metric induced from $H^0(C,\omega)^{\otimes2}$. In an orthogonal basis the diagonal products have squared lengths $g_i^2$, while the three off-diagonal products have squared lengths $g_i g_j/2$. Thus

\[
\det G_{\operatorname{Sym}^2}=2^{-3}(\det G_1)^4,
\qquad
\boxed{P(C)=2^{3/2}\frac{\sqrt{\det G_2}}{(\det G_1)^2}.}
\tag{12a}
\]

This is valid precisely when the quadratic multiplication is an isomorphism, as on every smooth nonhyperelliptic genus-three curve. Alternative standard conventions for the metric on the symmetric square change only the **fixed** factor $2^{3/2}$, independent of $C$. Formula (12a) supplies an entirely finite-dimensional analytic realization of the Petri norm in (12), with smooth dependence on $C_\epsilon$. It does not evaluate the separate Deligne-metric ratio $B(C)$.

## 5. Boundedness, finite limit, and rate from smooth compactness

Over $\mathbb C$, the rescaling $x=t^{1/4}X$, $y=t^{1/3}Y$ identifies $C_t$ with
\[
C_\epsilon:\quad Y^3=X^4+1+\epsilon X,\qquad \epsilon=t^{-3/4}\in(0,1].
\]
Its discriminant is $256-27\epsilon^4\ge229$, so every $C_\epsilon$ for $\epsilon\in[0,1]$ is a smooth plane quartic and hence nonhyperelliptic.

1. The Petri determinant is a nowhere-zero holomorphic section on this smooth nonhyperelliptic family. Thus $P(C_\epsilon)>0$ varies continuously, and $\log P$ is bounded.
2. The Deligne metric, the intrinsic Arakelov metric, and the $L^2$ metrics on $\lambda_1$ and $\lambda_2$ vary continuously; hence $B(C_\epsilon)$ is bounded.
3. The rational Hodge section norm $S(C_\epsilon)$ is explicitly $3^{-18}(256-27\epsilon^4)^2(\det G_\epsilon)^{9/2}$ in the chosen Hodge metric convention, and is positive and bounded above/below.
4. Faltings' $\delta_F$ is continuous on a smooth proper family; the user's analytic-torsion estimates may give explicit one-sided constants but no fresh spectral calculation is needed.

It follows directly from (12) that
\[
\boxed{W(C_t)-3(D(C_t)+\delta_F(C_t))=O(1),\quad 3\nmid t,\ t\to\infty.}
\tag{13}
\]
The defect converges to the finite value obtained by substituting $\epsilon=0$ on the right of (12). Since the family has an isomorphism $C_\epsilon\simeq C_{-\epsilon}$ given by $(X,Y)\mapsto(-X,Y)$, and all four quantities are intrinsic smooth functions of $\epsilon$, their first real derivatives vanish at zero. Under the stated $C^2$ regularity of the metrics, the convergence rate is $O(\epsilon^2)=O(t^{-3/2})$.

Finally $D=\frac16\log\Delta_t=\frac12\log t+O(1)$, so $W/[3(D+\delta_F)]\to1$. This is the **Picard-family thickness-weighted** result, not Parshin's stronger contracted-node statement.

## 6. What actually remains open

**Mathematical inputs:** The general Deligne pairing isomorphism (4), relative duality and the continuity of canonical complex metrics are standard external mathematical results, not rederived inside this paper. The explicit Picard global stable model and the sheaf-level Hodge/Petri basis identifications, including descent from unramified Kummer extensions and regular-resolution comparison, need independent referee-level verification.

**Lean implementation:** The actual $\mathcal C\to\operatorname{Spec}\mathcal O_L$, $f_*\omega$, $f_*\omega^2$, and the geometric Petri determinant are still uninstantiated. The Deligne determinant-of-cohomology--pairing isomorphism with its *actual* scheme-level geometric inputs and archimedean norm comparison is also not complete. This round is a traditional mathematical **reduction and a new proof of the conditional implication**, not end-to-end Lean certification.

**Critical acceptance gates:** (A) actual global stable model plus local geometry; (B) actual global Hodge and bicanonical bases; (C1) genuine geometric determinant-of-cohomology/Deligne-pairing equivalence; (C2) compatibility of the Deligne and $L^2$ metrics on the smooth complex family, with continuity and not necessarily an isometry; (C3) rational-section arithmetic-degree identities. These are more economical than constructing the whole arithmetic Noether theory.

**Sources (only general results):** Deligne's determinant-of-cohomology construction; general relative Serre duality; basic determinant functors and the ordinary Deligne pairing metric. For a public exposition of formula (4), see D. V. Osipov, *Local analog of the Deligne--Riemann--Roch isomorphism for line bundles in relative dimension 1*, Izv. Math. 88 (2024), §1.5, https://doi.org/10.4213/im9532e. No banned result is used.
