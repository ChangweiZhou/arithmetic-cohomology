# Picard arithmetic integration: the actual Fitting-ideal bridge

**Research checkpoint, 9 October 2026.**  
**Curve:** $C_t:y^3=x^4+x+t$, $t\in\mathbb Z_{>0}$, $3\nmid t$.  
**Repository baseline:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification`, last inspected head `a009fce554a8396e96c0844a7ba53aaa52c3fa13`.  
**Restriction:** No genus-three modular-form divisor theorem, no genus-three precomputed Petri index. The allowed inputs are the explicit Picard geometry, basic relative duality/determinant formalism and, when needed, the general arithmetic Riemann--Roch theorem.

## 1. New result and exact scope

Let $R$ be a complete DVR of residue characteristic $p\ge5$ and $s\in R$ with $n=v_R(s)>0$. Consider the *actual* local stable-model chart, established at the paper level by normalization of the Picard blowup,

$$
 A=R[[U,V]]/(UV-s).
$$

Let $f:\mathcal C\to\operatorname{Spec}R$ be the proper flat stable genus-three curve carrying this completed chart, with genus-two and genus-one branches, and suppose the Hodge and bicanonical bases are the explicit sections from the Kummer--toric construction (verified by the special-fibre normalization sequence). Let

$$
 E=f_*\omega_{\mathcal C/R},\qquad
 F=f_*\omega_{\mathcal C/R}^{\otimes2},\qquad
 \nu:\operatorname{Sym}^2 E\to F,
$$

and denote by $Q_{\rm cot}$ the finite $R$-module obtained by pushing forward the cokernel of the canonical map $\Omega^1_{\mathcal C/R}\to\omega_{\mathcal C/R}$. The explicit primitive rational section is

$$
 \Sigma=3^{-18}\Delta^2\Omega^{\otimes9}
 \quad\text{in}\quad (\det E)^{\otimes9}\otimes_R\operatorname{Frac}(R),
$$

where $\Omega=(dz/y^2)\wedge(x\,dz/y^2)\wedge(dz/y)$, $\Delta=256t^3-27$, and the generic curve has the collision factorization $((z^2-s^6)H(z))$.

**Local Fitting-ideal theorem (conditional only on realization of the indicated global sheaf bases):** the rational section $\Sigma$ is integral, and, writing $Q_\Sigma=(\det E)^{\otimes9}/R\Sigma$,

$$
 \boxed{\operatorname{Fitt}_0^R(Q_\Sigma)
 =\operatorname{Fitt}_0^R(\operatorname{coker}\nu)\,
  \operatorname{Fitt}_0^R(Q_{\rm cot})=(s^3).}\tag{1}
$$

This equality is **stronger than matching three numerical valuations**: it is an equality of intrinsic ideals attached to three actual finite modules. It does not require an integral modular-form theorem or a general Mumford isomorphism. The remaining scheme/sheaf hypotheses are essential, not suppressed.

## 2. Cotangent defect: one copy of $R/(s)$

For the nodal hypersurface $A=R[[U,V]]/(UV-s)$, relative Kähler differentials admit the presentation

$$
 \Omega^1_{A/R}=\frac{A\,dU\oplus A\,dV}{(V\,dU+U\,dV)}.
$$

The invertible relative dualizing module is $\omega_{A/R}=A\eta$, where $\eta=dU/U=-dV/V$. The *actual canonical map* takes

$$
 dU\longmapsto U\eta,\qquad dV\longmapsto -V\eta.
$$

Its image is $(U,V)\eta$, so its cokernel is

$$
 \boxed{Q_{\rm cot,local}\simeq A/(U,V)\simeq R/(s).}\tag{2}
$$

Consequently $\operatorname{Fitt}_0^R(Q_{\rm cot,local})=(s)$ and the $R$-length is $n$. This calculation works for **every** thickness $n\ge1$, including the normal but singular total-space case $UV=\pi^n$. It is already compatible with the repository's `Mumford.NodeCotangentDefect` and `Mumford.SemistableBookkeeping` proofs. At the other points of the special fibre the morphism is smooth, hence this cokernel vanishes.

## 3. Petri defect: two copies of $R/(s)$

Use the Kummer-unit normalization near the node:

$$
 z=U^3,\qquad y=\gamma U^2,\qquad \gamma^3=(1-V^6)H(U^3),\qquad UV=s,
$$

where $\gamma$ is a unit after the harmless unramified residue extension. Set

$$
 \theta_1=s\frac{dz}{y^2}=3\gamma^{-2}V\eta,
 \quad \theta_2=z\frac{dz}{y^2}=3\gamma^{-2}U^2\eta,
 \quad \theta_3=\frac{dz}{y}=3\gamma^{-1}U\eta.
$$

The two missing integral bicanonical sections are

$$
 B_4=\frac{\theta_1\theta_2}{s}=9\gamma^{-4}U\eta^2,
 \quad B_5=\frac{\theta_1\theta_3}{s}=9\gamma^{-3}\eta^2.
$$

Together with $\theta_1^2,\theta_2^2,\theta_2\theta_3,\theta_3^2$, the two divided forms make the six-section basis, provided the global extension and special-fibre cohomology/base-change step is completed. In that basis the **geometric multiplication map** has matrix

$$
 M_\nu=\operatorname{diag}(1,1,1,1,s,s),
$$

so

$$
 \boxed{\operatorname{coker}\nu\simeq(R/(s))^{\oplus2},\qquad
 \operatorname{Fitt}_0^R(\operatorname{coker}\nu)=(s^2).}\tag{3}
$$

The matrix calculation and abstract cokernel equivalence are already kernel-checked in `PicardXLH.Presentation` and `PicardXLH.Cokernel`. Equation (3), as a claim about **this particular curve's pushforward sheaves**, still depends on the Theorem B geometric identification.

## 4. Explicit discriminant–Hodge section: three copies of $s$

Let $\Theta=\theta_1\wedge\theta_2\wedge\theta_3$. By the actual change of Hodge basis, $\Theta=s\Omega$. The quartic factorization gives

$$
 \Delta=u_\Delta s^6,\qquad u_\Delta\in R^\times.
$$

As $3\in R^\times$ in this tame case,

$$
 \begin{aligned}
 \Sigma&=3^{-18}\Delta^2(s^{-1}\Theta)^{\otimes9}\\
 &=3^{-18}u_\Delta^2s^{12-9}\Theta^{\otimes9}\\
 &=\underbrace{(3^{-18}u_\Delta^2)}_{\text{unit}}s^3\Theta^{\otimes9}.
 \end{aligned}
$$

Hence $R\Sigma\subseteq(\det E)^{\otimes9}$, with quotient isomorphic to $R/(s^3)$, and

$$
 \boxed{\operatorname{Fitt}_0^R(Q_\Sigma)=(s^3)=(s^2)(s).}\tag{4}
$$

Equations (2)--(4) prove (1). Thus the **internal coefficient-three mechanism is an ideal identity**:

$$
 \boxed{\text{explicit Hodge divisor}=\text{Petri deficiency ideal}\times\text{nodal cotangent ideal}.}
$$

This is not a universal Picard-class identity and does not assert a canonical isomorphism of determinant bundles for arbitrary curves. It is a concrete Picard-family equality on the actual integral models, once those models and bases are realized.

## 5. All finite primes, including the wild prime

For $p=3$ and $3\nmid t$, XL-E provides a potentially smooth plane quartic over a fixed extension and a Hodge basis $\Theta_{\rm good}$ with $\Omega=9\Theta_{\rm good}$. Thus

$$
 \Sigma=3^{-18}\Delta^2(9\Theta_{\rm good})^{\otimes9}
 =\Delta^2\Theta_{\rm good}^{\otimes9}.
$$

Because $\Delta$ is a 3-adic unit and the special fibre is a smooth plane quartic, the Petri map is an isomorphism and the cotangent defect is zero. All three ideals in (1) are the unit ideal. At $p=2$ and at every remaining good prime, the original smooth plane quartic has an integral residue basis up to a unit, the Petri map is an isomorphism, and again all three ideals are $(1)$.

**Conditional global corollary.** On any finite extension $L/\mathbb Q$ over which a global semistable Picard model and the indicated integral Hodge and Petri bases exist, the equality of locally principal ideals glues to

$$
 \boxed{\operatorname{Fitt}_0^{\mathcal O_L}
  \big((\det f_*\omega)^{\otimes9}/\mathcal O_L\Sigma\big)
 =\operatorname{Fitt}_0^{\mathcal O_L}(\operatorname{coker}\nu)
  \cdot\operatorname{Fitt}_0^{\mathcal O_L}\big(f_*(\omega/\Omega^1)\big).}\tag{5}
$$

No choice of a global basis for $\det f_*\omega$ occurs in (5). Taking ideal norms and dividing by $[L:\mathbb Q]$, the total finite divisor is exactly

$$
 \boxed{\deg_{\rm fin}\operatorname{div}(\Sigma)
 =3D_{\rm thick}(C_t)=\frac12\log\Delta_t.}\tag{6}
$$

This produces the finite part of Theorem C directly from three actual module quotients, rather than importing a modular discriminant relation.

## 6. The arithmetic degree and the precise remaining bridge

Equip the stable Hodge determinant with the normalized Faltings $L^2$ metric. Then the usual arithmetic degree of the explicit rational section, **once the actual adelic Hodge line is connected to the local integral bases**, gives

$$
 9h_F(C_t)=3D_{\rm thick}(C_t)-\log\|\Sigma\|_\infty.
 \tag{7}
$$

For $\epsilon=t^{-3/4}$, the complex rescaling $x=t^{1/4}X$, $y=t^{1/3}Y$ produces $Y^3=X^4+1+\epsilon X$. If $G_\epsilon$ is the Gram matrix of $dX/Y^2$, $X\,dX/Y^2$, $dX/Y$, the exponents of their scaling are $-5/12,-1/6,-1/12$ respectively, summing to $-2/3$. Therefore

$$
 \boxed{\|\Sigma\|_\infty
 =3^{-18}(256-27\epsilon^4)^2(\det G_\epsilon)^{9/2}}
 \tag{8}
$$

in the specified $L^2$ convention. This is bounded above and away from zero for $0\le\epsilon\le1$, since the complex family remains smooth and nonhyperelliptic.

**Independent Noether route, not a genus-three modular-form shortcut.** For the ordinary Arakelov self-intersection $W_{\rm Ar}=\widehat{c}_1(\bar\omega)^2/[L:\mathbb Q]$, the desired general arithmetic Noether statement in *matching* metrics is

$$
 12h_F=W_{\rm Ar}+D_{\rm thick}+\delta_F-12\log(2\pi).
 \tag{9}
$$

This can be rebuilt from determinant-of-cohomology/Deligne pairing and general arithmetic Riemann--Roch, with the nodal defect from (2) providing the finite boundary and the Quillen-to-Faltings metric comparison providing the archimedean delta invariant. The existing Lean files `Mumford.SemistableBookkeeping`, `Mumford.GlobalMumford`, `DRR.Noether.Boundary`, and `DRR.Noether.Comparison` implement significant *pieces*, but **do not instantiate the entire geometric and metric isomorphism for these Picard models**. The user's existing analytic-torsion notes already analyze the spectral normalization; nothing is recomputed here.

Combining (7) and (9) eliminates both the Hodge degree and the entire thick boundary:

$$
 \boxed{W_{\rm Ar}-3(D_{\rm thick}+\delta_F)
 =12\log(2\pi)-\frac43\log\|\Sigma\|_\infty-4\delta_F.}\tag{10}
$$

The right side is bounded and converges as $t\to\infty$ once the same-model geometric identifications and metric comparison are supplied. **Equation (10) is still conditional as an arithmetic theorem**, even though its finite ideal factorization is now explicit.

> **Metric warning:** $W_{\rm Ar}$ here is the ordinary Arakelov self-intersection on the regular semistable resolution. Replacing it with Zhang's admissible self-intersection introduces the graph epsilon correction. Likewise, replacing $D_{\rm thick}$ by the contracted-node count changes the defect by $3(D_{\rm thick}-R_{\rm red})$. Neither substitution is silent.

## 7. Minimal remaining Lean acceptance gates

| Gate | Exact missing producer | Already available |
|:--|:--|:--|
| **A** | Instantiate the proper stable normalization of the blowup and identify its actual completed local ring with $UV=s$. | XL-B2 quotient/finiteness, `PicardTerminalGeometry.UnitRecovery`; toric paper proof |
| **B** | Identify the geometric $f_*\omega$, $f_*\omega^2$ and canonical $\Omega^1\to\omega$ with the explicit modules/bases, including all global chart extensions. | XL-C/D/H formulas; `PicardXLH.Cokernel`, `Mumford.NodeCotangentDefect` |
| **C-fin** | Make the quotient $(\det f_*\omega)^9/\mathcal O_L\Sigma$ and prove the *actual* global Fitting-ideal equality (5), including the p=3 stable Hodge basis. | Present ideal arithmetic plus `PicardXLG.Normalization`, `DRR.Noether.Boundary` |
| **C-metric** | Construct the Faltings/Quillen/Deligne metric comparison on the actual Picard family and prove the same-metric Noether formula (9). | `DRR.Noether.Comparison`, `Mumford.GlobalMumford`, user's torsion normalization |

**Most important ordering:** A -> B -> C-fin -> C-metric. The finite part can be encoded entirely by Fitting ideals and explicit sections; the analytic comparison must not be smuggled into an algebraic equality of Picard classes.

## 8. Validation and scholarly boundary

The accompanying independent Python script checks the quartic and cluster discriminants, the node presentation, both Fitting generators, the full tame and wild normalization identities, normalized thickness for 84 valuations and five integer examples, and exact elimination of the arithmetic Noether ledger. All checks passed. This certifies elementary algebra only; it is **not** a Lean proof of global geometry, nor an independent proof of arithmetic Riemann--Roch.

General references, independent of the disallowed special genus-three theorem: [Stacks Project, Normalization](https://stacks.math.columbia.edu/tag/035E); [Stacks Project, Dualizing complexes](https://stacks.math.columbia.edu/tag/0E6R); [Deligne, *Le determinant de la cohomologie*](https://www.numdam.org/item/CM_1987__1987__68_1_93_0/); [Gillet--Soulé, arithmetic Riemann--Roch](https://www.numdam.org/); [Faltings' arithmetic Noether normalization, as quoted in Wilms' Oberwolfach abstract](https://ems.press/content/serial-article-files/46641). None is used as a replacement for the explicit Petri and Hodge calculations (2)--(5).
