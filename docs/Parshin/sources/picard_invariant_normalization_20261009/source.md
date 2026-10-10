# Picard XL-B → XL-D/XL-H: a grading proof of the actual tame normalization

**Research iteration, 9 October 2026.** Curve: \(C_t:y^3=x^4+x+t\). **No de Jong genus-three formula is used.** Baseline inspected: `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification@76adc3652a3bdab14918192f2211e3fac5b4cd01`.

## Theorem A (tame stable geometry; traditional algebraic geometry)

Let \(p\ge5\) and \(k=v_p(256t^3-27)>0\). After a finite extension \(L/\mathbb Q_p\), with completed DVR \(R=\mathcal O_L\), there is a proper, flat stable genus-three model \(f:X\to\operatorname{Spec}R\) of \(C_t\) with geometric special fibre the transverse union of a smooth genus-two component \(M\) and a smooth genus-one component \(E\) at exactly one separating node \(P\). If \(s\in R\) is chosen with \(s^6=d\) as below and \(v_R(s)=n\), then

\[
\widehat{\mathcal O}_{X,P}\simeq R[[U,V]]/(UV-s),\qquad n=\frac{e(L/\mathbb Q_p)k}{6}.
\]

Here \(L\) may be further enlarged unramifiedly to split residual factors and extract the cube root of the residual unit. There is **no assumption** that \(n\) is prime to \(p\). This theorem uses standard facts about finite normalization, formal completions and stable curves; it is not an end-to-end Lean statement or an independently refereed theorem.

### Step A1. Factorization and the proper base

Since \(f=x^4+x+t\) has a single ordinary double root and two distinct simple roots modulo \(p\), Hensel factorization and completion of the square give

\[
 f_t(x)=((x-r)^2-d)H(x-r),\quad z=x-r,\quad H(z)=z^2+\alpha z+\beta,
\]

where \(\beta\) and \(\alpha^2-4\beta\) are units and \(v_p(d)=k\). In fact

\[
\operatorname{Disc}((z^2-d)H)=4d(\alpha^2-4\beta)
\bigl((\beta+d)^2-\alpha^2d\bigr)^2.
\]

After a finite tame extension choose \(s^6=d\), with \(n=v_R(s)\), so \(6n=e(L/\mathbb Q_p)k\). Put

\[
B=\operatorname{Bl}_{(z,s^3)}\mathbb P^1_R,
\qquad X=\operatorname{Norm}_{L(C_t)}(B).
\]

Two affine blowup charts are \(z=s^3X_{\rm tail}\) and \(zq=s^3\). The base is proper; because \(R\) is excellent/Nagata, its relative normalization in the cubic function field is finite. Hence \(X\) is proper. It is integral and therefore torsion-free, hence flat, over \(R\). The remaining task is to identify its geometric special fibre and local rings, rather than infer stability just from properness.

### Step A2. The new normality theorem for thick nodes

For any complete DVR \(R\), any nonzero \(s=\varepsilon\pi^n\) with \(n\ge1\), write

\[
T_n=R[[U,V]]/(UV-s).
\]

Rescale \(V\) to reduce to \(UV=\pi^n\). Let

\[
S=R[[a,b]]/(ab-\pi).
\]

The ring \(S\) is a regular two-dimensional local ring: the ambient three-dimensional regular local ring has regular system \((\pi,a,b)\), and \(ab-\pi\) is a regular parameter (it lies in the maximal ideal but not its square). Thus \(S\) is a normal domain.

Give \(S\) a \(\mathbb Z/n\mathbb Z\)-grading with \(\deg(a)=1,\deg(b)=-1,\deg(R)=0\). Its relation \(ab=\pi\) is homogeneous. Every series has a unique completed Laurent-normal form

\[
 c_0+\sum_{j\ge1}c_j a^j+\sum_{j\ge1}d_j b^j,
 \quad c_j,d_j\in R,
\]

obtained by replacing mixed monomials \(a^ib^j\) by \(\pi^{\min(i,j)}a^{i-j}\) or \(\pi^{\min(i,j)}b^{j-i}\). The sums in each coefficient converge \(\pi\)-adically. Uniqueness follows by reducing modulo \(\pi^m\) successively and comparing Laurent exponents; equivalently, from the embedding into the restricted Laurent-series ring of the generic annulus. The degree-zero series are precisely those using \(a^{jn}\) and \(b^{jn}\). Thus substitution \(U\mapsto a^n,V\mapsto b^n\) gives a **ring equivalence**

\[
\boxed{S_0\simeq R[[U,V]]/(UV-\pi^n)=T_n.}
\]

It follows that \(T_n\) is a normal domain: if \(x\in\operatorname{Frac}(S_0)\) is integral over \(S_0\), it is integral over \(S\), hence belongs to \(S\) by normality. Writing \(x=\sum_{i\in\mathbb Z/n}x_i\), multiply by a nonzero denominator \(b\in S_0\) such that \(bx\in S_0\). Since \(S\) is a domain and the grading direct, \(bx_i=0\) for \(i\ne0\), hence all such \(x_i\) vanish. So \(x\in S_0\). No averaging, roots of unity, or hypothesis \(p\nmid n\) is used. For \(n=1\), \(T_n\) is regular; for \(n>1\), it is a normal \(A_{n-1}\)-type hypersurface.

This closes the **normality** premise which `PicardTerminalGeometry.IntegralClosure` left abstract.

### Step A3. Injectivity and birationality of the *completed cubic cover*

At the base node, after completion let

\[
B_0=R[[z,q]]/(zq-s^3),\quad
C=(1-q^2)H(z)\in B_0^\times,\quad
A_0=B_0[y]/(y^3-z^2 C).
\]

Since \(p\ne3\), after an unramified residue extension the residue of \(\beta\) has a cube root. Hensel lifting in the complete local ring \(B_0\) supplies a unit \(\gamma\in B_0\) with \(\gamma^3=C\).

Put \(T=R[[U,V]]/(UV-s)\). A **second**, independent \(\mathbb Z/3\mathbb Z\)-grading on \(T\), of weights \(\deg(U)=1,\deg(V)=-1\), gives

\[
T_0\cong B_0,
\quad z\mapsto U^3,\quad q\mapsto V^3.
\]

Under this embedding, \(\gamma\) has degree zero. Define an actual finite homomorphism

\[
\iota:A_0\longrightarrow T,\quad
z\mapsto U^3,\quad q\mapsto V^3,\quad y\mapsto \gamma U^2.
\]

Its defining relations hold because \(U^3V^3=s^3\) and \((\gamma U^2)^3=z^2C\). **Injectivity:** \(A_0\) is free over \(B_0\) with basis \((1,y,y^2)\), as the polynomial is monic. Their images lie in three distinct grading components of \(T\), of weights \(0,2,1\), and are nonzero multiples of \(1,U^2,U^4\). Since \(T\) is a domain and \(B_0\hookrightarrow T\), the map is injective. This avoids an unproved torsion-freeness hypothesis on the source.

**Finiteness:** every bivariate formal series in \(U,V\) is a finite \(B_0\)-linear combination of cube-residue monomials; after using \(UV=s\), the five monomials \(1,U,U^2,V,V^2\) span \(T\) over \(B_0\). This formal-series decomposition is already proved in the GitHub module `PicardToricIntegration.SeriesDecomposition`; polynomial-coordinate arguments alone would not suffice.

**Birationality:** in the fraction field of \(A_0\),

\[
\boxed{U=\frac{z\gamma}{y},\qquad V=\frac{s}{U}.}
\]

Indeed \((z\gamma/y)^3=z^3 C/y^3=z\). These elements recover both toric generators. Hence \(\operatorname{Frac}(A_0)=\operatorname{Frac}(T)\).

Since \(T\) is finite and birational over the domain \(A_0\) and is normal, it is the **actual integral closure**, not just a candidate quotient. The complete local ring of the geometric normalization is therefore \(T\), using compatibility of normalization with completion in the excellent, geometrically normal generic-fibre situation.

### Step A4. Exhaustive non-node chart check

* **Tail:** on \(z=s^3X,\ y=s^2Y\), the integral covering chart is \(Y^3=(X^2-1)H(s^3X)\). Its special fibre is \(Y^3=\beta(X^2-1)\), smooth at all finite points: the simultaneous vanishing of the two partials \(3Y^2\) and \(2\beta X\) contradicts the equation. It has three total branch points \(X=\pm1,\infty\), so \(g(E)=1\) by tame Riemann–Hurwitz. Its point at infinity is precisely the common node chart, not an unexamined missing point.
* **Main:** away from \(z=0\) on \(q=0\), the special covering equation is \(y^3=z^2H(z)\). If \(y\ne0\), the \(y\)-partial is a unit; at a zero of \(H\), the \(z\)-partial is a unit since \(H\) has distinct simple roots and \(z\ne0\). Its normalization is a cyclic triple cover branched at \(z=0\), the two simple roots of \(H\), and infinity, so \(g(M)=2\). The two remaining main branch points are already smooth in this original chart.
* **Infinity of original line:** the projective quartic has its unique point \([0:1:0]\), with \(\partial F/\partial Z=1\); it is smooth there.
* **Intersection:** the completed normalized ring is the single normal toric node \(UV=s\). Its special fibre is \(UV=0\): two branches, each reduced, intersecting once.

The chart coverage shows precisely two geometrically irreducible smooth special components of multiplicity one, and no other singularities. The nodal dualizing sheaf has positive degree on each: \(\deg\omega|_M=3\), \(\deg\omega|_E=1\). Therefore \(X\to\operatorname{Spec}R\) is **stable**, not merely proper and flat. This establishes the tame Theorem A at the level of traditional algebraic geometry, relying on the standard normalization/completion theorems identified in the references.

## Theorem B (mathematical Hodge/Petri realization on this actual model)

Assuming Theorem A and the standard Gorenstein relative dualizing and cohomology/base-change theorems, the three forms

\[
\theta_1=s\frac{dz}{y^2},\qquad
\theta_2=z\frac{dz}{y^2},\qquad
\theta_3=\frac{dz}{y}
\]

form an \(R\)-basis of \(f_*\omega_{X/R}\). In the actual completed toric node chart, write \(\eta=dU/U=-dV/V\); direct differentiation gives

\[
\theta_1=3\gamma^{-2}V\eta,\quad
\theta_2=3\gamma^{-2}U^2\eta,\quad
\theta_3=3\gamma^{-1}U\eta.
\]

At the vertical generic points and away from the node, the forms are regular: on the tail \(\theta_1=dX/Y^2,\theta_2=s^2X dX/Y^2,\theta_3=s\,dX/Y\); on the main, the normalized forms restrict to \(dz/u\) and \(H(z)dz/u^2\), where \(u^3=zH(z)^2\). At simple branch points, the tame ramification parameter shows regularity; the infinity chart is already smooth. Since the normal total surface has an invertible relative dualizing sheaf, regularity at every codimension-one point implies global extension.

In the special fibre \(\theta_1\) restricts to a nonzero differential on \(E\), while \(\theta_2,\theta_3\) restrict to a basis of \(H^0(M,\omega_M)\): at the attachment point their orders are \(1,0\). The separating-node normalization sequence gives \(h^0(\omega_{X_0})=g(M)+g(E)=3\). Cohomology/base-change and Nakayama then give the claimed **actual Hodge lattice**, with \(\Theta=\theta_1\wedge\theta_2\wedge\theta_3=s\Omega\).

For the bicanonical pushforward, the actual rational sections

\[
B_0=\theta_1^2,\quad B_1=\theta_2^2,\quad
B_2=\theta_2\theta_3,\quad B_3=\theta_3^2,\quad
B_4=\frac{\theta_1\theta_2}{s},\quad
B_5=\frac{\theta_1\theta_3}{s}
\]

are regular in all codimension-one charts and at the node: there \(B_4=9\gamma^{-4}U\eta^2\), \(B_5=9\gamma^{-3}\eta^2\). Their restrictions to \(M\) have distinct orders \(2,1,0,-1,-2\), giving a basis of \(H^0(M,\omega_M^2(2P))\) of dimension five. On \(E\), \(B_0\) is nonzero and \(B_5\) has a matching double-pole leading coefficient \(9\gamma(P)^{-3}\) on the two branches. The normalization sequence for \(\omega_{X_0}^2\) imposes one matching condition on \(5+2\) dimensions, leaving six. Hence the six sections form the actual \(R\)-basis of \(f_*\omega^2\) by base change and Nakayama.

In these bases the geometric multiplication \(\operatorname{Sym}^2 f_*\omega\to f_*\omega^2\) has matrix

\[
\operatorname{diag}(1,1,1,1,s,s),\qquad
\boxed{\operatorname{coker}\nu\cong (R/(s))^2.}
\]

This realizes the **mathematical geometric content** of XL-D and XL-H on the actual model, without using a genus-three modular-form divisor result.

## Exact certification boundary and next Lean target

* **Traditional mathematics:** The tamely ramified local Theorem A and corresponding Hodge/Petri Theorem B now have one continuous proof using explicit invariant rings, actual finite normalization, the exhaustive chart check, and standard general geometric theorems. The Hensel and completion steps require independent formal or referee review; this manuscript does not certify itself.
* **Lean:** No full scheme-level Theorem A/B build is claimed. Codex already proved formal cube substitution and finiteness, the local adjunction-module identities, and abstract Petri cokernel; its explicit remaining obligations were normality, injection, generic birationality and the global scheme/sheaf identification. The invariant-ring proof directly targets the **first three**. The fourth requires applying the established local results to the true blowup/normalization scheme and then proving relative dualizing pushforward/base-change results.
* **Arithmetic C:** The direct Deligne-section criterion \(\Psi=j_\nu^{\otimes3}(\Sigma)\in\langle\omega,\omega\rangle^3\) and the thickness-weighted arithmetic degree identity still require a global number-field model plus the chosen Hermitian metrics. The stronger contracted/reduced-node version is a separate open question. No de Jong theorem enters either stage.

### Concrete Lean producers required before declaring Theorem A/B complete

1. Construct the completed gradings and the ring equivalences \(S_0\simeq T_n\), \(T^{\mu_3}\simeq B_0\), with **no condition \(p\nmid n\)**. Prove `IsDomain` and `IsIntegrallyClosed` for the actual `SeriesNode s` from these equivalences.
2. Construct the **injective** completed-cover map with the three distinct character summands; prove fraction-field equality using \(U=z\gamma/y\); apply the existing `PicardTerminalGeometry.IntegralClosure` theorem to remove its normality/fraction-field hypotheses.
3. Identify the normalization with the actual blowup atlas; use completion-compatible normality, and prove the non-node Jacobian smoothness, relative flatness, two component genera and nodality.
4. Instantiate the relative dualizing sheaf and `f_*\omega`, `f_*\omega²`; promote the explicit sections by codimension-one extension and base-change. Then identify the **actual geometric** Petri multiplication with the existing diagonal module map.

### General references (not genus-three special theorems)

* Stacks Project, [normal rings](https://stacks.math.columbia.edu/tag/037B) and [normalization](https://stacks.math.columbia.edu/tag/035E).
* Stacks Project, [normalization and completion of models](https://stacks.math.columbia.edu/tag/0C2T), [base change to completion](https://stacks.math.columbia.edu/tag/0BG4).
* Stacks Project, [relative dualizing sheaf for Gorenstein curves](https://stacks.math.columbia.edu/tag/0E6R).

No Lean kernel audit was run on these new mathematical arguments. No completed global arithmetic inequality is claimed here.
