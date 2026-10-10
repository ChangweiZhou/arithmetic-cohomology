# Picard terminal geometry: stable normalization, global Hodge--Petri lattices, and the intrinsic arithmetic defect

**Research iteration, 9 October 2026.**  
**Family:** \(C_t:y^3=x^4+x+t\), with \(t\geq1\) an integer and \(3\nmid t\).  
**Repository baseline:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification`, commit `41507b0c3884578d7efa46e243df4b5f20648c42`.  
**Proof status:** A self-contained *traditional mathematical* argument using the listed published theorems and explicitly checked local identities. **Not** a Lean formalization of the proper scheme, dualizing sheaf, or arithmetic intersection. This report deliberately distinguishes the thickness-weighted stable boundary from Parshin's contracted/reduced count.

## The theorem and the corrected target

Write \(\Delta_t=256t^3-27>0\), \(D_{\mathrm{th}}(C_t)\) for the normalized **thickness-weighted** stable boundary, \(\delta_F(C_t)\) for Faltings' analytic delta, and \(W_{\mathrm{Ar}}(C_t)\) for the normalized Arakelov self-intersection with one fixed metric convention.

**Theorem (Picard tame stable model).** At every \(p\geq5\) dividing \(\Delta_t\), after finite tame base change the proper stable model has a smooth genus-two component \(M\) and a smooth genus-one component \(E\), joined by exactly one separating node. Its normalized thickness is \(v_p(\Delta_t)/6\). The completed local ring is \(R[[u,v]]/(uv-s)\), where \(s^6=d\), \(v_p(d)=v_p(\Delta_t)\). The stable Hodge lattice has basis

\[
\theta_1=s\,\frac{dx}{y^2},\qquad
\theta_2=(x-r)\frac{dx}{y^2},\qquad
\theta_3=\frac{dx}{y}.
\]

Its integral Petri multiplication map has cokernel \((R/(s))^{\oplus2}\). At \(p=2\) there is good reduction; at \(p=3\), for \(3\nmid t\), there is potential good reduction over the fixed extension \(\mathbb Q_3(\sqrt[3]{2},\sqrt[8]{3})\) and the rational Hodge frame differs from a good integral frame by the scalar \(9\).

**Corollary (intrinsic arithmetic comparison).** With the stable Faltings height and arithmetic Noether theorem in a single normalization,

\[
D_{\mathrm{th}}(C_t)=\frac16\log\Delta_t,\qquad
W_{\mathrm{Ar}}(C_t)-3\bigl(D_{\mathrm{th}}(C_t)+\delta_F(C_t)\bigr)=O(1).
\]

The difference in the second formula actually converges as \(t\to\infty\), \(3\nmid t\), and the ratio \(W_{\mathrm{Ar}}/[3(D_{\mathrm{th}}+\delta_F)]\) tends to 1. Neither statement is Parshin's reduced-boundary inequality: the latter replaces \(D_{\mathrm{th}}\) by a contracted-node cost \(R_{\mathrm{red}}\) and includes the normalized number-field discriminant.

## 1. Generic tame double-root classification

For \(p\geq5\), \(f=x^4+x+t\) has no triple root modulo \(p\): its second derivative is \(12x^2\), so a hypothetical triple root forces \(x=0\), contradicting \(f'(0)=1\). Nor can it have two distinct double roots, because \(f=(x-a)^2(x-b)^2\) together with the zero cubic coefficient forces \(a+b=0\) and hence a zero linear coefficient. Thus a singular reduction has exactly one double root and two distinct simple roots.

By Hensel factorization after an unramified extension,

\[
f(x)=(z^2-d)H(z),\qquad z=x-r,\qquad H(z)=z^2+\alpha z+\beta,
\]

where \(\beta\) and \(\operatorname{Disc}(H)\) are units. The exact product-discriminant formula is

\[
\operatorname{Disc}(f)=4d(\alpha^2-4\beta)
\bigl((\beta+d)^2-\alpha^2d\bigr)^2.
\]

Therefore \(v_p(d)=k:=v_p(\Delta_t)\). Since \(p\nmid6\), adjoining \(s\) with \(s^6=d\), including the necessary unramified unit roots, is tame. If \(R\) is the resulting complete DVR with ramification index \(e\), then \(n=v_R(s)=ek/6\), and \(e_{\min}=6/\gcd(6,k)\).

## 2. One global definition; properness and flatness

Let \(B\) be the blowup of \(\mathbb P^1_R\) at the ideal \((z,s^3)\) supported at the collision point. It has affine charts

\[
B_{\mathrm{tail}}:\ z=s^3X,
\qquad B_{\mathrm{node/main}}:\ zq=s^3,
\qquad q=X^{-1}\text{ on the overlap}.
\]

**Define globally** \(\mathcal C=\operatorname{Norm}_{L(C_t)}B\), the integral closure of the blowup inside the degree-three extension \(L(x,y)/L(x)\). The blowup is proper and of finite type over an excellent DVR. The integral closure in a finite extension is finite; therefore \(\mathcal C\to\operatorname{Spec}R\) is proper and of finite presentation. Since the normalized cover is integral, it is torsion-free as an \(R\)-module on every affine chart, hence flat over the DVR. The generic fibre is the smooth projective curve \(C_t\). This global definition makes **scheme gluing automatic**. The remaining task is to identify its local normalizations, not to glue a collection of postulated quotients.

Relevant established results: Stacks [035E](https://stacks.math.columbia.edu/tag/035E), [0C2T](https://stacks.math.columbia.edu/tag/0C2T), and the finiteness of normalization for Nagata schemes.

## 3. The exact completed integral closure at the collision node

The completed source cover ring at the base node is

\[
B_0=\frac{R[[z,q,y]]}{(zq-s^3,\;y^3-z^2 C)},\qquad
C=(1-q^2)H(z),\quad C(0,0)=\beta\in R^\times.
\]

Define a finite \(B_0\)-algebra by adjoining \(u,v\) and imposing

\[
zC^2=u^3,\quad q=C^2v^3,\quad yC=u^2,\quad uv=s.
\tag{3.1}
\]

Both \(u\) and \(v\) satisfy monic cubics over \(B_0\), so the algebra is finite. The defining equations imply \(zq=s^3\) and \(y^3=z^2C\); no cover equation has been assumed away. Inverting \(s\) makes \(z,q,y,C\) units. The inverse rational coordinates are

\[
u=\frac{y^2}{z},\qquad v=\frac{s}{u}.
\]

Thus the finite map is an isomorphism after inverting \(s\). The completed source ring \(B_0\) is \(s\)-torsion-free: the base \(R[[z,q]]/(zq-s^3)\) is \(s\)-torsion-free, and adjoining \(y\) by a **monic cubic** makes \(B_0\) free of rank three over it. Consequently the finite map is injective, not merely generically a rational correspondence.

Eliminate \(y\) using \(y=u^2/C\), and consider

\[
F_z=zC^2-u^3,\qquad F_q=q-C^2v^3.
\]

Their Jacobian with respect to \((z,q)\), evaluated at the maximal ideal \((\pi,z,q,u,v)\), is

\[
\left.\frac{\partial(F_z,F_q)}{\partial(z,q)}\right|_0
=\begin{pmatrix}\beta^2&0\\0&1\end{pmatrix}.
\]

Its determinant is a unit. The formal implicit-function theorem therefore solves \(z,q\) uniquely as power series in \(u,v\), yielding an **actual isomorphism of complete local algebras**

\[
A\simeq R[[u,v]]/(uv-s).
\tag{3.2}
\]

For \(s=\varepsilon\pi^n\) this is a two-dimensional domain satisfying \(S_2\) (hypersurface) and \(R_1\) (its only possible nonregular point is the closed point). It is normal, including when \(n>1\). The map \(B_0\to A\) is finite, injective, birational and normal, hence is the **integral closure** of \(B_0\) in its fraction field. Excellence gives the compatibility between this completed computation and the actual finite normalization of \(B\), so \((3.2)\) is the completed local ring of \(\mathcal C\). The construction does not presuppose that the original quotient ring is normal.

The special fibre is \(uv=0\): exactly two smooth branches, one node, and smoothing thickness \(n\). This is the missing identification that turns XL-B2's *finite candidate* into the *actual normalization*.

## 4. Exhaustion of all other points and the two components

On the affine tail chart, use \(y=s^2Y\). The normalized cover has equation

\[
Y^3=(X^2-1)H(s^3X).
\]

Modulo the maximal ideal this is \(Y^3=\bar\beta(X^2-1)\). Its partial derivatives \(3Y^2\) and \(-2\bar\beta X\) cannot vanish simultaneously on this curve, so this chart is smooth. The missing point \(X=\infty\) is already the node chart (3.2). The projective normalization has three totally ramified branch points \(X=\pm1,\infty\), giving genus one by Riemann--Hurwitz.

On the main chart away from \(z=0\), the equation is

\[
y^3=(z^2-s^6)H(z),\qquad z\in R^\times.
\]

If \(y\ne0\) on the special fibre, \(3y^2\) is a unit. If \(y=0\), then \(H(z)=0\) and the derivative in \(z\) is \(-z^2H'(z)\), a unit. Hence the main chart is smooth there. At \(z=0\) we have (3.2). At the original point at infinity, the homogeneous plane quartic \(Y^3Z-X^4-XZ^3-tZ^4\) has \(\partial F/\partial Z=1\) at \([0:1:0]\), so is also smooth.

The normalized main function field is

\[
u^3=zH(z)^2,\qquad yH(z)=u^2.
\]

The branch exponents at \(z=0\), the roots of \(H\), and infinity are \(1,2,2,-5\); each is prime to three. The degree-three cover is geometrically irreducible and totally ramified at four points. Thus \(2g(M)-2=-6+4(2)=2\), so \(g(M)=2\). The tail has \(g(E)=1\). Because the cover is finite over the two-component blown-up base and each residual cover is geometrically irreducible, there are no additional vertical components. The node in (3.2) is their sole intersection.

Finally \(\deg\omega_{\mathcal C/R}|_M=2g(M)-2+1=3\) and \(\deg\omega_{\mathcal C/R}|_E=2g(E)-2+1=1\), so the family is **stable**, not just semistable.

## 5. Actual global Hodge basis via normality and base change

The flat nodal family has Gorenstein fibres. Thus its relative dualizing sheaf \(\omega\) is invertible and compatible with base change (Stacks [0E6R](https://stacks.math.columbia.edu/tag/0E6R)). At (3.2), it is generated by \(\eta=du/u=-dv/v\). Define the rational forms

\[
\theta_1=s\frac{dz}{y^2},\qquad\theta_2=z\frac{dz}{y^2},\qquad\theta_3=\frac{dz}{y}.
\]

With \(M=zC_z-qC_q\) and \(E=C+2M\), the exact tangent relations from XLC give

\[
\theta_1=\frac{3Cv}{E}\eta,\qquad
\theta_2=\frac{3u^2}{CE}\eta,\qquad
\theta_3=\frac{3u}{E}\eta.
\tag{5.1}
\]

Here \(C(0)=E(0)=\beta\) are units. The forms therefore have no pole at either vertical component's generic point. They are holomorphic on the entire smooth generic fibre, so they have no horizontal codimension-one poles. **A rational section of an invertible sheaf on a normal integral Noetherian surface extends if its valuation is nonnegative at every codimension-one point.** Consequently \(\theta_i\) are actual global sections of \(\omega\); no separate ad hoc patchwise gluing of differentials is required.

Their reductions on the tail are \((dX/Y^2,0,0)\); on the main normalized component they are \((0,dz/u,H(z)dz/u^2)\). At the attachment point the latter two have vanishing orders \(1,0\) and are independent. The normalization-residue sequence for a separating node gives

\[
H^0(\mathcal C_s,\omega_s)=H^0(M,\omega_M)\oplus H^0(E,\omega_E),
\]

of dimension \(2+1=3\). The reductions of the three global sections form a basis. The relative Hodge sheaf is locally free of rank three and commutes with base change (relative duality and cohomology/base change), hence Nakayama proves that these three sections form an **integral basis of \(f_*\omega\)**. Relative to \(\Omega=(dz/y^2)\wedge(xdz/y^2)\wedge(dz/y)\),

\[
\theta_1\wedge\theta_2\wedge\theta_3=s\Omega.
\tag{5.2}
\]

The normalized order of \(\Omega\) at \(p\ge5\) is \(-k/6\).

## 6. Global bicanonical basis and exact Petri cokernel

The six generic quadratic sections are

\[
B_0=\theta_1^2,\;B_1=\theta_2^2,\;B_2=\theta_2\theta_3,\;B_3=\theta_3^2,
\;B_4=\theta_1\theta_2/s,\;B_5=\theta_1\theta_3/s.
\]

The two quotients are regular near the node, since (5.1) yields

\[
B_4=\frac{9u}{E^2}\eta^2,\qquad
B_5=\frac{9C}{E^2}\eta^2.
\]

They have no vertical or horizontal divisorial poles elsewhere, and normality extends them as actual global sections of \(\omega^{\otimes2}\). On the main component their local orders at the attaching point, expressed relative to \((du)^2\), are \(2,1,0,-1,-2\), respectively for \(B_1,\ldots,B_5\). Since \(\dim H^0(M,\omega_M^{\otimes2}(2P))=5\), these five distinct orders give a basis. On the elliptic component \(B_0\) is the independent regular quadratic differential; the double-pole leading coefficient of \(B_5\) is \(9/\beta\) on **both** branches. The nodal dualizing-square normalization sequence imposes precisely one matching condition, so \(\dim H^0(\mathcal C_s,\omega_s^{\otimes2})=5+2-1=6\).

Because \(\omega_s\) is ample, \(H^1(\mathcal C_s,\omega_s^{\otimes2})=H^0(\mathcal C_s,\omega_s^{-1})^\vee=0\) by Serre duality. Cohomology/base change makes \(f_*\omega^{\otimes2}\) free of rank six. Nakayama promotes the \(B_i\) to its integral basis. In the bases already constructed, Petri multiplication is literally

\[
\operatorname{diag}(1,1,1,1,s,s),\qquad
\boxed{\operatorname{coker}\nu\cong(R/(s))^{\oplus2}},
\]

so its length is \(2v_R(s)\). No ``conditional Petri matrix'' is being substituted for the geometric map in this paper proof. The prior Lean module nevertheless proves only the matrix algebra; scheme-level sheaves are not yet constructed in Lean.

## 7. Wild prime 3, the primitive rational section, and arithmetic Noether

At \(p=2\), the original projective quartic has good reduction (its affine \(x\)-derivative is 1 modulo 2, and the infinity point is smooth). At \(p=3\) with \(3\nmid t\), the explicit XLE change of variables over

\[
L=\mathbb Q_3(\sqrt[3]{2},\sqrt[8]{3})
\]

produces an integral plane quartic reducing to the smooth Artin--Schreier quartic \(W^3T+WT^3-X^4=0\); its three projective partials have no common zero. Its adjunction frame \(\Omega_{\mathrm{good}}\) satisfies \(\Omega=9\Omega_{\mathrm{good}}\). Both primes have **zero stable-node boundary**.

For each fixed curve define the nonzero rational ninth-power Hodge section

\[
\Sigma_t=3^{-18}\Delta_t^2\Omega^{\otimes9}.
\]

This construction requires no global descent of \(\chi_9\) or \(\chi'_{18}\). At a tame bad prime, \(v_L(\Delta_t)=6n\) and \(v_L(\Omega)=-n\), hence \(v_L(\Sigma_t)=12n-9n=3n\). Normalizing by ramification yields \(k/2\), exactly three times the stable thickness \(k/6\). At \(3\), the scalar \(3^{-18}\) contributes order \(-18e\) and \(\Omega^9\) contributes \(9(2e)\), canceling identically. At \(2\) and every remaining good place the section is a unit. Therefore

\[
D_{\mathrm{th}}(C_t)=\frac16\log\Delta_t,
\qquad
\deg_{\mathrm{fin}}\operatorname{div}\Sigma_t=\frac12\log\Delta_t=3D_{\mathrm{th}}(C_t).
\tag{7.1}
\]

Resolve each node of thickness \(n\) to a regular semistable arithmetic surface. The standard local resolution of \(uv=\pi^n\) yields a chain of \(n-1\) exceptional rational \((-2)\)-curves and \(n\) regular-model nodes (Stacks [0CDB](https://stacks.math.columbia.edu/tag/0CDB)). The singularity is crepant, so the relative dualizing sheaf and its Arakelov intersection have the corresponding same-model interpretation. Thus the finite term in the *regular-model* arithmetic Noether formula is \(D_{\mathrm{th}}\), **not** the contracted-node cost \(R_{\mathrm{red}}\). This explicitly closes the normalization-convention gap left in the previous integrated report.

Using the arithmetic degree of \(\Sigma_t\) in one fixed Faltings metric convention gives

\[
9h_F(C_t)=3D_{\mathrm{th}}(C_t)-\log\|\Sigma_t\|_\infty+c_9,
\]

where \(c_9\) is a fixed convention constant. Arithmetic Noether gives

\[
12h_F=W_{\mathrm{Ar}}+D_{\mathrm{th}}+\delta_F-12\log(2\pi)+c_N.
\]

Combining them, with \(c_9,c_N\) independent of \(t\), produces the **exact cancellation**

\[
W_{\mathrm{Ar}}-3(D_{\mathrm{th}}+\delta_F)
=12\log(2\pi)-\frac43\log\|\Sigma_t\|_\infty-4\delta_F+c.
\tag{7.2}
\]

For \(\varepsilon=t^{-3/4}\in(0,1]\), the complex curve is isomorphic to \(Y^3=X^4+1+\varepsilon X\), whose discriminant \(256-27\varepsilon^4\ge229\) is positive. The Hodge Gram determinant and \(\delta_F\) are positive/continuous as appropriate on this compact smooth family. Further,

\[
\|\Sigma_t\|_\infty
=3^{-18}(256-27\varepsilon^4)^2(\det G_\varepsilon)^{9/2}
\]

up to one fixed metric convention factor. The norm is uniformly bounded above and below, and \(\delta_F\) is bounded. Equation (7.2) therefore proves

\[
\boxed{W_{\mathrm{Ar}}(C_t)-3\bigl(D_{\mathrm{th}}(C_t)+\delta_F(C_t)\bigr)=O(1).}
\]

Since \(D_{\mathrm{th}}=(1/2)\log t+O(1)\), the coefficient-three ratio tends to one. This is the **intrinsic thickness-weighted statement only**.

## 8. Three acceptance levels and what is genuinely still open

| Acceptance level | Result after this iteration |
|:--|:--|
| Traditional geometry using standard theorems | Global proper normal finite cover, flatness, two stable components, actual nodal ring, Hodge and Petri bases established by the above argument, subject to independent mathematical review |
| Exact computational regression | Python/SymPy verified polynomial substitutions, overlap functions, tangent/unit Jacobians, determinants and valuation arithmetic; **not** a proof oracle for schemes or metrics |
| End-to-end Lean | Still open: materialize the blowup and its finite relative normalization as `Scheme` objects, prove formal implicit/completion identification, dualizing sheaf and Hodge pushforward, and instantiate arithmetic Noether |
| Parshin's reduced-node inequality | **Not** implied; \(R_{\mathrm{red}}\neq D_{\mathrm{th}}\) for thick nodes, and field-discriminant term must remain separate |

This iteration changes the endpoint of XL-B: **the model is globally defined first, and the finite normalized node chart is now identified using finite+birational+normal rather than assumed.** The end-to-end Lean acceptance gate has not been met; this is mathematical closure backed by published theory, not a claim that GitHub's focused arithmetic build has certified scheme geometry.

### Primary references

- Stacks Project, [Normalization 035E](https://stacks.math.columbia.edu/tag/035E); [completion and normalization 0C2T](https://stacks.math.columbia.edu/tag/0C2T); [semistable-node resolutions 0CDB](https://stacks.math.columbia.edu/tag/0CDB).
- Stacks Project, [families of nodal curves 0C58](https://stacks.math.columbia.edu/tag/0C58); [relative dualizing invertibility 0E6R](https://stacks.math.columbia.edu/tag/0E6R); [cohomology/base change 0GKA](https://stacks.math.columbia.edu/tag/0GKA), [0D4E](https://stacks.math.columbia.edu/tag/0D4E).
- de Jong, *Explicit Arakelov Geometry*, arithmetic Noether formula; and de Jong, *On the height of Gross--Schoen cycles in genus three*, for the separate \(\chi'_{18}\)/Petri consistency check.
- Bouw et al., *Conductor and discriminant of Picard curves*, for the primitive plane-quartic discriminant convention; the proof above only needs the explicit rational Hodge section.
- Repository `RequestProject/Parshin/PicardXLB*`, `PicardXLC`, `PicardXLD`, `PicardXLE`, `PicardXLH`, `PicardVerticalClosure`, and `ThicknessErratum`. The existing Lean audits remain local; none is mislabeled a complete scheme proof.
