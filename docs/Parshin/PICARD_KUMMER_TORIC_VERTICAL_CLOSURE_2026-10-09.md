# The Picard pencil: a toric completion of the stable-model and Hodge–Petri bridge

**Research iteration — 9 October 2026.**  
**Target:** the thickness-weighted Picard-family inequality, not Parshin's contracted-node statement.  
**Source baseline:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification` at `feb12721c9683f66227524586b9c865ea6c351bb`.  
**Methodological rule:** no genus-three modular-form divisor theorem, no de Jong boundary formula, and no predeclared geometric conclusion as a Lean hypothesis masquerading as a producer. General commutative algebra, Grothendieck duality and arithmetic Riemann–Roch may be used, with their hypotheses and metric comparison kept visible.

## 1. Statement and exact scope

Let \(R\) be a complete DVR of residue characteristic \(p\ge5\), with fraction field \(K\) and uniformizer \(\pi\). Let \(s\in R\setminus\{0\}\) have positive valuation \(n=v_R(s)\). Suppose the quartic has one double-root cluster and factors

\[
 f(x)=((x-r)^2-s^6)H(x-r),\qquad H(z)=z^2+\alpha z+\beta,
\]

where \(\beta\), \(\operatorname{Disc}(H)\), and the resultants between the quadratic factors are units. Allow a finite **unramified** extension of \(R\) as needed. Define \(z=x-r\).

**Geometric theorem (paper proof, not yet a kernel-checked Scheme theorem).** Let \(B\to\mathbb P^1_R\) be the blowup of the ideal sheaf \((z,s^3)\), extended by the unit ideal away from the cluster. Let \(\mathcal C\to B\) be its normalization in \(K(C)\), where \(C/K\) is the smooth projective curve \(y^3=(z^2-s^6)H(z)\). Then \(\mathcal C/R\) is a proper flat stable family; its geometric special fibre has precisely two smooth components of genera \(2\) and \(1\), meeting in one separating node, and at that node

\[
\widehat{\mathcal O}_{\mathcal C,P}\simeq R[[U,V]]/(UV-s).
\tag{1}
\]

The local model is allowed to be a singular **normal total space** when \(n>1\); stability does not require the total surface to be regular. The smoothing thickness is \(n\). In the Picard pencil \(y^3=x^4+x+t\) at a tame prime, the normalized thickness is \(v_p(256t^3-27)/6\).

This document supplies the algebraic proof and an exhaustive cover checklist. It also derives local Hodge and Petri coefficients directly from (1), thereby reducing the eventual Lean tasks to genuine Scheme and Sheaf comparison theorems rather than further polynomial certificates.

## 2. A simpler completed normalization: Kummer-unit toricization

The nontrivial point of the blowup has completed base chart

\[
 B_{\mathrm{node}}=R[[z,q]]/(zq-s^3).
\]

The degree-three cover before normalization has completed ring

\[
 T=R[[z,q,y]]/(zq-s^3,\ y^3-z^2 C(z,q)),\quad
 C(z,q)=(1-q^2)H(z),\quad C(0,0)=\beta.
\tag{2}
\]

**Unit extraction.** After an unramified extension arranging a cube root \(\gamma_0^3=\beta\) in \(R\), the polynomial \(X^3-C\) has a simple root modulo the maximal ideal: \(3\bar\gamma_0^2\ne0\). Hensel's lemma in the complete local ring \(R[[z,q]]\) yields a unit \(\gamma(z,q)\) with

\[
\gamma^3=C,\qquad\gamma(0,0)=\gamma_0.
\tag{3}
\]

**Explicit finite map.** Define

\[
 S=R[[U,V]]/(UV-s),\qquad
 z\longmapsto U^3,\quad q\longmapsto V^3,\quad
 y\longmapsto\gamma(U^3,V^3)U^2.
\tag{4}
\]

Both defining equations of \(T\) hold in \(S\). The map is finite: \(U,V\) satisfy the monic equations \(U^3=z,V^3=q\), and every formal series in \(U,V\) is a sum of the nine classes \(U^aV^b\) (\(0\le a,b<3\)) with coefficients in \(R[[U^3,V^3]]\). Thus \(S\) is a finite \(T\)-module.

**Birationality is proved, not assumed.** After inverting \(s\), the equation \(zq=s^3\) makes \(z,q\) units, while \(y^3=z^2C\) makes \(y\) a unit. The inverse formulas are

\[
 U=z\gamma/y,\qquad V=s/U.
\tag{5}
\]

Hence \(T[1/s]\simeq S[1/s]\). To descend injectivity of \(T\to S\), first observe that \(R[[z,q]]/(zq-s^3)\) is \(\pi\)-torsion-free: if \(\pi f=(zq-s^3)g\), reduction mod \(\pi\) gives \(zq\bar g=0\) in the domain \(k[[z,q]]\), so \(g=\pi g_1\) and \(f=(zq-s^3)g_1\). Since \(T\) is monic of degree three in \(y\), it is free over that base ring and is also \(s\)-torsion-free. Injection therefore follows from the generic isomorphism.

**Normality.** Write \(s=\varepsilon\pi^n\), with \(\varepsilon\) a unit, and absorb \(\varepsilon\) into one coordinate. The standard \(A_{n-1}\) hypersurface \(R[[U,V]]/(UV-\pi^n)\) is a domain and Cohen–Macaulay, hence \(S_2\). Its height-one localizations are regular: away from the closed point at least one of \(U,V\) is invertible, and then the relation eliminates the other coordinate. Thus it has \(R_1\) and is normal by Serre's criterion. For \(n=1\), it is regular.

Since \(S\) is finite over \(T\), is birational to \(T\), and is normal, it is the **actual integral closure** of \(T\) in its fraction field. This is the completed-local-ring identification, not a postulated analogy between two node equations.

The earlier XL-B2 chart is recovered from (4) by setting

\[
 u_{\rm old}=\gamma^2U,\qquad v_{\rm old}=\gamma^{-2}V.
\]

The relations \(zC^2=u_{\rm old}^3\), \(q=C^2v_{\rm old}^3\), \(yC=u_{\rm old}^2\), \(u_{\rm old}v_{\rm old}=s\) follow immediately. The toric proof is therefore a **simplification of the existing certified algebra**, not a competing family.

### Precise completion/descent requirement

Formula (4) is proved after a finite unramified extension and completion at the node. To identify it with the completion of the relative normalization of the global blowup, one uses finiteness of normalization over an excellent ring and compatibility of normalization with excellent completion. This step must be attached to the **actual local ring of the global blowup**; a ring presentation in isolation is not sufficient. The algebra above verifies the local normal finite birational side of this theorem.

## 3. Global coverage: no omitted branch points or vertical components

The blowup of the ideal sheaf \((z,s^3)\) is proper over \(R\). Its two relevant affine charts are

\[
 B_{\rm tail}:z=s^3X,\qquad B_{\rm main}:zq=s^3,
\]

with transition \(q=X^{-1}\) where both are defined. The normalization in the fixed generic function field is finite because the base is Nagata/excellent. Therefore \(\mathcal C\) is proper over \(R\). It is integral, hence torsion-free over the DVR and therefore flat. The generic fibre is the original smooth projective curve.

All points of the special fibre are covered by the following **exhaustive checks**, not merely by the completed node ring:

1. **Tail, finite \(X\):** the integral equation is \(Y^3=(X^2-1)H(s^3X)\) with \(y=s^2Y\). Its special fibre is \(Y^3=\beta(X^2-1)\). The partials \(3Y^2\) and \(-2\beta X\) have no common zero on that curve in characteristic \(p\ge5\). Thus this affine normalization chart is smooth; it includes both simple branch points \(X=\pm1\).
2. **Main, finite \(z\ne0\):** at \(q=0\), the equation is \(y^3=z^2H(z)\). Away from zeros of \(H\), the Kummer cover is étale. At a simple root \(a\) of \(H\), \(z=a\ne0\) and the derivative in \(z\) equals \(-a^2H'(a)\), a unit; hence the relative cover is smooth there. These checks include both remaining finite branch points.
3. **The node \(z=q=0\):** identified with the normal toric completion (1), with special fibre \(UV=0\) and one transverse intersection. It also covers tail infinity/main \(z=0\).
4. **Main infinity:** the original plane quartic has one point \([0:1:0]\) above infinity. The \(Z\)-partial derivative of \(Y^3Z-X^4-XZ^3-tZ^4\) is \(1\) there, proving smoothness of this chart even after reduction.

These sets cover the entire special base fibre. On the tail the cubic function \((X^2-1)\) has three totally ramified points (including infinity), so Riemann–Hurwitz gives genus \(1\). On the main, the cubic function \(z^2H(z)\) has four totally ramified points (\(0\), the two roots of \(H\), and infinity), giving genus \(2\). Both function-field extensions are geometrically irreducible, since the corresponding divisor of the Kummer function has orders not divisible by three. Consequently there is one geometric component over each base component, and no third vertical component.

The two components meet in one point by the toric ring. Each has positive degree under the relative dualizing sheaf: \(2g_i-2+1\) equals \(3\) and \(1\), respectively. Thus the proper flat family is stable. The node thickness is \(v_R(s)=n\), which over the original local field is \(k_p/6\) when \(k_p=v_p(\Delta_t)\). The factorization identity

\[
 \operatorname{Disc}((z^2-d)H)
 =4d\,(\alpha^2-4\beta)\big((\beta+d)^2-\alpha^2d\big)^2
\]

shows \(v_p(d)=v_p(\Delta_t)\) under the stated unit hypotheses.

## 4. The same toric chart yields the Hodge and Petri basis

Write \(\eta=dU/U=-dV/V\) for the relative dualizing generator. In the Kummer-unit chart \(z=U^3\), \(y=\gamma U^2\), \(s=UV\), set

\[
\theta_1=s\frac{dz}{y^2},\qquad
\theta_2=z\frac{dz}{y^2},\qquad
\theta_3=\frac{dz}{y}.
\]

Because \(dz=3U^3\eta\), we get **without auxiliary denominators**

\[
\boxed{
\theta_1=3\gamma^{-2}V\eta,\quad
\theta_2=3\gamma^{-2}U^2\eta,\quad
\theta_3=3\gamma^{-1}U\eta.}
\tag{6}
\]

On the main component \(V=0\) the generator is \(dU/U\), giving

\[
\theta_2=3\gamma^{-2}U\,dU,
\qquad \theta_3=3\gamma^{-1}\,dU;
\]

these have orders \(1\) and \(0\) at the attaching point. On the tail \(U=0\), \(\eta=-dV/V\), giving \(\theta_1=-3\gamma^{-2}dV\), nonzero at the attachment. All three forms are already holomorphic on the generic curve, and their vertical generic-point valuations are nonnegative on the main/tail charts. Since the total space is normal and \(\omega_{\mathcal C/R}\) is an invertible line bundle for a nodal Gorenstein family, extension across the remaining codimension-two points follows from the height-one intersection criterion. The special-fibre normalization sequence and cohomology/base change then give an integral basis of \(f_*\omega\). Its determinant is

\[
\boxed{\theta_1\wedge\theta_2\wedge\theta_3=s\Omega},
\quad \Omega=(dz/y^2)\wedge(x\,dz/y^2)\wedge(dz/y).
\tag{7}
\]

For \(\omega^2\), use the four ordinary products \(\theta_1^2,\theta_2^2,\theta_2\theta_3,\theta_3^2\) and the two **divided mixed products**

\[
 B_4=\frac{\theta_1\theta_2}{s}=z\frac{(dz)^2}{y^4},\quad
 B_5=\frac{\theta_1\theta_3}{s}=\frac{(dz)^2}{y^3}.
\]

Their node coefficients are exactly

\[
\boxed{B_4=9\gamma^{-4}U\eta^2,\qquad
       B_5=9\gamma^{-3}\eta^2.}
\tag{8}
\]

This proves node regularity and exhibits the matching double-pole coefficient \(9\gamma_0^{-3}=9/\beta\) on both branches. Along the generic points of the components, divisibility by \(s\) follows from the main/tail formulas; along the horizontal divisors, \(s\) is invertible and the products are holomorphic on the smooth generic curve. Normality extends them to global \(\omega^2\)-sections.

On the main genus-two component, the five sections \(\theta_2^2,\theta_2\theta_3,\theta_3^2,B_4,B_5\) have orders \(2,1,0,-1,-2\) in the local \((dU)^2\)-trivialization. Hence they are linearly independent in the five-dimensional space \(H^0(M,\omega_M^2(2P))\). On the tail, \(\theta_1^2\) is regular and nonzero, and \(B_5\) has an allowed double pole at \(P\). The one matching condition on the leading double-pole coefficients yields \(5+2-1=6\) sections in \(H^0(C_0,\omega_{C_0}^2)\), all six independent. Cohomology and base change plus Nakayama produce a basis of \(f_*\omega^2\).

In these bases the geometric Petri multiplication is

\[
\operatorname{diag}(1,1,1,1,s,s),\qquad
\boxed{\operatorname{coker}(\operatorname{Sym}^2 f_*\omega\to f_*\omega^2)
       \simeq(R/(s))^2.}
\tag{9}
\]

This proves the intrinsic \(2n\) Petri index using the **actual family**, not by declaring a six-dimensional model with the desired matrix.

## 5. A second derivation of the coefficient three, independent of modular forms

The discriminant collision has order \(6n\), and the integral Hodge frame has determinant \(s\). Hence for the explicit rational ninth-power Hodge section \(\Delta^2\Omega^9\), the local order is \(2(6n)-9n=3n\).

Independently, relative Riemann–Roch for the determinant lines \(\lambda_m=\det Rf_*\omega^m\) gives the Chern-class relations

\[
12c_1(\lambda_1)=\kappa+\delta,\quad
12c_1(\lambda_2)=13\kappa+\delta,
\quad c_1(\lambda_2)=13c_1(\lambda_1)-\delta.
\]

For rank-three \(E=f_*\omega\), \(\det\operatorname{Sym}^2E=(\det E)^4\). Thus the geometric Petri determinant is a section of \(\lambda_2\otimes\lambda_1^{-4}\), with order \(2n\), and the boundary contributes \(n\) when transported to the ninth Hodge power. These two mechanisms give the same \(3n=2n+n\). **An equality of Chern classes is not yet an integral Mumford isomorphism**: proving the integral line identity and the Hermitian metric comparison is the remaining Theorem C obligation.

The existing Lean modules `Mumford.NodeCotangentDefect` and `SemistableBookkeeping` already build the local length \(n\), and `DRR.Noether.Comparison` proves the number-field finite/infinite degree ledger. Neither module constructs the Picard relative scheme and metric isometry from scratch. The present argument supplies a much shorter geometric input interface.

## 6. What remains before the actual thickness-weighted inequality

The arithmetic calculation is concise **once** the global stable model and integral Hodge basis have been connected to a metrized number-field line. Let

\[\Sigma_t=3^{-18}\Delta_t^2\Omega^{\otimes9}.\]

The tame local calculation gives normalized order \(k_p/2\), so the finite degree of \(\Sigma_t\) is \(3D_{\rm thick}\); at \(3\), the separately constructed wild potential-good model and frame determinant \(9\) give order zero. Then the arithmetic Hodge degree is

\[9h_F(C_t)=3D_{\rm thick}(C_t)-\log\|\Sigma_t\|_\infty+c_9.\]

**No modular-form theorem enters this equality**; it is the elementary arithmetic-degree identity for an explicitly constructed rational section, after its actual adelic Hodge norms have been identified. The independent arithmetic Noether/Quillen comparison has the form

\[12h_F=W_{\rm Ar}+D_{\rm thick}+\delta_F+c_N.\]

Subtracting gives

\[
\boxed{W_{\rm Ar}-3(D_{\rm thick}+\delta_F)
 =-\tfrac43\log\|\Sigma_t\|_\infty-4\delta_F+\tfrac43c_9-c_N.}
\]

The rescaled complex family \(Y^3=X^4+1+\epsilon X\), \(\epsilon=t^{-3/4}\), stays smooth on \([0,1]\). Thus the right-hand side is bounded (indeed convergent) once the actual Hodge metric, analytic \(\delta_F\) and number-field RR comparison are instantiated.

**Unclosed end-to-end gates:** (i) an actual Lean `Scheme` blowup and finite normalization, (ii) its completed-local normality and all-chart coverage, (iii) sheaf-level relative dualizing and pushforward bases, (iv) integral wild-prime-3 model and Hodge lattice, (v) full arithmetic Riemann–Roch/Noether **with matching metrics**. The paper-level arguments for (i)–(iii) are supplied here; none is yet a kernel-checked global geometric producer. The analytic torsion work is not redone.

## 7. Certification and immediate next milestone

**Acceptance theorem A:** Construct the global blowup `B`, its finite relative normalization `C`, prove proper/flat/stable, identify the completed node ring by the Kummer-unit toric chart and cover all remaining local points. It must not be discharged merely by an abstract isIntegralClosure theorem with `[IsIntegrallyClosed A]` and `[IsFractionRing A K]` uninstantiated.

**Acceptance theorem B:** Define actual relative `ω`, `f_*ω` and `f_*ω²`; prove the six specified sections are genuine global sections, and identify the Petri multiplication and cokernel. It must not be discharged merely by the previously defined six-coordinate algebra.

**Acceptance theorem C:** Instantiate the arithmetic fractional-line objects, integral Noether comparison and analytic isometry on these **same** geometric objects; do not insert either target inequality as an assumption. Preserve `D_thick`, `R_red` and field discriminant as separate quantities.

The mathematical innovation of the present iteration is the Kummer-unit toric chart (4): it eliminates the need to work through the complicated `C,E`-coefficient derivation during geometric normalization, and it yields both the Hodge and Petri valuations from a single normal completed ring. It is a concrete step toward the integrated project rather than another stand-alone local discriminant experiment.

## References (general tools only; none of the prohibited genus-three results)

- Stacks Project, [Normalization](https://stacks.math.columbia.edu/tag/035E) and [Serre's normality criterion](https://stacks.math.columbia.edu/tag/031S).
- Stacks Project, [Normal domains as height-one intersections](https://stacks.math.columbia.edu/tag/031O) and [Relative dualizing sheaf](https://stacks.math.columbia.edu/tag/0E6N).
- Repository infrastructure: `RequestProject/Mumford/NodeCotangentDefect.lean`, `SemistableBookkeeping.lean`, and `RequestProject/DRR/Noether/Comparison.lean`.

**Verification boundary:** accompanying exact symbolic checks verify the algebra and differential coefficients only. Properness, normalization, flatness, sheaf cohomology and arithmetic metric comparison use standard mathematical arguments but are not machine-certified by those checks. This draft has not undergone independent mathematical peer review.