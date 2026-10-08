# Genus-three iteration XII: discriminant, nodality, and a semistable congruence subfamily

**Date:** 8 October 2026.  **Status:** exact computational certificates and a proposed classical-geometric proof.  **Not a Lean kernel proof.**

**GitHub read:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification`, most recent inspected commit `a8c78d7b9a26...`.  This continuation concerns the `HodgeUniform` / moving-quartic family, *not* the independently named `IterationEleven` cyclic-four Prym family.

## 1. The actual integral family

Write \(s=k^2\), and let \(\mathcal C_s\subset\mathbb P^2_{\mathbb Z}\) be the degree-four Cartier divisor

\[
\mathcal F_s(X,Y,Z)=(s-1)Y^4-Y^3Z-2sXY^2Z
-(X^3+2XZ^2+3Z^3)Y-(X^2+Z^2)^2=0.
\]

The coefficient of \(X^4\) is \(-1\). Thus the divisor is primitive in every residue characteristic, and it is a flat projective curve over \(\mathbb Z\). It is also Gorenstein by the local complete intersection property.

By relative adjunction,

\[
\omega_{\mathcal C_s/\mathbb Z}\simeq \mathcal O_{\mathcal C_s}(1).
\]

The exact sequence
\(0\to\mathcal O_{\mathbb P^2}(-3)\to\mathcal O_{\mathbb P^2}(1)\to\mathcal O_{\mathcal C_s}(1)\to0\)
plus vanishing of \(H^0,H^1\) for \(\mathcal O_{\mathbb P^2}(-3)\) establishes

\[
\boxed{H^0(\mathcal C_s,\omega_{\mathcal C_s/\mathbb Z})\cong
\mathbb Z X\oplus\mathbb Z Y\oplus\mathbb Z Z.}
\]

This is an **actual integral basis on the plane model**, not a rational basis requiring a conjectural index. Whether it is already the stable Hodge lattice depends on the reduction type at bad primes; the congruence construction below addresses this issue for a subfamily.

## 2. The exact degree-15 discriminant polynomial

The singularity equations of the affine quartic \(F_s(x,y)=0\) are \(F_s=F_x=F_y=0\). In characteristic zero \(y=0\) cannot satisfy all three: the first and \(F_x=0\) force \(x^2=-1\), whereas \(F_y=0\) would force \(x=-3\). For \(y\ne0\), \(F_x=0\) forces

\[
s=-\frac{(3x^2+2)y+4x(x^2+1)}{2y^2}.
\]

Substituting this into \(2F_s\) and \(yF_y\) gives two honest quartic polynomials \(A(x,y),B(x,y)\). Their exact subresultant chain has degrees \((4,4,3,2,1,0)\); the last term is \(-4(x^2+1)R(x)\), with \(R\in\mathbb Z[x]\) irreducible of degree 15 and leading coefficient 175. The penultimate term is \(-2(U(x)y+V(x))\). The verifier checks \(\gcd(U,R)=\gcd(V,R)=1\) and that \(A(x,-V/U),B(x,-V/U)\) vanish modulo \(R\). The \(x^2+1\) factor represents the excluded \(y=0\) solutions: at \(x=\pm i\), \(A/y\) and \(B/y\) are coprime. No characteristic-zero singularity occurs at infinity.

The implied parameter \(s=s(x)\) is eliminated against \(R\). After removing the integer content, the exact polynomial is

\[
\begin{aligned}
P(s)={}&67108864s^{15}+723517440s^{14}-189644800s^{13}
+9575675904s^{12}\\
&+102838056960s^{11}-361472912640s^{10}+744546943488s^9
+4574153982656s^8\\
&-34142098391936s^7+122205219996184s^6-292467029395360s^5\\
&+464464712418331s^4-472948717021400s^3+296160974143616s^2\\
&-104135360798016s+15793199962304.
\end{aligned}
\]

Both \(R\) and \(P\) are irreducible and squarefree over \(\mathbb Q\). The verifier checks that the Hessian determinant at each of the 15 singular points is nonzero and that \(\partial F/\partial s\ne0\) there. Therefore each of the 15 **finite singular fibres** of the \(s\)-pencil is a transverse, ordinary one-node degeneration (one singular point per singular parameter). This is a classical consequence of the exact algebraic certificates and the node/deformation criterion.

The universal ternary-quartic discriminant is a polynomial in the pencil parameter. It has simple zeros precisely at these 15 parameters, so it is proportional to \(P(s)\). The standard Macaulay determinant/minor formula, applied to the actual three homogeneous cubic partial derivatives and normalized by \(4^7\), gives value \(100P(0)\) at \(s=0\), fixing its scalar. Independent evaluations at \(s=3,9\) agree. Consequently:

\[
\boxed{\Delta_{\mathrm{plane}}(\mathcal F_s)=100P(s)}
\]

in the standard integral ternary-quartic discriminant normalization. This is an exact-CAS-supported classical derivation, *not* an end-to-end Lean construction of the ternary resultant.

**Compatibility with previous work:** specializing the repository's earlier `MovingQuartic/critical_coefficients.json` at \(c=2\) and expanding its 14 parameter polynomials gives, coefficient for coefficient, \(100P(s)\). At \(s=9\), the value is

\[
100P(9)=3493052454045453575247500,
\]

exactly the older `HodgePatch` integer \(N\). This independent route is much smaller than the full 406-point bivariate Macaulay certificate.

## 3. Uniform degree-30 growth

For \(s\ge160000\), direct rational coefficient estimates show

\[
\sum_{j=1}^{15}\frac{|[s^{15-j}]P(s)|}{2^{26}s^j}<\frac1{1000}.
\]

Thus, for **every integer \(k\ge400\)**,

\[
\boxed{\frac{999}{1000}2^{26}k^{30}\le P(k^2)
\le\frac{1001}{1000}2^{26}k^{30}.}
\]

In particular \(\log\Delta_{\mathrm{plane}}=30\log k+O(1)\), with a fully explicit constant. The degree-30 slope previously supplied as an input has now been explained by the actual polynomial discriminant. This assertion is still about the plane discriminant, not yet about the arithmetic stable node divisor.

## 4. A finite exceptional set, and how to avoid it

Because the characteristic-zero singularity scheme is reduced, has one transverse node per singular parameter, and all the required gcd/resultants are nonzero, standard spreading-out arguments give a **finite set of rational primes** \(S\), containing \(2,5\), such that for every \(p\notin S\) and every integer \(k\):

- if \(p\nmid P(k^2)\), the fibre is smooth;
- if \(p\mid P(k^2)\), the fibre is an irreducible plane quartic with exactly one ordinary node, whose completed smoothing parameter has valuation \(v_p(P(k^2))\).

One may construct an (enormous but explicit) auxiliary integer \(N_0\) by multiplying denominators, leading coefficients, the discriminants of \(R,P\), and resultants of \(R\) against the nonzero subresultant coefficient, node Hessian and parameter derivative. It suffices to take \(S\) among the prime divisors of \(N_0\), enlarging as needed for the standard spreading-out lemma. **This file does not list the prime factors of \(N_0\).**

For *every* prime \(p\), there exists \(r_p\in\mathbb Z/p\mathbb Z\) with \(P(r_p^2)\not\equiv0\pmod p\). For \(p>30\), this follows because \(P(T^2)\) has degree 30 and leading coefficient \(2^{26}\not\equiv0\pmod p\). The remaining primes have the following directly verified witnesses:

| p | 2 | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 |
|--:|--:|--:|--:|--:|---:|---:|---:|---:|---:|---:|
| r_p | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

Choose \(r_p\) for every \(p\in S\). By the Chinese remainder theorem, there exist \(M=\prod_{p\in S}p>0\) and an integer \(a\) such that **every** \(k\equiv a\pmod M\) has \(p\nmid P(k^2)\) at every exceptional prime \(p\in S\). This provides infinitely many unbounded positive parameters. In particular, the class can be chosen with \(k\) odd and \(5\mid k\).

### The two residual primes 2 and 5

Since \(\Delta_{\rm plane}=100P(k^2)\), even these CRT-selected fibres are singular at \(2\) and \(5\). Their geometry is elementary and **favorable**:

- **At 2, k odd:** the affine Jacobian ideal over \(\mathbb F_2\) equals \((y,x+1)\); no singularity exists at infinity. The tangent cone at \((1,0)\) is a split ordinary node. The lift \((x,y)=(-1,0)\) satisfies \(F=-4\), \(F_x=8\), \(F_y=0\), and has invertible Hessian modulo 2. Hensel's lemma and Taylor expansion show that the completed smoothing thickness is **2** for every odd k.
- **At 5, 5|k:** the affine Jacobian ideal over \(\mathbb F_5\) equals \((y,x-2)\); again no singularity at infinity. The tangent cone at \((2,0)\) is an ordinary node. The lift \((17,20)\) satisfies \(F\equiv25\pmod{125}\) and \(F_x\equiv F_y\equiv0\pmod{25}\) uniformly for \(k=5m\), with unit Hessian. Its completed smoothing thickness is **2**.

Both are exact uniform congruence calculations, not finite-instance extrapolations.

## 5. Consequence for the stable arithmetic model

Here is the important geometric deduction to validate and formalize next:

**Proposed semistable-progression theorem.** *Using standard specialisation, nodal local deformation, and relative discriminant theorems together with the exact identities above, there exist \(M>0\) and \(a\in\mathbb Z/M\mathbb Z\) such that, for every positive integer \(k\equiv a\pmod M\), the displayed plane quartic over \(\mathbb Z\) is a proper flat **stable** genus-three curve (every geometric fibre is smooth or irreducible one-nodal). At all primes other than 2 and 5, the local node mass equals \(v_p(P(k^2))\), while the masses at 2 and 5 both equal 2.*

If the standard comparison between the plane discriminant and the stable node divisor is applied to this stable family, this yields the **exact** formula

\[
\boxed{D_{\mathrm{stable}}(\mathcal C_k)=\log|100P(k^2)|.}
\]

It also removes the integral Hodge comparison problem: the model itself is stable, so its stable Hodge lattice is exactly the free \(\mathbb Z\)-module \(\mathbb Z\{X,Y,Z\}\) above (or the same lattice on a crepant resolution if a regular arithmetic surface is required). No unspecified \(k\)-dependent integral index is needed **along this progression**.

These two consequences are classical geometric arguments rather than verified Lean theorems. In particular, the existence of a *finite exceptional set* relies on honest spreading-out/étale-local nodality, not on a mere assertion that a symbolic resultant is squarefree over \(\mathbb Q\).

## 6. Genuine Hodge height and strict arithmetic saving

Iteration XI supplies the local-graph analytic argument, based on the already kernel-proved roots and residue determinant lower bounds from `HodgeUniform`. For \(k\ge400\), the unscaled residue basis \(x\,dx/F_y,y\,dx/F_y,dx/F_y\) has compact Hodge Gram determinant

\[
\det G_{\rm Hod}(k)\ge c_6 k^{-8},\qquad
c_6=\frac{243}{160000000000}.
\]

The analytic patch-to-global Hodge comparison is a classical proof given in iteration XI, **not yet a Lean theorem**. With the standard Faltings norm convention it gives
\[h_F(\mathcal C_k)=-\tfrac12\log\det G_{\rm Hod}(k)
\le4\log k-\tfrac12\log c_6.\]

Together with the exact plane-discriminant growth, on the proposed stable progression,
\[
D_{\rm stable}\ge30\log k+
\log\Bigl(100\cdot2^{26}\cdot\tfrac{999}{1000}\Bigr).
\]

In the arithmetic Noether normalization of the repository,
\[
12h_F=W+D+\delta_F-12\log(2\pi),
\]

and with Wilms' standard bound \(\delta_F>-6\log(2\pi^4)\) for genus three, the two estimates imply

\[
\boxed{W-3D< -72\log k+B,}
\]

where
\[
B=-6\log c_6
-4\log\Bigl(100\cdot2^{26}\cdot\tfrac{999}{1000}\Bigr)
+18\log2+36\log\pi\approx85.02.
\]

The expression is strictly negative already at \(k=400\) under these exact conventions. More cautiously, the argument gives a **strict arithmetic BMY-type saving for all sufficiently large parameters in an infinite congruence subfamily**, once the indicated classical geometric comparisons and metric normalizations are made precise.

This does **not** prove any uniform BMY theorem for all genus-three curves. It also does not give a uniform inequality for every integer member of the pencil; the congruence restriction is central.

## 7. Exact verification and next formalization targets

The accompanying Python script checks, using rational/integer CAS only:

1. the full subresultant chain, extraneous \(x^2+1\) factor, irreducibility, distinct singular parameters, and singular-locus reconstruction;
2. Hessian nondegeneracy and parameter transversality;
3. the 36-by-36 Macaulay / 9-by-9 minor normalization at \(s=0,3,9\), including the older \(s=9\) constant;
4. the \(p=2,5\) Jacobian ideals and uniform critical-point lifting congruences;
5. the small-prime nonroot table and explicit leading-coefficient growth bound.

Recommended Lean order, avoiding the previous 406-grid detour:

- Introduce `FixedQuarticDiscriminant`: polynomial \(R,U,V,P\), checked subresultant identities, gcd/irreducibility certificates, and proof of the actual singular-fibre divisor, with the one-point Macaulay normalization.
- Introduce `FixedQuarticNodal`: local char-2 and char-5 Jacobian/Hessian facts, Hensel critical lifts, and a general characteristic-not-in-S nodality theorem. Make the exceptional integer and CRT residue class explicit if desired.
- Introduce `FixedQuarticStable`: the standard relative discriminant/node-thickness comparison and stable-model property of the congruence subfamily.
- Introduce `PlaneHodgeIntegral`: adjunction and the exact integral coordinate frame, then the compact residue-Hodge patch comparison from iteration XI.
- Compose with the existing `HodgeUniform.FamilyBudget` / arithmetic Noether–Wilms inputs. Keep the standard theorem dependencies visible in the statement; do not manufacture stable-model facts in input structures.

**No GitHub modifications have been made in this iteration.**

## Primary sources

- Existing Lean and diagnostics: https://github.com/ChangweiZhou/arithmetic-cohomology/tree/codex/parshin-ramification
- Recent 2026 study of plane quartic semistable reduction: https://arxiv.org/abs/2606.13863
- Published quartic reduction/discriminant comparison: https://link.springer.com/article/10.1007/s40993-024-00590-x
- Arithmetic Noether identity: https://wiki.epfl.ch/waldspurger/documents/dejong-thesis.pdf (Cor. 1.6.3)
- Wilms' genus-dependent Faltings delta lower bound: https://arxiv.org/abs/1605.00847
