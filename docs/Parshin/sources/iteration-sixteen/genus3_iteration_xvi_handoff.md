# Genus 3 — Iteration XVI: one explicitly audited regular semistable arithmetic plane quartic

**Date:** 2026-10-08. **GitHub read:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification`, HEAD `52701fe51eb18eb30317b9af1d14ed8e2e7c7643`. The branch includes Lean checkpoints XII and XIII, but **not** the present XVI certificate. No GitHub writes, Lean build, or asynchronous work are claimed.

## Main finding

Set `m=10031` and consider the integral projective quartic

\[
  \mathcal C=V(F_m)\subset\mathbf P^2_{\mathbf Z},\qquad
  F_m=X^4+Y^4+Z^4-XYZ(X+Y+Z)+mX^2Y^2.
\]

The previous XV polynomial discriminant identity specializes to

\[
  \Delta_m=4m(m+2)Q(m)A(m)^2,
\]

where

\[
  Q(T)=16T^2+88T+125,\qquad
  A(T)=2048T^4-9728T^3+2880T^2+30456T-30375.
\]

For this **single fixed** arithmetic curve, exact computation gives:

\[
\begin{aligned}
 m&=7\cdot1433,\\
 m+2&=79\cdot127,\\
 Q(m)&=1297\cdot1241957,\\
 A(m)&=2029\cdot77878579\cdot131159911.
\end{aligned}
\]

The nine odd factors are pairwise distinct primes, confirmed using deterministic trial division; none lies in the XV exceptional set `3,5,11,13,19,61,109,137,149`. We also directly compute the same specialization of the actual 36×36 cubic-gradient Macaulay determinant divided by the nonzero 9×9 extraneous minor and `4^7`, obtaining

\[
\boxed{\Delta_m=278537663119442642741297307285782794475636820681644954668.}
\]

The entire polynomial identity (rather than just the specialization) was certified by 28 exact Macaulay determinant evaluations and degree-27 interpolation in XV. As before, the resultant-to-plane-discriminant normalization is a **standard algebraic theorem, not yet Lean formalized here**.

## 1. Exact local geometry at every bad prime

**Crucial improvement over XV:** we do not merely infer node thickness from the plane discriminant. Every geometric singular point is directly identified, the Hessian is checked to be invertible, and a chosen *integral* lift of its coordinates has `F_m` exactly divisible by `p` and not by `p²`.

For each listed prime `p`, the script computes the actual affine singular ideal

\[
(f_m,\partial_xf_m,\partial_yf_m)\subset\mathbf F_p[x,y]
\]

using a **lexicographic Gröbner basis**. It separately checks the singularity equations on the line at infinity (`Y=1`, `Z=0`), and verifies that the quotient singular scheme is reduced. Adding the genuine affine Hessian to the singular ideal gives the unit ideal at every affine bad prime, proving Hessian nondegeneracy over the full algebraic closure, not just over `F_p`-rational points.

| `p` | Singular points, in the stated affine chart | `#` | `F_m(lift)/p mod p` |
|---:|---|---:|---:|
| 2 | `(0,1),(1,0)` on `Z=1` | 2 | 1, 1 |
| 7 | `(1,1)` on `Z=1` | 1 | 5 |
| 79 | `(-1,0)` on `Y=1` | 1 | 48 |
| 127 | `(-1,0)` on `Y=1` | 1 | 79 |
| 1297 | `(35,35)` on `Z=1` | 1 | 1230 |
| 1433 | `(1,1)` on `Z=1` | 1 | 7 |
| 2029 | `(1587,1245),(1245,1587)` on `Z=1` | 2 | 822, 822 |
| 1241957 | `(600910,600910)` on `Z=1` | 1 | 1073325 |
| 77878579 | `(76427772,51886683)` and transpose on `Z=1` | 2 | 10415868, 10415868 |
| 131159911 | `(88848881,40214276)` and transpose on `Z=1` | 2 | 51139611, 51139611 |

Every listed `F_m(lift)/p mod p` is nonzero; the accompanying JSON preserves all 14 Hessian residues and the full machine-checkable coordinates. For the two infinity points, the `Y=1` Hessian is 15; the complete infinity gcd is `(u+1)` precisely at 79 and 127, and one at every other bad prime.

### Why this proves regularity of the TOTAL surface, not just the fibre

At a singular point of the mod-`p` fibre, choose the above integer affine lift `a,b` and set `u=x−a`, `v=y−b`. In the regular local ambient ring with maximal ideal `\mathfrak m=(p,u,v)`, Taylor expansion gives

\[
 f_m(a+u,b+v)\equiv f_m(a,b)\pmod{\mathfrak m^2},
\]

because the two partial derivatives vanish modulo `p`. Since `v_p(f_m(a,b))=1`, it follows that `f_m \notin \mathfrak m^2`. Thus its quotient local ring is regular. This argument works identically in the `Y=1` infinity chart and in characteristic two; it does **not** invoke a prior identification of a plane discriminant with a stable boundary divisor.

Every bad fibre is reduced and has only ordinary nodes. The hypersurface is a flat relative effective Cartier divisor of `P²_Z` (the coefficients of `X⁴`, `Y⁴`, and `Z⁴` are units), and adjunction gives

\[
\omega_{\mathcal C/\mathbf Z}\simeq\mathcal O_{\mathcal C}(1).
\]

This sheaf is ample on every fibre, so the nodal fibres are stable. Connectedness follows from the standard hypersurface cohomology exact sequence. Hence **conditional only on the classical plane-discriminant theorem ruling out all *unlisted* bad primes**, the above computations plus standard Jacobian/adjunction criteria give a regular semistable arithmetic genus-three surface directly over `Spec Z`.

There are 14 geometric nodes across 10 bad primes, all of smoothing thickness 1. On this regular semistable model the *finite* Noether boundary is therefore, by the definition in the Faltings–Moret-Bailly formula,

\[
\boxed{D=\sum_p \#\operatorname{nodes}(\mathcal C_{\bar{\mathbf F}_p})\log p=\log\Delta_m.}
\]

This equality now comes from **direct node counts**, rather than being installed as an assumption that `D` equals a candidate plane discriminant.

## 2. Reuse the explicit archimedean Hodge estimate from XV

Because `m=10031≥10000`, the three finite analytic graph patches from XV (two around `x=±1`, one scaled around `x=0`) apply to this exact curve. Their Rouché separation, derivative majorants, determinant lower bound and six-permutation Andréief argument give

\[
 \det G_{\rm Hodge}\ > \ c m^{-3},\qquad
 c=\frac{3}{1024\cdot10^{12}}.
\]

This is an actual **analytic argument using classical Rouché and implicit-function theorems**, grounded in rational error estimates from `genus3_iteration_xv_verify.py`. It is **not yet a Lean theorem**; in particular, the area pushforward and comparison with the compact Hodge pairing are still to be checked as implementations.

Relative adjunction and the exact sequence

\[
0\to\mathcal O_{\mathbf P^2_{\mathbf Z}}(-3)
\to\mathcal O_{\mathbf P^2_{\mathbf Z}}(1)
\to\omega_{\mathcal C/\mathbf Z}\to0
\]

with vanishing `H¹(P²_Z,O(-3))` identify `X,Y,Z` with a *primitive integral basis* of `H⁰(\mathcal C,ω)`. Thus the stable Hodge height in the **Faltings L² norm convention** is exactly

\[
 h=-\tfrac12\log\det G_{\rm Hodge}
 <\tfrac32\log m-\tfrac12\log c.
\]

This is an arithmetic degree over `Spec Z`, so no fixed finite-height error is suppressed. The match of the Hodge norm normalization with the arithmetic Noether source should be checked once, but the usual standard convention is the stated one.

## 3. Explicit arithmetic BMY numerical closure, with no O(1)

From the explicit factor formula (valid for `m≥10`),

\[
 D=\log\Delta_m\ge12\log m+26\log2.
\]

Use the **standard external** genus-three arithmetic Noether identity and Wilms delta bound:

\[
12h=W+D+\delta_F-12\log(2\pi),\qquad
\delta_F>-6\log(2\pi^4).
\]

Then

\[
\begin{aligned}
 W-3D
 &< -30\log m-6\log c-104\log2
       +6\log(2\pi^4)+12\log(2\pi)\\
 &= -30\log m+72\log10-26\log2-6\log3+36\log\pi.
\end{aligned}
\]

Using `π<4`, `3>2`, `m≥10⁴` and `10>2` gives the completely explicit strict estimate

\[
\boxed{ W-3D < -48\log10+40\log2 < -8\log2 <0.}
\]

This is a considerably more precise candidate than XV's `-30 log m+O(1)` and shows that the analytic constants are **not** the bottleneck for this concrete example.

## 4. Evidence levels, risks and next Lean gates

- **Exact external verification:** integer factorization and primality by deterministic trial division; all bad-prime affine Gröbner bases; all projective-infinity gcds; ordinary-node Hessians; all 14 mod-`p²` regularity certificates; arithmetic degree comparison algebra. The actual normalized Macaulay determinant was independently checked at `m=10031`; the complete polynomial identity comes from XV's frozen 28-point certificate and classical resultant theorem.
- **Classical mathematics invoked:** singular-fibre/discriminant criterion; regular local hypersurface criterion; flatness and plane adjunction; stable-curve definition; integral cohomology for `O(-3)`; Rouché, holomorphic IFT, Andréief; Faltings–Moret-Bailly Noether; Wilms' lower bound.
- **Not yet a complete Lean proof:** no new Lean file has been compiled. The projective family and nodal regular model have not been instantiated in Mathlib; neither have the three compact Hodge patches or the actual arithmetic Noether isomorphism. The external CAS certificates themselves are not proof assistant certificates. This should be called an **explicitly audited classical-proof candidate for one curve**, not a fully formalized result or a general genus-three theorem.

### Optimal next instructions to Sparkie/Codex

1. Target **only `m=10031`**, not all arithmetic progressions. Add a finite checker that reproduces the 10 modular Gröbner bases and 14 mod-`p²` regularity witnesses, with no sampled-prime substitutes. Reuse the stable singularity/discriminant lemma and the 28-point resultant producer from XV.
2. Use the actual projective plane quartic over `Spec Z`; derive relative `ω≅O(1)`, the rank-3 coordinate basis, connected fibres, nodality and regular total space. Only after that connect the finite boundary `D` to node counts.
3. Transfer `HodgePatch.GramIntegral.andreief` to the three genuine holomorphic branch area measures, ideally reusing the `QuarticContraction` Banach producer, not assuming a positive abstract patch area.
4. Close with one theorem carrying the **specific concrete** `m=10031` and the standard named Noether/Wilms external library inputs. The first target is the effective inequality `W-3D < -8 log 2`, **not** a general `M_3` theorem.

References: [de Jong, *Explicit Arakelov Geometry*, Noether Cor. 1.6.3](https://wiki.epfl.ch/waldspurger/documents/dejong-thesis.pdf); [Wilms, *New explicit formulas for Faltings' delta-invariant*, Cor. 1.2](https://arxiv.org/abs/1605.00847); [Magma handbook, DiscriminantOfTernaryQuartic](https://magma.maths.usyd.edu.au/magma/handbook/text/1602).
