# Genus 3, iteration XV: explicit discriminant, semistable arithmetic progression, and direct archimedean Hodge saving

**Date:** 2026-10-08. **Source repository:** [ChangweiZhou/arithmetic-cohomology](https://github.com/ChangweiZhou/arithmetic-cohomology), branch `codex/parshin-ramification`, latest inspected head [`b6344c84f98303fd9c762d52f7e0135b3f4cc44e`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/b6344c84f98303fd9c762d52f7e0135b3f4cc44e). This iteration is independent of the GitHub `IterationEleven` cyclic-quartic family. **No GitHub writes or Lean builds were performed.**

**Proof status:** All stated polynomial and rational inequalities have an exact SymPy/Python certificate in `genus3_iteration_xv_verify.py`. The passage from these certificates to an arithmetic surface theorem invokes **standard but not locally Lean-formalized results**: Macaulay's cubic resultant formula, the algebraic/étale Morse lemma for ordinary nodes over DVRs (including characteristic two in the split hyperbolic case), relative plane-curve duality/adjunction, Rouché's theorem, Andréief's integral identity, the stable discriminant/node-thickness identity, Faltings–Moret-Bailly arithmetic Noether, and Wilms' delta lower bound. This is a **classical proof candidate for a very specific infinite subfamily**, not a Lean theorem, a complete independently peer-reviewed proof, or a general genus-three BMY statement.

## 1. The quartic

Consider the homogeneous integral pencil

\[
 F_t(X,Y,Z)=X^4+Y^4+Z^4-XYZ(X+Y+Z)+tX^2Y^2,\qquad t\in\mathbf Z.
\]

For smooth fibres, the canonical embedding is the plane-quartic embedding. Write `W_t` for the stable arithmetic self-intersection of the dualizing line, `D_t` for the stable finite-place boundary degree, and `h_t` for the arithmetic Hodge degree in the same normalization as Faltings' arithmetic Noether formula. We study **positive integers** `t` tending to infinity; this corrects the prior attempt to combine the complex `t→0` plumbing degeneration with arithmetic specializations `t=p^n→∞`.

## 2. Complete parameter discriminant

Put `s=x+y`, `p=xy` on `Z=1`. The equation is

\[
 f_t(s,p)=s^4+1-(4s^2+s+1)p+(t+2)p^2.
\]

Let

\[
 Q(t)=16t^2+88t+125,\qquad
 A(t)=2048t^4-9728t^3+2880t^2+30456t-30375.
\]

With the classical normalized quartic discriminant
\(\operatorname{Disc}(F)=\operatorname{Res}(F_X,F_Y,F_Z)/4^7\),

\[
 \boxed{\operatorname{Disc}(F_t)=4t(t+2)Q(t)A(t)^2.} \tag{2.1}
\]

The exact verifier constructs the real 36×36 degree-seven Macaulay matrix of the *actual cubic partial derivatives* and its 9×9 extraneous minor, evaluates their quotient divided by `4^7` at **28 distinct integer parameters**, and compares with the displayed degree-12 polynomial. The resultant degree bound ≤27 in the parameter and the 28 distinct evaluations then prove (2.1), **given the standard Macaulay resultant theorem**. One deliberately omitted sample `t=2` has a vanishing auxiliary minor and is *not* used as a quotient certificate. The calculation is independent of the older moving-quartic discriminant.

At `t→+∞`, the leading term of (2.1) is `2^28 t^12`. More concretely, for `t≥10`, `Q(t)≥16t²`, `A(t)≥1024t⁴`, so

\[
 \boxed{|\operatorname{Disc}(F_t)|\ge2^{26}t^{12}}. \tag{2.2}
\]

### Why the factors encode nodes

At `x≠y`, the Jacobian of the map `(x,y)→(s,p)` is invertible. Solving `(f_t)_s=(f_t)_p=0` gives

\[
 p=\frac{4s^3}{8s+1},\quad
 H(s)=s^4+2s^3-8s-1=0,\quad
 R_t(s)=(8t-16)s^3-12s^2-9s-1=0.
\]

The resultant `Res_s(H,R_t)=-2A(t)`. Each generic root of `A` corresponds to **two** singular points `(x,y),(y,x)`, explaining `A²`. At such points the symmetric-coordinate Hessian determinant is `3(4s²+6s+1)/s`; the discriminant of the quadratic `T²-sT+p` is `s²(1-8s)/(8s+1)`. The total ordinary-node Hessian is their product up to a unit. Moreover `∂F/∂t=x²y²=p²` is nonzero there, proving transverse smoothing whenever those expressions are units.

At `x=y=r`, the diagonal polynomial is `(t+2)r⁴-2r³-r²+1`. Its resultant with its derivative is `16t(t+2)Q(t)`. **Caution:** the `t+2` factor in this univariate resultant reflects degree drop at infinity, not a spurious finite diagonal node. The genuine finite nodes are `r=1,t=0`, and the pair `r=-1±i` at the two roots of `Q(t)`. The diagonal Hessian is `r(3r+2)(16r-1)` at its critical parameter, and `∂F/∂t=r⁴` is nonzero. Finally `t=-2` gives the unique point `[-1:1:0]` on the projective line at infinity with an ordinary node (Hessian determinant `15` on `Y=1`, in characteristic away from `3,5`).

The complete generic singular-fibre picture therefore consists of the `t`, `t+2`, `Q`, and `A` factors, with respective nodal counts `1,1,1,2`.

## 3. An explicit exceptional prime set and actual CRT progression

The following primes suffice to exclude collisions and degenerate Hessians in odd characteristic:

\[
 \boxed{S=\{2,3,5,11,13,19,61,109,137,149\}}.
\]

They are generated as prime divisors of the discriminants and resultants shown in the machine receipt: `disc A`, `disc Q`, `Res(A,Q)`, `A(0)`, `A(-2)`, `Q(0)`, `Q(-2)`, `disc H`, `Res(H,8s±1)`, `Res(H,4s²+6s+1)`, the off-diagonal `t+2` collision test, and the diagonal Hessian resultant. These include the previously mysterious prime `61`.

For every `p∉S`, the preceding explicit formulae and separability certificates show: if a specialization is singular modulo `p`, it consists of 1 or 2 ordinary double points with independent transverse smoothing directions. For `p∈S`, `p≥3`, **choose a residue at which the plane discriminant is a unit**. One convenient solution (checked by the exact script) is

| Prime | Selected `t mod p` |
|---:|---:|
| 2 | 1 |
| 3 | 2 |
| 5 | 1 |
| 11 | 2 |
| 13 | 2 |
| 19 | 1 |
| 61 | 1 |
| 109 | 1 |
| 137 | 1 |
| 149 | 1 |

The Chinese remainder theorem gives the **explicit infinite arithmetic progression**

\[
\boxed{t\equiv 7065897486221\pmod{11063029275870}}.\tag{3.1}
\]

Every fibre on this progression has good reduction at the exceptional odd primes. For any other odd prime, the explicit singular-point classification gives smoothness or ordinary nodes. This is an **all-primes** argument, not a scan up to an arbitrary bound.

### Crucial characteristic-two case

For every odd `t`, the special fibre modulo 2 has partial derivatives

\[
 F_X=YZ(Y+Z),\quad F_Y=XZ(X+Z),\quad F_Z=XY(X+Y).
\]

Solving the three equations together with `F=0` over the *algebraic closure* gives exactly the two points `[0:1:1]` and `[1:0:1]`. There are no all-nonzero solutions (which would force `[1:1:1]`, not on `F=0`), and no singular points with `Z=0`. On `Y=1`, put `X=u`, `Z=1+v` near the first point. Its quadratic tangent cone modulo 2 is `uv`, so it is a **split ordinary node** in characteristic two. The other is symmetric.

At the integral lift `[0:1:1]`, `F_t=2`, and both local first derivatives are multiples of 2. An integral local coordinate shift therefore cannot eliminate this first-order constant modulo 4. By the mixed-characteristic nodal normal-form lemma (for the split hyperbolic tangent cone), the local equation is `UV=2×unit`, and the same holds at the symmetric point. Hence each characteristic-two node has thickness one. Their total contribution is `2 log2`, agreeing with `v₂(Disc(F_t))=2` for odd `t`.

**Geometric integrity:** A reduced plane quartic having at most two ordinary nodes and no other singularities must be geometrically irreducible: if it had proper components, Bézout would force at least three intersection points, counted with transverse intersection multiplicity, or a worse-than-nodal intersection. All these fibres are therefore connected stable curves (the restriction of `O(1)` is their ample dualizing sheaf).

The standard local stable-discriminant theorem identifies the valuation of the discriminant section at a nodal DVR fibre with the sum of the local smoothing thicknesses. For primes outside `S` each factor of (2.1) has exactly the predicted nodal multiplicity. At exceptional odd primes the fibre is smooth; at 2 there are exactly two thickness-one nodes. **Consequently, by the cited standard local-theory steps, the specific arithmetic progression admits the equality**

\[
\boxed{D_t=\log\!\left|4t(t+2)Q(t)A(t)^2\right|}.\tag{3.2}
\]

This step is not yet a Lean theorem or separately vetted scheme-level geometric model; each standard nodal reduction and discriminant comparison must be instantiated explicitly in formalization.

At `t=7`, the exact factorization is

\[
\operatorname{Disc}(F_7)=2^2 3^6 5^2\,7\,61^3\,3469^2.
\]

The 61 exponent 3 means a `Q`-node plus the two `A`-nodes, not an unexpected extra family of degenerations. `3469` supplies another symmetric pair. The sequence (3.1) avoids the exceptional simultaneous 61 event.

## 4. Direct Hodge Gram bound in the **correct** archimedean regime `t→∞`

Let `t≥10^4`, `eps=t^(-1/2)≤1/100`, and fix `rho=1/100`. For the smooth complex fibre, use the standard plane-adjunction canonical basis

\[
\omega_1={x\,dx\over F_y},\quad
\omega_2={y\,dx\over F_y},\quad
\omega_3={dx\over F_y}.
\]

This is the restriction of the **integral** canonical-coordinate frame `X,Y,Z` to the affine chart `Z=1`.

### Two outer patches

Near `x=+1` or `x=-1` on the discs `|x∓1|≤rho`, substitute `y=eps z`. The exact polynomial equation becomes

\[
\mathcal F_{out}(x,z,eps)
 =x^4+1+x^2z^2-eps\,xz(x+1)-eps^2xz^2+eps^4 z^4=0.
\]

At `eps=0`, `x=±1`, it has the simple root `z_*=i sqrt(2)`. On `|z-z_*|=1/10`, the base polynomial `z²+2` has modulus `>0.27`; the difference from the actual polynomial on the stated polydiscs has modulus `<0.121`. Rouché gives one and only one root in this `z`-disc for **every** `x` in each outer disc and `eps≤rho`, simple by multiplicity counting. By the holomorphic implicit-function theorem and uniqueness, the roots glue to two holomorphic branch graphs. Uniformly,

\[
 |z|<1.52,\qquad 0<|F_y(x,eps z)|<4/eps.
\]

### The inner patch

Near `x=0`, substitute `x=eps u`, `|u|≤rho`, leaving `y=z`. The polynomial becomes

\[
\mathcal F_{in}(u,z,eps)
 =z^4+1+u^2z^2-eps\,uz(z+1)-eps^2u^2z+eps^4u^4=0.
\]

Fix `zeta=e^{i pi/4}`, so `zeta^4=-1`. On `|z-zeta|=1/10`, the base modulus `|z⁴+1|>0.32`, and the perturbation is `<0.001`. Rouché and IFT give the third holomorphic graph over the inner **physical** `x`-disc `|x|≤eps*rho`, with

\[
 |y-zeta|<1/10,\quad |y|>9/10,\quad 0<|F_y(x,y)|<6.
\]

Every one of these numerical inequalities has an exact rational certificate in the attached script; the complex-analytic Rouché/IFT reasoning is external classical mathematics, not a formalized Lean proof.

### Determinant and area

Choose one point from each of the three disjoint graph patches. The determinant of the **polynomial numerators** `(x,y,1)` has modulus greater than 1: the leading term is `(x_-−x_+)y_{in}` of modulus `≥1.782`, and the two error terms have combined modulus `<0.031`. The derivative bounds yield

\[
\left|\det\left({(x_i,y_i,1)\over F_y(x_i,y_i)}\right)_{i=1}^{3}\right|
>\frac{eps^2}{96}.
\]

The outer physical `x`-discs each have Euclidean area `π rho²`; the inner one has area `π eps² rho²`. Restrict Andréief to the six disjoint permutations of their product. The six copies cancel the `3!` in the Andréief identity. Since the global Hodge Hermitian form dominates restriction to these three curve patches in PSD order, the matrix determinant satisfies

\[
\begin{aligned}
\det G_{\mathrm{Hdg}}(t)
&\ge \frac{\pi^3\rho^6}{96^2}eps^6\\
&>\boxed{\frac{3}{1024\cdot10^{12}}\,t^{-3}}.\tag{4.1}
\end{aligned}
\]

The full Hodge norm on the compact complex curve is used; **we do not integrate 4-real-dimensional Lebesgue measure over the affine plane**, nor need a fictitious finite global `|dx|²` measure. The three contributions are pushforwards of ordinary 2-real-dimensional area on the holomorphic graphs.

This argument works in the *actual arithmetic limit* `t→+∞`, unlike the `t→0` single-node delta degeneration of iteration XIV.

## 5. Consequence under standard arithmetic Noether and Wilms input

Because `F_t=0` is a flat degree-four Cartier divisor of `P²_Z` and the fibres on (3.1) are stable, relative adjunction gives `ω_{C_t/Z}=O_{C_t}(1)`. From

\[
 0\to O_{P²_Z}(-3)\to O_{P²_Z}(1)\to O_{C_t}(1)\to0
\]

and `H¹(P²_Z,O(-3))=0`, the three coordinate sections `X,Y,Z` form a **literal integral Z-basis** of `H⁰(C_t,ω)`. There is no uncontrolled integral Hodge-lattice index along this subfamily.

With the standard Hodge metric `\frac i2\int\omega\wedge\bar\omega`, the metrized determinant line therefore has degree

\[
 h_t=-\frac12\log\det G_{\mathrm{Hdg}}(t)+K_{\mathrm{norm}},
\]

where `K_norm` is a fixed genus-three convention constant (`0` if the repository's Hodge normalization is used literally). By (4.1),

\[
 h_t\le \frac32\log t+O(1).\tag{5.1}
\]

By the all-prime nodal analysis and (2.2),

\[
 D_t\ge12\log t+26\log2.\tag{5.2}
\]

Faltings–Moret-Bailly arithmetic Noether at genus 3 states (in the repository's convention)

\[
 12h_t=W_t+D_t+\delta_F(C_t)-12\log(2\pi).
\]

Wilms, *New explicit formulas for Faltings' delta-invariant*, Cor. 1.2, proves

\[
\delta_F(C_t)>-6\log(2\pi^4).
\]

Putting these together yields the **new negative leading coefficient**

\[
 \boxed{W_t-3D_t<-30\log t+O(1)}.\tag{5.3}
\]

In particular, the preceding **classical-geometry proof candidate** establishes strict `W_t<3D_t` for all sufficiently large positive integers in the explicit progression (3.1). This does not establish the universal genus-three case. To promote (5.3) to a certified new theorem, the key remaining audit is a rigorous written or Lean verification of the *scheme-level* all-prime nodal model, its stable discriminant section normalization, and the exact Faltings metric identification. None of these bridges is to be hidden as an assumed `hD` or `hcomparison` field.

References for the allowed standard inputs:
- de Jong, *Explicit Arakelov Geometry* (Thesis), Cor. 1.6.3 for the arithmetic Noether formula and Mumford isomorphism. https://wiki.epfl.ch/waldspurger/documents/dejong-thesis.pdf
- Wilms, *New explicit formulas for Faltings' delta-invariant* (Invent. Math. 209), Cor. 1.2. https://arxiv.org/abs/1605.00847
- Yuan–Zhang, *Effective bound of linear series on arithmetic surfaces*, introduction for the Faltings Hodge metric and Noether convention.

## 6. Suggested Lean plan, limited to this one family

1. Add `FermatQuarticPencil.Discriminant`: construct the actual homogeneous quartic, its three genuine partial derivatives, a certified Macaulay producer, and the **28 specialized determinant evaluations** with an interpolation theorem. The `A,Q` identities are not enough unless the resultant-to-geometric-discriminant link is proved.
2. Add `FermatQuarticPencil.BadFibres`: formalize the `(s,p)` calculations, the Hessian formulae, the exceptional-prime resultants, the mod-2 exact Jacobian classification, and the CRT progression. Keep the nodal/étale normal-form theorem an explicit standard library target, not an axiom containing the final statement.
3. Add `FermatQuarticPencil.StableModel`: prove that the actual relative projective hypersurface is a stable curve over `Z` on the chosen progression, and identify its stable boundary divisor with (2.1). The resulting genus-three arithmetic surface must be the same object used by the Hodge line and Noether formula.
4. Add `FermatQuarticPencil.HodgeMass`: construct the actual three branch sections via Rouché/contraction, their finite pushed-forward area measures, the numerator and derivative inequalities, the all-six-box Andréief bound, and PSD transfer to the *actual* compact Hodge Gram.
5. Add `FermatQuarticPencil.NoetherClosure`: derive `(5.3)` from the actual arithmetic Hodge line, the actual stable discriminant and the named standard Noether/Wilms inputs. Do **not** treat a raw polynomial candidate as stable `D` or an arbitrary measure as the Hodge norm.

**What has changed from iteration XIV:** we no longer need to demand that an integer parameter approach the complex analytic node at `t=0`; the global finite discriminant is fully factored, exceptional residue characteristics are handled explicitly, and an independent three-patch construction bounds the Hodge height in the correct `t→∞` regime. The result remains **one-dimensional** inside the six-dimensional moduli-dominant slice, not a proof for arbitrary genus-three curves.
