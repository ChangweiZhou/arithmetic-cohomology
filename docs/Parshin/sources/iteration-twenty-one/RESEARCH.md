# Iteration XXI: twisted torsion, a true hyperelliptic-transverse family, and odd-prime arithmetic compensation

**Date**: 2026-10-08 (America/New_York).  **Scope**: independent exact Ciani algebra, ordinary-node analysis in residue characteristics >=5, and rigorous archimedean scaling. The proposed global BMY asymptotic uses specified standard arithmetic comparisons at the prime 2 and is **not a Lean theorem** or an unconditional assertion about the general genus-three moduli space. GitHub read-only at head `993712b0a87167aa0792427faaba3bf4131ab957`.

## 1. What the user's revised twisted-torsion paper really proves

Let `g=3` and let `L in Pic^2(X)` be acyclic. In the paper's exact normalization,

`Q_Ar = det'(Delta_Ar)/Area_Ar`, `D_Ar=log Q_Ar`, `delta_F=c_3-6D_Ar`, and

`T_X(L) = B_{3,2} (Q_Ar/det Im Omega)^(-1/2) ||theta(L-D)||^2`, with `B_{3,2}=(2*pi)^4 exp(c_3/4)`.

Hence the *exact ratio identity*

`T_X(L)/T_X(M)=||theta(L-D)||^2/||theta(M-D)||^2`

holds for all acyclic `L,M in Pic^2(X)` with the same surface norm convention. And the exact genus-three anomaly-normalization formula is

`log T_X(L) - delta_F(X)/12 - (1/2)log det Im Omega - log||theta(L-D)||^2 = 4log(2*pi)+c_3/6`.

In a one-node separating degeneration of genus `1+2` with theta parameters chosen away from theta, `log T_X(L)=(2/9)log |t|^(-1)+O(1)`. Consequently one cannot bound raw twisted torsion by a constant depending only on `g,d`. The comparison ratio eliminates this *common* anomaly, but not Brill--Noether theta zeros or integral-lattice defects.

In degree `d=5` the higher-spin bosonization integration (three evaluation points) gives

`T_X(L) = ((2*pi)*exp(c_3/4)/6)*(Q_Ar/det Im Omega)^(-1/2)*Z_{3,5}(X,L)`;

thus for any `L,M in Pic^5(X)`, `T_X(L)/T_X(M)=Z_{3,5}(X,L)/Z_{3,5}(X,M)`.

The choice `L=K_X(p)` has degree 5 and `H^0(K_X(p))=H^0(K_X)` of dimension 3; however `H^1(K_X)=1`. The simpler acyclic point-insertion theorem **cannot** be applied directly to `K_X -> K_X(p)`: its connecting homomorphism/determinant-line correction must be preserved. This exactly matches the repository's integral Čech/DRR insertion work.

## 2. Modified Horikawa double-conic test, with better denominator arithmetic

Let `Q=XZ-Y^2`, `G=X^4+Y^4+Z^4`. Work in weighted projective space `P(1,1,1,2)` with the smooth family near `s=0`:

`Q=s W`, `W^2=G`.

For `s=0`, parametrizing the conic as `(X,Y,Z)=(u^2,uv,v^2)` gives the double cover

`W^2=u^8+u^4 v^4+v^8`,

with eight distinct branch points in characteristic zero, thus a smooth genus-three hyperelliptic curve. In degree two, the relation `XZ-Y^2=sW` gives `det Petri multiplication =s` in an adapted primitive canonical-ring frame. For `s != 0`, elimination gives a plane quartic `Q^2-s^2 G=0`, generically nonhyperelliptic.

Set `s=1/N`, multiply by `N^2`, and consider the primitive integral ternary quartic

`F_N=N^2(XZ-Y^2)^2-(X^4+Y^4+Z^4)`.

This is not the same G as the older `X^4+Z^4` Horikawa example; adding `Y^4` makes the reduction at every odd prime dividing N a **smooth Fermat quartic**.

## 3. Complete primitive discriminant

Use `(X,Y,Z)=(U+V,W,U-V)`; the determinant of this linear substitution has absolute value 2. Put `n=N^2`. The even Ciani quartic has coefficients

`a=b=n-2`, `c=n-1`, `f=-n-6`, `g=-n`, `h=n`,

meaning `a U^4+b V^4+c W^4+2(f U²V²+g U²W²+h V²W²)`.
Its associated symmetric matrix has principal 2x2 minors

`2-3n, 2-3n, -16(n+2)`

and determinant `-16(n-2)`.

For a general even ternary quartic, singularity classification by the number of nonzero coordinates yields the discriminant factors

`a b c * (minor_0 minor_1 minor_2)^2 * det(M)^4`.

Why these multiplicities? Each `a_i=0` gives one generic axial node; each principal 2x2 minor zero gives two generic transverse nodes; `det(M)=0` gives four generic transverse nodes from the four independent sign classes of three nonzero coordinates. The total coefficient degree is `3+3*2*2+3*4=27`, exactly the primitive ternary-quartic discriminant degree. Specializing to Fermat `U^4+V^4+W^4` fixes the prefactor `2^40`; dividing by the GL3 weight-36 effect of the determinant-2 coordinate change gives prefactor `2^4` in original coordinates. Thus

`Disc(F_N) = 2^28 (N²-2)^6 (N²-1) (3N²-2)^4 (N²+2)^2`.

The coefficient identities, constant at N=0, and projective node Hessians have independent exact-SymPy checks. This statement is about the **primitive plane discriminant**, not an a priori identification with a stable discriminant at p=2.

## 4. Complete odd-prime nodal fibers for N = 3 modulo 24

For every such N and every p>=5, the four candidate residues `n=2,1,2/3,-2` are distinct. Every listed singularity is a geometric ordinary node; its local parameter derivative with respect to n is `Q^2` and is a p-adic unit (one of `1,4,9`). Hence its smoothing thickness is `ord_p(n-a)` for the corresponding a. These are actual stable plane quartic fibers:

* `n=2`: product of four distinct lines; six nodes; K4, all edges non-bridges.
* `n=1`: geometrically irreducible quartic with one node.
* `3n=2`: two smooth conics crossing at four distinct nodes.
* `n=-2`: geometrically irreducible quartic with two nodes.

Each component is stable, and the nodes are all nonseparating in the full polarized graph. The geometrically irreducible statements with <=2 nodes follow from Bezout (a reducible quartic with only transverse intersections would require >=3 intersection points). The 4-node and 6-node factorizations are transparent in Ciani coordinates.

At p=3, `N` is divisible by 3, so the reduction is `-G`, a smooth Fermat quartic. The same is true for any *odd* p|N, since `N=0 mod p`. This corrects the intuition that denominator primes themselves must pay the archimedean hyperelliptic proximity cost.

For `N=3 mod24`, `ord_2(N²-1)=3` and the other three displayed factors are odd; therefore `ord_2 Disc(F_N)=31` for every N. The 2-adic model is not proved stable by this computation, but its raw discriminant valuation is fixed, not growing with N.

The **actual odd-prime stable boundary degree**, by the ordinary-node thickness calculations, equals

`D_odd(N) = 6 log(N²-2) + log((N²-1)/8) + 4 log(3N²-2) + 2 log(N²+2)`.

Consequently `D_odd(N)=26 log N + 4log3-3log2+o(1)`.

Examples: `N=3` gives `D_odd=6log7+8log5+2log11`. `N=27` gives bad odd factors 727 (six nodes), 7 & 13 (one each), 5 & 19 & 23 (four each), 17 & 43 (two each). No collision of different factors can occur at any odd prime >=5 along this progression.

## 5. Archimedean Hodge growth directly from the smooth hyperelliptic family

Let `s=1/N`. In the chart Z=1 put `q=x-y²`, `G=x^4+y^4+1` and use weighted equations

`f1=q-s W`, `f2=W²-G`.

The 2x2 Jacobian in the (y,W) directions is `J=2W(q_y)-sG_y`. On the weighted family `q=sW`, the eliminated plane quartic `F_s=q²-s²G` satisfies

`(F_s)_y=sJ`.

The integral plane equation is `F_N=N²F_s` and therefore `(F_N)_y=N J`. Thus the three classical plane canonical residues in the basis `(1,x,y)` are exactly `N^{-1}` times the corresponding weighted-complete-intersection canonical residues. Since the *weighted* family extends smoothly to s=0, its actual Hodge Gram in this basis has a finite positive-definite limit `G_0`, hence

`det Gram_plane(C_N)=N^(-6) (det G_0 + o(1))`.

Its archimedean frame contribution to Faltings height is `3log N+O(1)`. Also `delta_F(C_N)=delta_F(C_0)+o(1)` by continuity along the **smooth** family. For a degree-two acyclic family of line bundles away from theta, `log T_X(L)=O(1)` here: there is no neck and no scalar analytic blow-up. The zero of `chi'_18` has order 2 in s because the Petri determinant is s, and so the archimedean Horikawa remainder has the *unfavorable* leading term `+(4/3)log N`.

## 6. Conditional but sharp global implication, and its two independent routes

Assume the standard exact arithmetic Noether identity with the same integral Hodge and L2 norms, and that the 2-adic stable Hodge lattice differs from the primitive plane lattice by an index bounded independently of N along N=3 mod24. The latter can be deduced from the conventional primitive plane-discriminant/Horikawa comparison `v_2 Disc=delta_2+9j_2+i_2` with nonnegative terms, since its left side is the fixed integer 31; the actual geometric realization at p=2 is an explicit outstanding proof gate.

Then

`h_F(C_N)=3log N+O(1)`, `D(C_N)=26log N+O(1)`, `delta_F(C_N)=O(1)`,

and arithmetic Noether gives

`W(C_N)-3D(C_N) = -68log N+O(1)`.

Independently, the Horikawa/chi18 relation says `W-3D=(4/3)(Hyp-2D0)+Phi_inf`. At odd p>=3 the primitive plane model is already nodal stable and its Petri map is integral-isomorphic, so `Hyp_odd=0`, `D0,odd=26log N+O(1)`. The complex fibers tend to a smooth hyperelliptic curve, with `||chi'_18||~c/N²` and bounded delta; thus `Phi_inf=(4/3)log N+O(1)`. Bounded p=2 corrections yield `-68log N+O(1)` again. These are **two checks of the coefficient**, not independent unconditional BMY proofs.

This is a concrete *potential infinite strict-BMY subfamily*. The proof gates are: (i) projective weighted family plus canonical-residue identification, (ii) odd-place scheme nodality and thickness from completed local charts, (iii) uniform p=2 stable-lattice comparison, (iv) exact arithmetic normalization. The universal genus-three inequality remains entirely open.

## 7. What the sharper twisted torsion changes in the global strategy

* The raw twisted determinant cannot have an all-moduli bound even for a fixed degree. Thus large-genus scalar upper improvements alone cannot close BMY.
* Acyclic degree-2 ratios cancel the scalar anomaly **exactly**, reducing to theta-norm ratios. For degree-5 twists, integrated bosonization gives the ratio of three-point Coulomb-gas partition functions. These directly match the 3x3 residue evaluation/Andreief machinery now proved in GitHub Iteration XVII.
* The canonical bundle K has h1=1, whereas K(p) is of degree 5, h1=0, and still has the same 3-dimensional H0 vector space. Therefore the bridge from twist theory to the Hodge lattice must retain the actual determinant-of-cohomology connecting map. GitHub's Čech/DRR integral insertion is appropriate; an acyclic insertion lemma applied to K would be invalid.
* The explicit `C_N` family is the required test across the smooth hyperelliptic divisor. It shows concretely that the finite compensation is **not** necessarily located at primes dividing the rational denominator N; it can move to primes dividing nontrivial discriminant polynomials of degree 26.

No repository writes were made.
