---
title: "Genus-three Parshin iteration: a signed thick-node test for the Petri--Plücker packet"
subtitle: "A primitive degree-12 evaluation divisor and a fixed 15-fibre redundancy mechanism"
author: "Research working note"
date: "9 October 2026"
geometry: margin=24mm
fontsize: 11pt
colorlinks: true
---

# Abstract and decision

**Main result of this iteration.** We can complete the **local geometric and integral-evaluation part** of the previously proposed thick-node regression at primes dividing $3a+1$. At every residue characteristic $q\ge7$, with $k=v(3a+1)>0$, the plane quartic

$$
C_a:\quad (a+1)(XZ-Y^2)^2+a(X^4+Y^4+Z^4)=0
$$

has a stable special fibre consisting of **four lines in general position**, with **six nodes**, each of thickness $k$. Nonetheless a *single* projection $[X:Z]$ and the three fixed fibres $x=0,2,3$ produce an actual degree-12 finite étale divisor on this stable model. The unsplit canonical and bicanonical evaluation matrices have explicit maximal minors **2 and 12**, respectively, independent of $k$; the Petri multiplication is integral invertible. The chosen fibres are unramified. Thus the local finite evaluation/Fitting and differential costs can be zero while the thickness-weighted stable boundary costs $6k\log Nv$.

The key reuse is **Frey's finite-cokernel cancellation**, **the complete Plücker ideal** from `Petri_branch`, and **finite-map ramification counting** from the old multipoint route. A second result shows that using a *fixed set of 15 base values* yields three unramified fibres at every smooth reduction of residue characteristic at least 17 (provided this projection extends), because the ramification degree of a genus-three degree-four map is only 12. The complete minor packet records the resulting primitivity without selecting a different global determinant at each prime.

**What this does not prove:** a single globally legal three-point witness with a controlled Hermitian norm; the original finite hyperelliptic-height estimate; a reduced-conductor BMY inequality; or any linear radical lower bound. The local computation proves that one previously feared **positive $k\log Nv$ cost does not have to occur at the six-node stratum**, but it does not eliminate possible costs at other strata, ramified evaluation fibres, or infinity.

**Provenance.** We independently recomputed all displayed polynomial and determinant identities with `verify_thick_node.py`; the machine-readable `verification_receipt.json` is included. The source code was written for this iteration and is **not a Lean formalization**. We inspected `ChangweiZhou/arithmetic-cohomology`, branch `codex/parshin-ramification`, at commit `49ddb8ea0f3d1a` (October 9, 2026). The relevant earlier Lean packages are `Petri_branch`, `PrymDoubleConic`, `FreyAdaptive`, `Multipoint`, `Envelope`, and `PrymCorrelatedPacket`.

# 1. Setup and the precise signed quantity

Let $R$ be a complete discrete valuation ring with fraction field of characteristic zero, residue characteristic $q\ge7$, and $i\in R$ with $i^2=-1$. (For the application, base-change the original family to the fixed field $L=\mathbb Q(i,\sqrt2)$ and complete at a prime.) Let $a\in R$ satisfy

$$
T=3a+1\in\mathfrak m_R\setminus\{0\},\qquad k=v_R(T)\ge1.
$$

Write $Q=XZ-Y^2$, $G=X^4+Y^4+Z^4$, and $\Phi_a=(a+1)Q^2+aG$. Let $D_{0,v},D_{1,v}$ denote **thickness-weighted** stable boundary costs, and let $R_{\rm node,v}$ count geometric nodes once. The integral Petri map is

$$
\mu_R:\operatorname{Sym}^2H^0(\mathcal C,\omega_{\mathcal C/R})
\longrightarrow H^0(\mathcal C,\omega_{\mathcal C/R}^{\otimes2}).
$$

For $j=1,2$ let $E_j$ denote evaluation of $\omega^j$ on a finite flat divisor, and let $I_{r}(E_j)$ be the ideal of its rank-$r$ maximal minors. The existing `Petri_branch/Plucker.lean` proves $I_6(E_2\mu_R)=\det(\mu_R)I_6(E_2)$ at the level of actual matrices and ideals.

Our local gate is to determine, without defining away any costs, whether $v(I_3(E_1))$, $v(I_6(E_2))$, $v(I_6(E_2\mu_R))$, and the derivative orders of the chosen finite map can be made **independent of $k$**. The signed quantity relevant to the previously derived finite Petri-height bound is locally $9\mathcal E_v-D_{0,v}-3D_{1,v}$, where $\mathcal E_v$ is the *finite* part of a legitimate evaluation witness. An actual global witness must use one correlated choice, not an independently optimized triple at each $v$.

# 2. The six-node $K_4$ stable fibre, with exact smoothing order

**Proposition 2.1 (complete special-fibre description).** At $\bar a=-1/3$ one has the identity

$$
\boxed{
3\Phi_{-1/3}
= -(X-Y+Z)(X+Y+Z)(X-Z+iY)(X-Z-iY).
}
\tag{2.1}
$$

The four lines are in general position in residue characteristic $q\ge7$. They meet in six distinct transverse nodes. The dual graph is $K_4$, each component is a rational curve meeting the others in three points, and the fibre is stable of arithmetic genus three. All six edges are nonseparating.

*Proof.* The polynomial factorization is an exact identity. In $Z=1$, the six intersections are

| Lines | $(x,y)$ | $Q(x,y,1)^2$ |
|:---:|:---|:---:|
| $1,2$ | $(-1,0)$ | $1$ |
| $1,3$ | $(-i,1-i)$ | $-1$ |
| $1,4$ | $(i,1+i)$ | $-1$ |
| $2,3$ | $(i,-1-i)$ | $-1$ |
| $2,4$ | $(-i,-1+i)$ | $-1$ |
| $3,4$ | $(1,0)$ | $1$ |

The determinants of the affine Hessians are $\pm64/9$ or $\pm128i/9$; these are units since $q\ge7$. No three lines concur, and each line meets three other lines. The dual graph has $4$ vertices and $6$ edges, so $b_1=6-4+1=3$ and $g=3$. A rational component meeting three other components is stable. Every edge of $K_4$ lies on a cycle. $\square$

**Proposition 2.2 (transverse smoothing and node budget).** In an étale/formal neighbourhood of each node, the family has an equation

$$
uv=T\cdot \varepsilon,\qquad \varepsilon\in R[[u,v]]^\times,
\tag{2.2}
$$

possibly after replacing the local coordinates. Consequently all six stable nodes have smoothing thickness $k=v_R(T)$ and

$$
\boxed{D_{0,v}=6k\log Nv,\quad D_{1,v}=0,
\quad R_{\mathrm{node},v}=6\log Nv.}
\tag{2.3}
$$

*Proof.* Since $\partial\Phi_a/\partial a=Q^2+G$, the equation $2Q^2-G=0$ at $a=-1/3$ implies

$$
\left.\frac{\partial\Phi_a}{\partial a}\right|_{\text{node},\,a=-1/3}=3Q^2\in R^\times.
\tag{2.4}
$$

Moreover $\partial T/\partial a=3$ is a unit. Every node is an ordinary double point by Proposition 2.1, and (2.4) makes the one-parameter deformation transverse to its discriminant. The standard relative formal Morse/ordinary-node normal-form theorem makes the smoothing parameter $T$ times a unit, not $T^m$ for an unknown exponent. Its valuation is therefore $k$. All nodes are nonseparating in $K_4$. This is a local algebraic-geometric use of the ordinary-node normal form, **not** a new Lean scheme theorem. $\square$

*Important model convention.* When $k>1$, the stable total surface can have an $A_{k-1}$ singularity. Its regular resolution inserts a chain and should not be used to redefine the number of **stable** nodes. Equation (2.3) distinguishes one node of thickness $k$ from $k$ nodes on a regular resolution.

# 3. One projection and an actual finite flat degree-12 divisor

Use

$$
\pi=[X:Z]:\mathcal C\longrightarrow\mathbb P^1_R.
\tag{3.1}
$$

Its projection centre $P=[0:1:0]$ has $\Phi_a(P)=2a+1$. Modulo $T$ this is $1/3$, so it is an $R$-unit. Thus the projection has no base point on the family and, near the finite base values used below, it is finite free of degree four.

On $Z=1$, with $x=X/Z$, $y=Y/Z$, the defining polynomial is

$$
\boxed{
f_a(x,y)=(2a+1)y^4-2(a+1)xy^2
+(a+1)x^2+a(x^4+1).
}
\tag{3.2}
$$

For $b\in\{0,2,3\}$ let

$$
A_b=R[y]/\bigl((2a+1)^{-1}f_a(b,y)\bigr),
\qquad D_b=\operatorname{Spec}A_b.
\tag{3.3}
$$

The polynomial is monic of degree four, so $A_b$ is *actually free of rank four* over $R$ with basis $1,y,y^2,y^3$. The disjoint divisor

$$
D=D_0\sqcup D_2\sqcup D_3\subset\mathcal C
\tag{3.4}
$$

is finite flat of degree twelve, defined **without globally splitting the twelve points**.

**Proposition 3.1 (uniform étaleness at the $K_4$ degeneration).** At $a=-1/3$,

$$
3f_{-1/3}(x,y)=y^4-4xy^2-(x^2-1)^2
\tag{3.5}
$$

and

$$
\boxed{
\operatorname{disc}_y\bigl(3f_{-1/3}(b,y)\bigr)
=-256(b^2-1)^2(b^2+1)^4.
}
\tag{3.6}
$$

At $b=0,2,3$ these discriminants have prime support contained in $\{2,3,5\}$. Thus $D/R$ is finite **étale** for all residue characteristics $q\ge7$. It is supported on the smooth locus of $\mathcal C$, and $d\pi=dx$ is a unit along $D$.

*Proof.* The factorization (2.1) in the affine chart becomes

$$
3f_{-1/3}=-(x-y+1)(x+y+1)((x-1)^2+y^2).
$$

Its four $y$-roots are $\pm(x+1),\ \pm i(x-1)$. Formula (3.6) follows from the discriminants of the two quadratic factors and their resultant. At $x=0,2,3$, the roots are pairwise distinct modulo every $q\ge7$. Equivalently their common discriminant is a unit, so the $D_b$ are étale. Every point of $D$ is therefore a smooth point of the special quartic, since it cannot be a crossing of two lines. As $\partial f/\partial y$ is a unit at these points, the implicit-function theorem supplies $x$ as a local parameter: $dx$ does not vanish there. $\square$

# 4. A universal Fitting certificate: minors 2 and 12

Adjunction for the relative plane quartic gives $\omega_{\mathcal C/R}\simeq\mathcal O_{\mathcal C}(1)$. The standard projective-space cohomology exact sequences yield actual integral identifications

$$
H^0(\mathcal C,\omega)=R\{Z,X,Y\},\qquad
H^0(\mathcal C,\omega^2)=R\{Z^2,XZ,X^2,YZ,XY,Y^2\}.
\tag{4.1}
$$

The Petri multiplication is an isomorphism in these bases, even on the reducible $K_4$ special fibre. The restriction maps

$$
E_1:R^3\to A_0\oplus A_2\oplus A_3,\qquad
E_2:R^6\to A_0\oplus A_2\oplus A_3
\tag{4.2}
$$

are **actual line-bundle evaluation maps**, after trivializing the powers of $\mathcal O(1)$ by $Z$ along $D$.

In the block $A_b$, the coefficients in the basis $1,y,y^2,y^3$ are

$$
E_{1,b}=\begin{pmatrix}1&b&0\\0&0&1\\0&0&0\\0&0&0\end{pmatrix},\qquad
E_{2,b}=\begin{pmatrix}
1&b&b^2&0&0&0\\
0&0&0&1&b&0\\
0&0&0&0&0&1\\
0&0&0&0&0&0
\end{pmatrix}.
\tag{4.3}
$$

**Theorem 4.1 (primitive evaluation for every thickness).** In the combined twelve-row matrices, take canonical rows $(1\text{-coefficient at }0,\ 1\text{-coefficient at }2,\ y\text{-coefficient at }0)$ and bicanonical rows $(1\text{-coefficient at }0,2,3;\ y\text{-coefficient at }0,2;\ y^2\text{-coefficient at }0)$. Their determinant values are exactly

$$
\boxed{\det E_{1,\mathrm{selected}}=2,\qquad
\det E_{2,\mathrm{selected}}=12.}
\tag{4.4}
$$

Consequently for all $q\ge7$ dividing $T$,

$$
\boxed{I_3(E_1)=R,\quad I_6(E_2)=R,\quad
\det\mu_R\in R^\times,\quad I_6(E_2\mu_R)=R.}
\tag{4.5}
$$

*Proof.* The selected matrices are block triangular. The constant-coefficient block of $E_2$ is the Vandermonde matrix on $0,2,3$ with determinant $(2-0)(3-0)(3-2)=6$; the $y$ block is the two-point Vandermonde on $0,2$, determinant $2$; the $y^2$ block has determinant $1$. The product is $12$. The canonical determinant is $2$. Both are units for $q\ge7$. The Petri isomorphism follows from (4.1), and `Petri_branch/Plucker.lean` supplies the full minor-ideal composition identity. $\square$

**Important strengthening of the previous checkpoint.** The maximal-minor certificates (4.4) are *independent of $a$*, as soon as $2a+1$ is invertible. Unlike the earlier `PrimeFive.lean` proof with formal coordinate inputs, here the target is the actual coordinate algebra of a degree-12 divisor on a relative plane quartic. At the $K_4$ place, the etaleness check makes that divisor lie on the smooth locus.

Because the étale algebra splits after a finite *unramified* local extension, (4.5) also ensures that some three genuine geometric evaluation points have unit canonical determinant; every such point has $d\pi$ a unit. This is a **local** choice only. A globally fixed triple and its complex radii have not been produced.

# 5. The signed thick-node test: what has now been decided

At $v\mid(3a+1)$ with $q\ge7$ the facts are:

| Local quantity | Established value |
|:---|:---|
| Stable dual graph | $K_4$ |
| Stable node count | $6$ |
| Full thickness | $6k$ |
| Separating thickness | $0$ |
| Petri determinant order | $0$ |
| Canonical and bicanonical packet Fitting orders | $0$ |
| Projection differential orders on the selected twelve-point divisor | $0$ |

In particular, a locally admissible triple extracted from the packet can have **zero finite evaluation-witness cost** at $v$, regardless of $k$. Its contribution to the formal signed expression in the earlier Petri-height reduction is then

$$
\boxed{\bigl(9\mathcal E_v-D_{0,v}-3D_{1,v}\bigr)=-6k\log Nv.}
\tag{5.1}
$$

This is **not** a theorem about an already assembled *global* witness: the old `Multipoint` theorem requires one globally chosen collection of sections or one legitimate unsplit determinant formulation with matched Hermitian metrics. Formula (5.1) proves the narrower but useful point that the thick $K_4$ fibre itself imposes **no unavoidable positive $k\log Nv$ evaluation cost**. The adverse local $k$-dependence that our previous `NEXT_GATE.md` feared is absent for this complementary projection.

Also, at this locus the Petri index is zero and de Jong's hyperelliptic divisor order $h_v=\ell(\mathrm{coker}\mu)-2\delta_{1,v}$ vanishes. This is compatible with, but does not prove, the sought **global** upper bound on hyperelliptic contact at 5.

# 6. Preventing parasitic ramification with a 15-fibre Plücker packet

An individually fixed base fibre may ramify at primes of **good** reduction of the curve. We can quantify this issue exactly. For the quartic (3.2), put

$$
C_b(a)=(a+1)b^2+a(b^4+1),\qquad
M_b(a)=(a+1)b^2+(2a+1)(b^4+1).
$$

Then

$$
\boxed{\operatorname{disc}_y f_a(b,y)
=256a^2(2a+1)C_b(a)M_b(a)^2.}
\tag{6.1}
$$

For the fibres $b=0,2,3$, the additional linear factors are

$$
\begin{array}{c|cc}
b&C_b(a)&M_b(a)\\\hline
0&a&2a+1\\
2&21a+4&38a+21\\
3&91a+9&173a+91
\end{array}
\tag{6.2}
$$

These are **not** among the four stable nodal factors. They show why a fixed choice of three fibres may incur arbitrary branch-disc costs at unrelated primes. Evaluation primitivity does **not** automatically imply unramified evaluation points or small $d\pi$.

**An explicit parasitic prime.** At $a=25$ the fibre $b=2$ has $C_2(25)=21\cdot25+4=23^2$, so $v_{23}(\operatorname{disc}_y f_{25}(2,y))=2$. Yet $23$ divides none of $a-1$, $3a+1$, $2a+1$, or $5a+3$. A direct Gröbner-basis test of the affine Jacobian ideal and the infinity chart over $\mathbb F_{23}$ gives the unit ideal, confirming that the **quartic itself is smooth modulo 23**. Thus a fixed evaluation fibre can ramify at a completely good prime: this is precisely the kind of parasitic derivative cost that the earlier Frey and complete-minor machinery must address.

There is, however, a reusable finite redundancy mechanism.

**Theorem 6.1 (15-fibre unramified-selection lemma).** Let $k$ be a field of characteristic zero or characteristic $q\ge17$, and let $C/k$ be a smooth genus-three curve with a separable degree-four map $\pi:C\to\mathbb P^1_k$. Among the 15 distinct base values $0,1,\ldots,14$ (when $\operatorname{char}k\ge17$), **at least three are unbranched**.

*Proof.* Since $q>4$, all ramification indices of the degree-four map are prime to $q$, so the map is tame. Riemann--Hurwitz gives

$$
\deg\operatorname{Ram}(\pi)
=(2g-2)+2\deg\pi=4+8=12.
$$

There are at most twelve geometric branch values. Of the fifteen distinct values, at least three are therefore not branch values. $\square$

**Corollary 6.2 (local complete-packet primitivity at smooth places).** Suppose the special fibre of $\mathcal C/R$ is smooth, the residue characteristic is $q\ge17$, and $2a+1\in R^\times$. Form the *single globally specified*, unsplit evaluation divisor

$$
D_{15}=\bigsqcup_{b=0}^{14}\pi^{-1}(b),
\qquad\deg D_{15}=60.
\tag{6.3}
$$

At least three of its degree-four blocks are finite étale and unramified for $\pi$. The canonical and bicanonical **full maximal-minor ideals** of the 60-point packet are unit ideals. The proof uses their three blocks and the minor formulas

$$
\det E_{1,\mathrm{selected}}=b_2-b_1,
\qquad
\det E_{2,\mathrm{selected}}
=\pm(b_2-b_1)^2(b_3-b_1)(b_3-b_2),
\tag{6.4}
$$

whose factors are units because the $b_j$ are distinct modulo $q$. All derivatives on those blocks are units.

This formalizes the useful *local* principle behind the earlier Frey complete-minor and Belyi-fibre ideas: **ramification cannot contaminate every block of a finite redundant packet**. The full Plücker vector retains the alternatives without installing a different global rational section at each place.

But taking the full vector's Hermitian norm requires a genuine finite-flat algebra metric and a correlated quotient estimate. `Envelope.lean` proves useful Cauchy--Binet/minimum-lift algebra, not the required global analytic bound. The corollary also says nothing yet about nodal places where $2a+1$ is not a unit, or about the finitely many smaller residue characteristics.

# 7. Controls, limitations and the next exact gate

**A useful control at $a=1$.** On the two-node stratum $a=1$, the same projection fibres satisfy

$$
\operatorname{disc}_y f_1(b,y)
=768(b^2+1)^2(3b^4+2b^2+3)^2.
\tag{7.1}
$$

Thus $b=2$ ramifies modulo 59 and $b=3$ modulo 11, even though the **algebraic Fitting minors remain 2 and 12**. These primes can actually divide $5^{2m}-1$ ($m$ divisible by 29 or 5, respectively). This demonstrates why checking the Plücker ideal alone would miss derivative costs. It is a meaningful next regression for the 15-fibre packet.

**What has been established in this iteration:** six-node $K_4$ geometry and smoothing order by explicit factorization, Hessians and versal deformation; an actual finite flat rank-12 evaluation divisor; local étaleness; integral maximal-minor identities independent of thickness; the generic fibre discriminant and parasitic factors; and an unconditional local 15-fibre selection theorem for smooth reductions. The attached SymPy script verifies the exact identities, and elementary projective geometry and Riemann--Hurwitz supply the stated standard geometric steps. The statements are not represented as new Lean kernel certificates.

**What is still missing:** a globally coherent construction of the 15-fibre evaluation **witness with Hermitian norms**, including how its exterior-power norm interacts with the derivative/divisor discriminant and trace pairing; a signed budget at other nodal strata (especially $a=1$ and $2a+1=0$); comparison at residue characteristic 5 using the smooth weighted hyperelliptic model; exceptional primes 2,3,5 and possibly 7,11,13; and proof that the final net witness cost is bounded by **reduced** node support.

**The next acceptance gate** should be a *trace/Vandermonde-corrected degree-60 packet theorem*:

1. Construct $D_{15}$ as a global finite flat divisor wherever $2a+1$ is invertible; define actual evaluation maps of $f_*\omega$, $f_*\omega^2$ to its finite algebra, and prove the universal unit-minor identities with coordinates/frames.
2. Construct the determinant/trace transition from the unsplit algebra basis to local geometric evaluations. Prove explicitly where $\tfrac12 v(\operatorname{disc}_y f_a(b,y))$ enters, **and preserve the signed $-I$ evaluation-cokernel term**. This is the earlier Frey Vandermonde-cancellation mechanism, not a new conjecture.
3. Prove a **single correlated finite-plus-archimedean Plücker quotient estimate**. A statement that independently bounds numerator and denominator norms is inadequate. The local 15-fibre unramified-selection lemma should be its finite-place input, not its desired conclusion.
4. Test one nontrivial $a=1$ prime (e.g. 11 or 59) and one place with $2a+1=0$, using the complementary projections. If the net cost retains an uncontrolled positive multiple of smoothing thickness, record the obstruction.

**Decision:** keep the Petri--Plücker route. The feared thick-node obstruction at $3a+1$ is locally eliminated by a single complementary projection. The hard remaining problem is now **global coordination of the overcomplete packet and its analytic norms**, together with the other nodal strata; it would be premature to claim a conductor inequality.

# Repository pointers and proof provenance

- [`Petri_branch` full-minor and fibre-algebra checkpoint](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/PETRI_BRANCH_2026-10-09.txt).
- [`PrymDoubleConic` weighted central fibre and Petri parameter](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/PRYM_DOUBLE_CONIC.md).
- [`DETERMINANT_ENVELOPE` and Hermitian Cauchy--Binet](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/DETERMINANT_ENVELOPE.md).
- [`Parshin/README.md`: exact Frey multipoint and cokernel steps](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/README.md).
- `verify_thick_node.py`: independent exact symbolic regression, generating `verification_receipt.json`.
