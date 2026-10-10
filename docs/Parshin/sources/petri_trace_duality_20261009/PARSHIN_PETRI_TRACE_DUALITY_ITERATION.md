# Parshin--Petri iteration: one finite-flat projection and residue duality

**Research date:** 9 October 2026. **Repository baseline:** [`ChangweiZhou/arithmetic-cohomology`](https://github.com/ChangweiZhou/arithmetic-cohomology), branch [`codex/parshin-ramification`](https://github.com/ChangweiZhou/arithmetic-cohomology/tree/codex/parshin-ramification), commit [`d7e53249a116a`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/d7e53249a116a92884b2ebb5c21c9f293e3eb265).  **Status:** new unconditional algebraic lemmas and a finite-flat plane-model construction; no new Lean build, no arithmetic BMY inequality.

## Executive decision

**Replace the 60-point projection packet by a fixed rank-12 finite-flat packet and use monogenic residue duality instead of requiring each fibre to be étale.** The earlier `Petri_branch_2` checkpoint already proves primitive minors for three fibres of the projection `[X:Z]`, but has to exclude primes where its leading coefficient `2a+1` vanishes and uses redundant fibres to seek unramified ones. For the specific prime-power family, the complementary projection `[Y:Z]` is better: its leading coefficient is `a=5^{2m}`, a unit at *every* finite prime other than 5.

The cancellation is genuine at the level of the finite-flat algebra: an ordinary trace form acquires a discriminant factor at ramified fibres, while the canonical coefficient/residue functional gives a **unimodular duality pairing** even there. Consequently, parasitic branch primes need not contribute to the integral Plücker content. The arithmetic and archimedean comparison required to bound *reduced* stable conductor is **not** a consequence of these algebraic results.

## 1. The fixed integral family and one global projection

For an integer `m>=1`, set `a=5^(2m)` and let

\[
Q=XZ-Y^2,\qquad G=X^4+Y^4+Z^4,\qquad
\mathcal C_a:\ F_a=(a+1)Q^2+aG=0\subset\mathbf P^2_{\mathbf Z[1/10]}.
\]

The projection

\[
\pi=[Y:Z]:\mathcal C_a\longrightarrow\mathbf P^1_{\mathbf Z[1/10]}
\]

has centre `[1:0:0]`, where `F_a(1,0,0)=a`. Because `a` is a unit in `R=Z[1/10]`, the centre is disjoint from the entire model. On the affine chart `Z=1`, put `b=Y/Z`, `x=X/Z`. A fibre is the monic quartic algebra

\[
A_b=R[x]/(p_b(x)),\quad p_b(x)=x^4+\frac{a+1}{a}(x-b^2)^2+b^4+1.
\tag{1}
\]

In the opposite chart `Y=1` the equation is also monic of degree four in `X/Y`, since the leading coefficient remains `a`. These presentations give a finite-flat degree-four map, by the usual projective hypersurface/monic-algebra gluing argument. No splitting of the roots or étaleness of the fibres is required.

The three base sections `b=0,1,2` are disjoint over `R` (the difference 2 is a unit). Hence the actual inverse-image divisor

\[
D=\pi^{-1}(0+1+2),\qquad
H^0(D,\mathcal O_D)\cong A_0\times A_1\times A_2
\]

is finite flat of rank 12 over `R`. At a nodal special fibre it remains a finite-flat **Cartier divisor** of the plane model, even if its algebra is not étale. This does not claim that the model at 5 is stable: 5 is inverted here on purpose.

The plane-quartic adjunction and standard projective cohomology identify, for this flat Cartier plane family,

\[
\omega_{\mathcal C_a/R}\simeq\mathcal O_{\mathcal C_a}(1),\quad
H^0(\mathcal C_a,\omega)\simeq R\{Z,Y,X\},\quad
H^0(\mathcal C_a,\omega^2)\simeq R\{Z^2,YZ,Y^2,XZ,XY,X^2\}.
\tag{2}
\]

These are **plane-model** direct images. Their identification with the minimal stable model at every bad prime, especially at 5, is a separate matter.

## 2. An actual primitive rank-12 evaluation packet

In the power basis `(1,x,x^2,x^3)` of `A_b`, the canonical and bicanonical evaluations have coefficient blocks

\[
E_1(b)=\begin{pmatrix}1&b&0\\0&0&1\\0&0&0\\0&0&0\end{pmatrix},\qquad
E_2(b)=\begin{pmatrix}
1&b&b^2&0&0&0\\
0&0&0&1&b&0\\
0&0&0&0&0&1\\
0&0&0&0&0&0
\end{pmatrix}.
\tag{3}
\]

Stack the three blocks at `b=0,1,2` to obtain `E_1` of shape `12x3` and `E_2` of shape `12x6`. Rows are numbered from zero. Direct minors are

\[
\det E_1[0,4,1]=1,\qquad
\det E_2[0,4,8,1,5,2]=2
\tag{4}
\]

(up to a harmless sign depending on column ordering). These numbers are **independent of** `a` and of all the fibre discriminants. Thus

\[
\boxed{I_3(E_1)=I_6(E_2)=R}
\tag{5}
\]

because 2 is a unit in `R`. No choice of a different maximal minor at each prime occurs: the displayed single minors are globally units. This is stronger, for this specific family, than the earlier 15-value pigeonhole argument based on at most 12 branch values.

Over residue characteristics `q>=7`, all four genuine nodal parameter factors `a-1`, `3a+1`, `2a+1`, `5a+3` are covered by the **same projection** and same three fibres. Even at a thick node, there is no *extra* integral evaluation index in this coefficient frame. The statement concerns the evaluation packet on the plane model; it does not assert zero metric or stable-Hodge transition costs.

## 3. The missing mechanism: monogenic Gorenstein residue duality

Let `R` be any commutative ring, and let

\[
f(T)=T^4+c_3T^3+c_2T^2+c_1T+c_0\in R[T],\qquad A=R[T]/(f).
\]

Define `tau:A->R` to be the coefficient of `T^3` in the canonical degree-<4 representative. Then

\[
\langle u,v\rangle_{\mathrm{res}}=\tau(uv)
\]

is a **perfect pairing**. Indeed, with basis `(1,T,T^2,T^3)`, its Gram matrix is anti-triangular with ones on the antidiagonal; hence

\[
\boxed{\det K=1.}\tag{6}
\]

This proof works in every characteristic and when `f` has multiple roots. Equivalently, multiplication followed by `tau` identifies `A` with `Hom_R(A,R)`, the finite-flat relative dualizing module. It is *not* the ordinary trace pairing.

For comparison, let `D_f` be multiplication by `f'(T)` in `A`, and let `T_{ij}=Tr_{A/R}(T^{i+j})`. The universal identity

\[
\boxed{Tr_{A/R}(g)=\tau(f'(T)g)}\tag{7}
\]

holds for every `g in A`; consequently

\[
T=K D_f,\qquad \det T=\det D_f=\operatorname{Disc}(f).
\tag{8}
\]

The identities are polynomial identities in the coefficients of a general **monic** quartic; the companion verification script checks all entries symbolically, not merely at sample specializations. Over an étale generic fibre, (7) is the familiar expression `tau(g)=Tr(g/f')`. At ramified reductions `f'` ceases to be a unit, but the residue functional stays integral and perfect. **This is the exact inverse-different cancellation** needed to avoid counting ramification of the auxiliary projection as bad reduction of the genus-three curve.

For the even quartic `f=T^4+BT^2+C`, the matrices are especially transparent:

\[
K=\begin{pmatrix}0&0&0&1\\0&0&1&0\\0&1&0&-B\\1&0&-B&0\end{pmatrix},\quad
\det T=16C(B^2-4C)^2.
\tag{9}
\]

**Important limitation:** a perfect bilinear residue pairing is not a positive Hermitian metric. Its relation to the arithmetic evaluation determinant at infinity still requires an explicit analytic/metric comparison. The identity alone does not yield a height inequality.

## 4. An exact test of the parasitic prime

The old `[X:Z]` projection with `a=25` and base fibre `x=2` has polynomial

\[
51y^4-104y^2+529.
\]

Modulo 23 this factors as `y^2(5y^2+11)`, so it ramifies at `y=0`. Its **normalized monic** discriminant has `v_23=2`. Nevertheless the full plane quartic is geometrically smooth modulo 23: on `Z=1` a Groebner basis of its equation and both partials over `F_23` is `[1]`, and at infinity the two partials are units times `X^3` and `Y^3`, with no common projective zero.

For this ramified quartic the ordinary trace pairing has determinant valuation 2 while the residue pairing of (6) has determinant 1. This is a literal example of a parasitic fibre-discriminant cost vanishing after moving to the **correct dualizing integral lattice**.

The calculation is not a test of the full normalized arithmetic curve at the prime 5 and does not imply that every auxiliary chart is suitable at every characteristic.

## 5. Complex-place control: the correct normalization and its cost

Write `u=1/a`. Dividing the plane equation by `a` gives

\[
G+(1+u)Q^2=0,\qquad 0\le u\le1/25.
\tag{10}
\]

Its limiting curve at `u=0` is the smooth quartic `G+Q^2=0`. The three projection fibres `b=0,1,2` stay separable along the positive-real ray `a>=25`; their discriminants (before monic division by `a`) are

\[
\begin{aligned}
D_0(a)&=16a^2(a-1)^2(3a+1)^2,\\
D_1(a)&=16a^2(443a^4+500a^3+250a^2+68a+3),\\
D_2(a)&=16a^2(578393a^4+849140a^3+421150a^2+72068a+273).
\end{aligned}\tag{11}
\]

All are positive on `a>=25`, and their **monic normalized** discriminants `D_b/a^6` have nonzero limits at infinity. The roots are therefore separated on a compact analytic parameter interval, and coordinate evaluation norms are uniformly comparable to fixed norms in the **normalized complex frame**.

But that normalization uses `F_a/a`, not the original integral equation `F_a`. The factor `a=5^(2m)` is nonunit at 5, and the change of residue/adjunction frame carries a genuine arithmetic transition cost of order `log a`. It cannot be discarded by claiming complex compactness. That cost is one of the places where the hyperelliptic Petri contact may reappear.

## 5A. A uniform local signed formula at ordinary nodal places

On the **plane-model** direct images in (2), the multiplication map

\[
\mu_{\mathrm{plane}}:\operatorname{Sym}^2H^0(\omega)\longrightarrow H^0(\omega^2)
\]

is the six-by-six monomial-basis identification, hence has unit determinant. Combining (5) with the already formalized complete-Pluecker identity gives, at every `q>=7`,

\[
\operatorname{ord}_q I_6(E_2\mu_{\mathrm{plane}})-
\operatorname{ord}_q I_6(E_2)=0.
\tag{12}
\]

Thus, **conditional on the earlier ordinary-node/stable-model chart identification**, subtracting the full local stable boundary leaves precisely its negative. At the four generic nodal strata the anticipated local contributions are `-w k log q`, where

\[
(w,\text{stratum})=(2,a-1),(6,3a+1),(1,2a+1),(4,5a+3)
\]

and `k` is the valuation of the indicated factor. In particular the six-node `K_4` stratum contributes `-6k log q`; **no auxiliary-fibre discriminant is inserted**. This is a stronger *local* simplification than checking a single thick-node prime, but the boundary thickness identifications are still geometric inputs and the statement has no finite/archimedean global height consequence by itself.

## 6. Why this does **not** solve the reduced-conductor problem

The new packet accomplishes a finite-place task: it removes all `q>=7` artefacts arising from the splitting or ramification of the three chosen fibres, without enlarging to 60 geometric points. It also produces one global unit minor for each of the two coefficient evaluation maps. However:

- On the plane model, multiplication `Sym^2 H^0(O(1)) -> H^0(O(2))` is a unit isomorphism everywhere over `Z[1/10]`. This packet is *insensitive* to the difference between a genuine smooth plane reduction and a six-node thick `K_4` reduction. It does not encode a `rad` or reduced-node count.
- At 5, the plane model has a nonreduced double conic and is **not** the stable model. The stable integral Hodge and bicanonical lattices give a nontrivial Petri index (expected `v_5(s)=m` for `a=5^(2m)`) that the plane monomial basis does not see. The existing `PrymDoubleConic`/`Petri_branch` local graded-algebra construction remains essential.
- The arithmetic-degree bound requires the *same* determinant section and exact transitions at all places. Replacing a trace Gram with a residue Gram cannot by itself bound the positive Hermitian quotient norm or the Hodge degree.
- In particular, the determinant identity `I_6(E_2 mu)=(det mu) I_6(E_2)` remains an exact identity, not a conductor-sensitive inequality. A separate **boundary detector** or signed arithmetic estimate must relate the 5-adic Petri contact to the reduced support of the four nodal factors.

The proposed 60-point packet was designed to make an étale-fibre selection possible at every prime. This iteration shows that this detour can be avoided for the integral algebra, **not** that the global BMY frontier has closed.

## 7. Next strict acceptance gate

**Task A (geometric formalization):** in the existing `Petri_branch_2` framework, replace the leading unit `2a+1` by the unit `a` and swap `x,y` in the projection. Construct the *actual* degree-12 Cartier inverse-image divisor over `Z[1/10]`, the monic quotient algebras, and the evaluation maps of the genuine relative dualizing and bicanonical sheaves. Prove selected maximal minors `1` and `2`, including at the nodal fibres; do not infer stable node thickness from this.

**Task B (finite-flat trace duality):** formalize the monic-quartic coefficient functional and prove `A isomorphic to Hom_R(A,R)` by determinant `1`, followed by `Tr(g)=tau(f'g)` and the discriminant identity. Test at `a=25`, old projection `x=2`, `q=23`. This should show that the previous `parasitic prime` is a trace-different artefact, not stable-conductor growth.

**Task C (first genuine arithmetic gate):** build a compatible Hermitian metric on the trace-dual/finite-flat evaluation packet, transport it to the **stable** Hodge lattice at 5 and through plane/stable transitions at bad odd primes, and compute its one **signed**, globally invariant arithmetic degree. Test whether subtracting full boundary multiplicities leaves a bound in the reduced node count. **Stop if a positive uncontrolled term proportional to nodal thickness survives.**

The decisive unknown is C. Formalizing more primitive minors without their signed global degree would not change the mathematical frontier.

## Appendix: a precise trace-versus-residue comparison

For the even quartic `f=T^4+BT^2+C`, the ordinary trace Gram matrix in the basis `(1,T,T^2,T^3)` is

\[
T=\begin{pmatrix}
4&0&-2B&0\\
0&-2B&0&2B^2-4C\\
-2B&0&2B^2-4C&0\\
0&2B^2-4C&0&-2B^3+6BC
\end{pmatrix}.
\tag{13}
\]

Let `M_{f'}` be multiplication by `f'=4T^3+2BT`. The identity `T=K M_{f'}` can be verified entry by entry using `T^4=-BT^2-C`. As `det K=1`, the entire trace defect is *exactly* the determinant of multiplication by the different element `f'`. The coefficient pairing already supplies the correct finite-flat dualizing lattice. Therefore replacing `Hom_R(A,R)` by the uncorrected trace lattice is precisely the operation that introduces the fibre discriminant. This remains valid in wild residue characteristic as an algebraic fact about monic algebras, although identifying a **stable genus-three dualizing lattice** is a different issue.

For the `q=23` example,

\[
B=-\frac{104}{51},\qquad C=\frac{529}{51},\qquad
v_{23}(C)=2,\quad v_{23}(B^2-4C)=0.
\]

Thus `v_23(det T)=2` whereas `v_23(det K)=0`. The corresponding singular *projection fibre* is not a singular **curve**; the distinction can be verified over the algebraic closure of `F_23` by the Groebner unit ideal in the affine chart and the elementary projective-infinity derivative check.

The direct-product packet `A_0 x A_1 x A_2` has the direct sum of these perfect residue pairings, so its trace-dual lattice is again globally free over `R`. The unit minors in (4) are calculated in **power bases compatible with this integral duality**; no root ordering, discriminant square root or auxiliary splitting field is used. This removes an entire source of transition bookkeeping from the old 60-point construction.

### A negative conclusion that saves further work

The primitive minor formulas (4) are constant in the parameter `a`; they remain primitive at both a smooth fibre and a thick nodal one. Consequently *their finite Fitting content cannot distinguish one node from a node of thickness k*. A reduced-conductor inequality cannot follow from those contents alone. The content is an **auxiliary-normalization tool**, not a boundary or radical detector. The next theorem must use the already existing global Petri/Horikawa section, the stable Hodge-lattice correction at 5 and the metrized determinant ledger *together*. An attractive identity between two primitive packets would add no arithmetic information.

## Reproducibility and evidence levels

- `verify_residue_packet.py` proves by exact symbolic computation all general monic-quartic residue/trace identities, the 12-by-3 and 12-by-6 selected minors, the three archimedean-fibre discriminant identities, and the `q=23` geometric-smoothness regression using a Groebner basis over `F_23`.
- The accompanying JSON is an independent SymPy receipt. This is **not** a Lean kernel proof or a verified stable arithmetic surface. The algebraic statements also have the elementary proofs supplied above.
- Repo baseline: [`Petri_branch_2`](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/PETRI_BRANCH_2_2026-10-09.txt) and [`Petri_branch`](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/PETRI_BRANCH_2026-10-09.txt). The latest checkpoint reports a focused Lean build and exhaustive kernel audit for the *previous* `Petri_branch_2` modules. No GitHub changes were made by this iteration.

**Research verdict:** A genuine simplification and a rigorous removal of the auxiliary-branch-prime nuisance, using precisely the determinant-of-cohomology/duality ideas the Parshin program developed. The arithmetic Petri-height versus **reduced** boundary inequality remains open, but its next producer is much narrower: an integral stable-model/Hermitian comparison for one degree-12 packet, not a 60-point primewise selection mechanism.
