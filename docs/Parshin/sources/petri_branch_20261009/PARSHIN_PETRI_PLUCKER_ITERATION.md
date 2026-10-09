---
title: "Parshin genus-three iteration: Petri–Plücker witnesses and four nodal projections"
subtitle: "A concrete continuation of the existing multipoint, Frey, and determinant-envelope route"
author: "Research working note"
date: "9 October 2026"
---

# Abstract and decision

**Decision.** Reuse the **integral multipoint-evaluation witness** from the Parshin/Frey program, strengthened by the **complete Plücker-minor/quotient-norm construction** and the existing Petri and Prym determinant ledgers. Do **not** start by postulating a new Vojta/abc inequality. The outstanding task is a *signed global net-witness estimate* with **reduced node support**, rather than full node thickness.

This iteration makes three specific advances:

1. It finds **four projection centres** on the quartic pencil, one for each bad-parameter factor. The obstruction to extending each projection at a finite prime is precisely one of the four factors in the proposed radical expression. All four projections are defined over the **fixed field** $L=\mathbb Q(i,\sqrt2)=\mathbb Q(\zeta_8)$.
2. It proves an exact **Petri–Plücker cancellation lemma**. For any injective bicanonical evaluation matrix $E$ and square Petri matrix $M$, the ideal of maximal minors satisfies $I_6(EM)=\det(M)I_6(E)$, while the corresponding Hermitian exterior norms satisfy the same multiplicativity. Using the **whole minor vector** avoids choosing incompatible optimal minors separately at different places.
3. It verifies a complete **local $5$-adic diagnostic**: a six-point bicanonical evaluation determinant is $-576w_0$, a $5$-adic unit, whereas its canonical-quadratic composite is $-576sw_0$. A three-point canonical evaluation also has determinant $2$, and an adapted degree-four projection is unramified at the three chosen points. Thus the smooth-hyperelliptic Petri index is isolated without creating a spurious local evaluation cost.

The results in points 1--3 are elementary algebraic propositions with proofs below and an independently executable SymPy regression. **They are not claimed to be new Lean-certified theorems, a globally glued arithmetic model, or a proof of the desired height bound.** The final conductor-sensitive estimate remains the single decisive open gate.

**Repository basis:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification`, inspected through commit `c717ea8b50d70b2545983882bba040799afd9620` (9 October 2026). The exact prior ingredients are `Multipoint.lean`, `Evaluation.lean`, `FreyAdaptive.lean`, `Envelope/`, `PrymAdelicPacket/`, `PrymCorrelatedPacket/`, and `PrymDoubleConic/`.

# 1. Fix the arithmetic objects and signs

Let $f:\mathcal C\to\operatorname{Spec}O_K$ be a stable semistable genus-three model with nonhyperelliptic generic fibre, and put

$$
E=f_*\omega_f,\quad G=f_*\omega_f^{\otimes2},\quad
\mu:\operatorname{Sym}^2 E\longrightarrow G.
$$

The bundles $E,G$ have ranks $3,6$. Write $h_v=\operatorname{length}_{O_{K,v}}\operatorname{coker}\mu-2\delta_{1,v}^{\rm thick}$. By de Jong, Proposition 9.6, $h_v$ is precisely the multiplicity of the hyperelliptic divisor (with the usual stack and stable-boundary conventions). Set

$$
H_{\rm fin}=\frac1{[K:\mathbb Q]}\sum_{v\nmid\infty}h_v\log Nv,
\qquad
D_j=\frac1{[K:\mathbb Q]}\sum_{v\nmid\infty}\delta_{j,v}^{\rm thick}\log Nv.
$$

Define the **reduced** stable-node support $R(C)$ by counting each geometric *stable-model node once*, without its smoothing thickness. This is different from $D_0+D_1$: a stable local equation $xy=\varpi^m$ contributes $m$ to thickness but one to reduced support. The node count of a *regular desingularization* (which may contain inserted chains) must not silently replace the stable-model node count.

For the primitive weight-18 Siegel modular section $\chi'_{18}$, define

$$
S_\chi(C)=\frac1{[K:\mathbb Q]}\sum_{\sigma:K\hookrightarrow\mathbb C}
\log\|\chi'_{18}(C_\sigma)\|_{\rm Hdg}.
$$

De Jong's integral identities (Propositions 9.2, 9.3 and 9.6) give the **known** ledger

$$
18h_F=2H_{\rm fin}+2D_0+6D_1-S_\chi,
\qquad
\boxed{H_{\rm fin}=9h_F-D_0-3D_1+\tfrac12 S_\chi.}\tag{1}
$$

Because the Petersson norm of a fixed holomorphic Siegel **cusp form** is bounded above on the relevant modular quotient, $S_\chi\le C_\chi$ in the compatible normalization. This is an **upper**, not a lower, norm bound. It would be false to demand a positive uniform lower norm bound near smooth hyperelliptic curves.

The existing genus-three multipoint theorem gives, for any *globally legal* three-point evaluation witness $\mathcal W$,

$$
\boxed{h_F(C)\le \mathcal E(\mathcal W)-\tfrac32\log\pi,}\tag{2}
$$

where

$$
\mathcal E(\mathcal W)
=\sum_{j=1}^3 D_j^{\rm deriv}-I(\mathbf P)+R_\infty
$$

includes finite differential orders, the **negative** integral evaluation-cokernel length and the analytic inverse-disc-radius budget. Combining (1)--(2) yields an actual *conditional-on-the-existing-geometric-interfaces* inequality

$$
\boxed{H_{\rm fin}\le9\mathcal E(\mathcal W)-D_0-3D_1+C_0.}\tag{3}
$$

Here $C_0=C_\chi/2-(27/2)\log\pi$ in a fully matched metric convention; we use $C_0$ to avoid pretending the remaining Hodge/Petersson normalizations have been identified in Lean.

**Precisely sufficient missing theorem.** For every $C$ (or for the chosen test family), produce one globally legal witness such that

$$
9\mathcal E(\mathcal W)-D_0-3D_1
\le A R(C)+B\delta_\infty(C)+C d(K)+D,
\quad d(K)=\frac{\log|D_K|}{[K:\mathbb Q]}.
\tag{4}
$$

If the desired right-hand side uses signed $\delta_\infty$, that sign must be retained in (4); replacing it by $|\delta_\infty|$ changes the result. Equation (4) is **unproved**, and is not made true by defining $\mathcal E$ to be the desired bound. This is the numerical objective of this iteration.

# 2. Exact four-projection algebra for the user's family

Put $a=5^N$ and

$$
Q=XZ-Y^2,\quad F=X^4+Y^4+Z^4,\quad
\mathcal F_a=(a+1)Q^2+aF.
\tag{5}
$$

Since $t=a/(a+1)$, its generic zero locus is exactly $Q^2+tF=0$.

**Proposition 2.1 (four rational/algebraic nodal centres).** In $L=\mathbb Q(i,\sqrt2)$, the following identities hold:

| Label | Centre $P_j$ | $\mathcal F_a(P_j)$ | Critical $a$ | Critical $t$ | Local Hessian determinant |
|:--|:--|:--|--:|--:|:--|
| A | $[i:0:1]$ | $a-1$ | $1$ | $1/2$ | $64i$ |
| B | $[1:0:1]$ | $3a+1$ | $-1/3$ | $-1/2$ | $64/9$ |
| C | $[0:1:0]$ | $2a+1$ | $-1/2$ | $-1$ | $-1$ |
| D | $[-1:\sqrt2:1]$ | $3(5a+3)$ | $-3/5$ | $-3/2$ | $384/25$ |

The Hessians are calculated in $Z=1$ for A, B, D and in $Y=1$ for C. At each listed parameter the three homogeneous first derivatives vanish at the centre, and the displayed Hessian is nonzero: each is an **ordinary double point in characteristic zero**. These assertions have been checked by exact symbolic substitution and differentiation, not inferred from a list of numerical singular parameters.

*Proof.* Substitution in (5) gives the displayed affine-linear factors. Direct differentiation gives $\nabla\mathcal F_a(P_j)=0$ at its listed root. The explicit Hessian determinants are as in the last column; all are nonzero. $\square$

The four linear forms

$$
\ell_A=a-1,\quad\ell_B=3a+1,\quad
\ell_C=2a+1,\quad\ell_D=5a+3
$$

have absolute pairwise resultants

$$
(4,3,8,1,4,1).
\tag{6}
$$

Hence for every residue characteristic $q\ge7$, **at most one** of the four projection centres lies on the reduced plane quartic $\mathcal F_a\bmod q$. At $q=5$, since $a\equiv0$, all four centres are off the special conic $Q=0$; their values $Q(P_j)$ are $i,1,-1,-3$, respectively, all units at primes above 5.

For $a=5^N$ with $N\ge1$, none of the four centres lies on the **generic** quartic. Projection from each point therefore gives a finite morphism of degree four

$$
\pi_j:C_a\longrightarrow\mathbb P^1_L.
\tag{7}
$$

For example, $\pi_B=[Y:X-Z]$. On the special hyperelliptic conic parametrized by $(X,Y,Z)=(x^2,x,1)$ this is

$$
\pi_B(x)=\frac{x}{x^2-1}.
\tag{8}
$$

It has degree two on the conic and hence degree four on its double cover. At $x=0$ the derivative is $-1$; at $x=\pm1$ the derivative of the inverse affine coordinate $(x^2-1)/x$ is $2$. All three are $5$-adic units.

**Geometric interpretation.** These four projections are *adapted to the actual boundary strata*: the failure of a projection to extend from its original centre occurs precisely on its assigned nodal factor. This is the same design principle as the earlier **Frey four-model intersection**, now applied to the double-conic family. It is not yet a theorem that the resulting evaluation costs are conductor-bounded: branch-fibre discriminants and integral frame transitions also contribute.

# 3. Exact Petri–Plücker cancellation

**Proposition 3.1 (maximal-minor content).** Let $R$ be a DVR, let $P,G$ be free rank-$r$ modules, and $T$ a free rank-$m$ module ($m\ge r$). Suppose $M:P\to G$ is generically invertible and $E:G\to T$ has generic rank $r$. Denote by $I_r(E)$ the ideal generated by all $r\times r$ row-maximal minors of $E$. Then

$$
\boxed{I_r(E\circ M)=\det(M)I_r(E),}\qquad
\boxed{v(I_r(EM))-v(I_r(E))=\ell_R(\operatorname{coker}M).}
\tag{9}
$$

*Proof.* In integral bases, for each subset $J$ of $r$ rows, $(EM)_J=E_JM$. Thus $\det((EM)_J)=\det(E_J)\det(M)$, so their generated ideals differ by exactly the principal factor $(\det M)$. The generic-rank hypothesis makes $I_r(E)$ nonzero. Smith normal form gives $v(\det M)=\ell_R(\operatorname{coker}M)$. $\square$

This holds for **all** minors, not just a particular favorable one. It globalizes over a Dedekind base as a statement about the Fitting ideals/Plücker section in compatible determinant lines.

**Proposition 3.2 (matching Hermitian identity).** Equip the generic fibres of $P,G,T$ with Hermitian metrics and their exterior-power norms. Then the single global Plücker vector satisfies

$$
\bigwedge^r(EM)=(\bigwedge^r E)\circ\det M,
\qquad
\boxed{\|\bigwedge^r(EM)\|=\|\det M\|\,\|\bigwedge^r E\|.}
\tag{10}
$$

When orthonormal bases are chosen in $T$, Cauchy--Binet expresses $\|\bigwedge^r E\|^2$ as $\sum_J|\det(E_J)|^2$. Thus the exact finite-place *minimum of minor orders* and the archimedean *sum of squared minors* are coordinated by one vector, as in the repo's `DeterminantEnvelope` results.

**Critical sign warning.** Equation (10) does **not** bound the ratio merely from separate upper bounds on its numerator and denominator. The denominator Plücker norm may be arbitrarily small. The research must bound the *correlated quotient* (or certify a primitive denominator), exactly as in the earlier Prym kernel-degree obstruction. The identity alone is not a new height theorem.

# 4. A fully explicit diagnostic at the smooth hyperelliptic prime 5

For even $N$, choose $s\in\mathbb Q_5$ with

$$
s^2=-\frac{5^N}{1+5^N},\qquad v_5(s)=N/2.
$$

Existence follows because $-1$ is a square modulo 5 and $1+5^N$ is a $5$-adic square. The weighted family takes the form

$$
XZ-Y^2=sW,\qquad W^2=X^4+Y^4+Z^4.
\tag{11}
$$

The special fibre $s=0$ is the smooth hyperelliptic genus-three curve

$$
X=x^2,\quad Y=x,\quad Z=1,\quad
w^2=x^8+x^4+1,
$$

with binary-octic discriminant $2^{16}3^4$, a $5$-adic unit. Weighted adjunction and relative cohomology/base change are still the geometric identification required to regard the following graded pieces as the actual Hodge lattices.

Use canonical basis $(Z,Y,X)$ and bicanonical basis

$$
(Z^2,YZ,Y^2,XY,X^2,W).
$$

For the ordered quadratic source basis $(Z^2,YZ,Y^2,XY,X^2,XZ)$, the multiplication matrix is the identity except for $XZ=Y^2+sW$; hence

$$
\boxed{\det\mu=s,\qquad\operatorname{coker}\mu\simeq R/(s).}
\tag{12}
$$

Over the unramified quadratic extension of $\mathbb Q_5$ containing $\sqrt3$, choose six special-fibre points: the five points with $x=0,1,2,3,4$ and arbitrary nonzero values $w_i$ satisfying the curve equation, and the hyperelliptic conjugate $(x,w)=(0,-w_0)$, with $w_0=1$. All points are distinct and lift uniquely to $5$-adic sections by the implicit-function/Hensel theorem.

The bicanonical evaluation matrix is

$$
E_2=\begin{pmatrix}
1&0&0&0&0&w_0\\
1&1&1&1&1&w_1\\
1&2&4&8&16&w_2\\
1&3&9&27&81&w_3\\
1&4&16&64&256&w_4\\
1&0&0&0&0&-w_0
\end{pmatrix}.
$$

Subtracting its first row from its last gives

$$
\boxed{\det E_2=-2w_0\prod_{0\le i<j\le4}(j-i)=-576w_0.}
\tag{13}
$$

Since $-576\equiv4\pmod5$, $\det E_2$ is a unit. Therefore

$$
\boxed{\det(E_2\mu)=-576sw_0,\qquad
v_5(\det(E_2\mu))-v_5(\det E_2)=N/2.}
\tag{14}
$$

For the three canonical points $x=0,1,-1$, the evaluation matrix in the basis $(Z,Y,X)$ is $(1,x,x^2)$ and has determinant **2**, also a $5$-adic unit. Together with (8), their projection derivatives are units in the appropriate affine coordinate. This is a direct local regression for the old three-point witness: its finite $5$-adic derivative/index terms can vanish even though the Petri determinant has order $N/2$.

**Interpretation.** Large Petri contact at a smooth prime is *not* an inevitable large local evaluation cost. If the chosen witness is locally good there, its required global cost must appear elsewhere through the same determinant's remaining finite places, integral transitions, auxiliary fields or archimedean norms. Locating those costs is the quantitative task.

For odd $N$, a ramified quadratic extension is generally needed to adjoin $s$, and normalization by its ramification index recovers $N/2$ as a rational local length. The global arithmetic field cost must not be suppressed.

# 5. Remove auxiliary point extensions with unsplit fibres

The six explicit points certify a local unit, but choosing them **globally** can create uncontrolled auxiliary splitting fields. We should instead use an idea already present in the full-minor and finite-cohomology packages.

Let $\pi_j$ be any of the four degree-four projections (7). Choose **three distinct unramified $L$-rational base values** $b_1,b_2,b_3\in\mathbb P^1(L)$ and take the *whole* degree-twelve divisor

$$
D_j=\pi_j^{-1}(b_1+b_2+b_3).
$$

Over the smooth generic fibre, $D_j$ consists of 12 distinct geometric points, but the divisor and its evaluation modules are defined over $L$ without splitting those points. Because

$$
\deg\omega=4<12,\qquad\deg\omega^2=8<12,
$$

the evaluation maps

$$
E\longrightarrow H^0(D_j,\omega|_{D_j}),\qquad
G\longrightarrow H^0(D_j,\omega^2|_{D_j})
\tag{15}
$$

are **injective on the generic fibre**: a nonzero differential (respectively quadratic differential) cannot vanish at 12 distinct points. Their target ranks are 12, and the complete $3$-minors / $6$-minors can be retained simultaneously.

**Proposition 5.1 (three explicitly good fibres for $\pi_B$ at 5).** We can make the preceding local construction completely explicit: choose

$$
b_1=0,\qquad b_2=\infty,\qquad b_3=\sqrt2\in L=\mathbb Q(i,\sqrt2).
$$

On the special conic $\pi_B(x)=x/(x^2-1)$. The fibres above $0$ and $\infty$ have, respectively, $x=0,\infty$ and $x=1,-1$. For a finite value $c$, the remaining inverse equation is $c x^2-x-c=0$; the branch-point test is

$$
\operatorname{Res}_x(x^8+x^4+1,\,c x^2-x-c)
=(c^2+1)^2(3c^2+1)^2,
\qquad \operatorname{disc}_x(c x^2-x-c)=1+4c^2.
\tag{17a}
$$

At $c=\sqrt2$ these evaluate to $441$ and $9$, both units modulo 5. In characteristic 5 the two inverse roots are $x=\sqrt2,2\sqrt2$; their hyperelliptic right-hand sides are $1$ modulo 5. At $x=0,\infty$ it is also $1$, and at $x=\pm1$ it is $3$. All six distinct base-$x$ values therefore lift to **twelve distinct unramified points over the residue field $\mathbb F_{25}$** (each has two hyperelliptic sheets). Since $L$ has residue field $\mathbb F_{25}$ at 5, these are three actual unramified $L$-rational *base-value fibres*, without adjoining new global point fields.

As an explicit six-row minor of the degree-twelve bicanonical packet, choose one sheet at $x=0,1,-1,\sqrt2,2\sqrt2$ and the opposite sheet at $x=0$. The Vandermonde calculation now gives

$$
\det E_{2,\mathrm{selected}}=-2w_0
\prod_{u<v}(x_v-x_u)=-112\sqrt2\,w_0,
\tag{17b}
$$

which is a $5$-adic unit. This verifies the *primitive bicanonical packet* over the same local field as the four projections. The rank-three canonical packet is primitive as well, since twelve distinct points exceed $\deg\omega=4$. Therefore at 5 its full Plücker content satisfies

$$
v_5(I_6(\mathsf E_2))=v_5(I_3(\mathsf E_1))=0,\qquad
v_5(I_6(\mathsf E_2\mu))=N/2
\tag{17c}
$$

for even $N$, under the stated integral canonical-ring identification. **This completes the local-primitivity part of G3, but not the construction of these fibre packets as finite flat divisors at every prime.**

The open problem is **integrality across the bad primes**: extending $D_j$ as a finite flat divisor, constructing the evaluation targets and their determinant metrics, and charging ramification of the auxiliary fibres. A fixed finite pool of $b$ values may introduce additional branch-resultant primes. Those costs must cancel in the joint packet or be controlled; they cannot be declared part of the stable conductor by fiat.

We propose to stack the four evaluation maps in one operator

$$
\mathsf E_k:H^0(C,\omega^k)\longrightarrow
\bigoplus_{j=A,B,C,D}H^0(D_j,\omega^k|_{D_j}),\qquad k=1,2.
\tag{16}
$$

The target generically has rank 48. **Mixed maximal minors across different projections must be retained.** Restricting to four separate minor families can lose the very redundancy benefit proved in `DeterminantEnvelope` (see its mixed-column counterexample). The full Plücker vectors $\bigwedge^3\mathsf E_1$ and $\bigwedge^6\mathsf E_2$ are one globally defined object per degree, not local choices of different bases.

# 6. The quantitative next theorem: a reduced-cost *net* witness

In the earlier Parshin approach we proved, under explicit geometric/analytic input, $h_F\le\mathcal E-\frac32\log\pi$. The new packets offer a way to *construct* and estimate $\mathcal E$, not an automatic replacement for it.

For the double-conic test, put

$$
R(a)=2\log\operatorname{rad}_{\{2,3,5\}}(a-1)
+6\log\operatorname{rad}_{\{2,3,5\}}(3a+1)
+\log\operatorname{rad}_{\{2,3,5\}}(2a+1)
+4\log\operatorname{rad}_{\{2,3,5\}}(5a+3).
\tag{17}
$$

This is an *arithmetic radical proxy* until the global stable node count, residue splitting, small primes, and normalization are proved. The factor weights in (17) come from the singular-fibre census; no factor weight is to be replaced by smoothing thickness.

**Next proposed statement (OPEN).** Construct the four-cover unsplit evaluation packet and show, for $a=5^{2m}$ and a uniformly controlled semistable ground field,

$$
\boxed{
9\mathcal E_{\rm packet}(C_a)-D_0(C_a)-3D_1(C_a)
\le A R(a)+B\delta_\infty(C_a)+C\,d(K)+D
}
\tag{18}
$$

with constants independent of $m$. Here $\mathcal E_{\rm packet}$ must be an **actually defined** adelic witness whose analytic part arises from the row/Plücker norm estimates, whose finite part uses genuine integral models and Fitting ideals, and whose field extensions are charged. Equation (18) would imply the desired finite hyperelliptic height bound via (3), after identifying $R(a)$ with reduced nodal support.

**Why this is genuinely difficult.** At primes with $q\mid\ell_j(a)$, the $j$-th projection centre hits a node, but the other three centres remain outside the special fibre. That supplies *redundancy*, not a bound: ramified fibres, bad integral differential frames, and mixed-minor transitions can still grow with $v_q(\ell_j(a))$. To obtain reduced support rather than thickness, a proposed local saving must prove that the **correlated signed contribution**, after subtracting $D_0+3D_1$, is bounded independently of $v_q(\ell_j(a))$, apart from one $O(\log q)$ charge. This is the rigorous point at which the earlier four-model intersection and graph/metric arguments must be extended.

A superficially appealing proof is invalid: one cannot minimize different evaluation minors at different primes and embeddings and then invoke the product formula as though they were a single determinant. Similarly, Cauchy--Binet bounds from above on both $\|\bigwedge^6(\mathsf E_2\mu)\|$ and $\|\bigwedge^6\mathsf E_2\|$ do **not** bound their quotient. We require a joint comparison, or an independent denominator lower bound.

# 7. Stop rules and the shortest next computation

| Gate | Concrete output | Current status |
|:--|:--|:--|
| G0 | Four centre identities, Hessians, pairwise resultants | **Proved by exact algebra; script included** |
| G1 | Petri order and six-/three-point evaluation-unit regressions at 5 | **Exact matrices proved; relative canonical-ring identification still to be supplied** |
| G2 | Finite DVR maximal-minor factorization and Hermitian wedge identity | **General algebraic proof above; analogous Lean mechanisms already in `Envelope`** |
| G3 | Fixed-field unsplit 12-point fibre divisors and integral stacked evaluation maps | **Three explicit $\pi_B$ fibres primitive at 5; global integral construction still OPEN** |
| G4 | Explicit finite-place formula for the *net* witness at every $q\ge7$ | **OPEN: thickness cancellation, auxiliary branch primes, mixed minors** |
| G5 | Single global archimedean/finite comparison with no independent local minimizers | **OPEN: inherited L2 methods, new adapter required** |
| G6 | Bound (18) and actual stable reduced-node identification | **OPEN; equivalent to the required new quantitative breakthrough in this approach** |

**Next one-iteration task.** Extend the now explicit $\pi_B$ fibres $b=0,\infty,\sqrt2$ as actual finite flat divisors over the relevant arithmetic model and construct their $3$- and $6$-minor ideals. The local primitivity regression at $5$ is already checked. Next compute their reductions at: (i) a prime dividing $3a+1$, where the projection centre meets an ordinary node; and (ii) a prime dividing $a-1$, where that centre remains good. Determine whether the *signed* net cost retains an unwanted term linear in the node thickness before expanding to all four covers.

**Falsification criterion.** If at a node of thickness $m$ the best *global* packet retains a positive uncancelled term $c m\log q$ after the stable boundary subtraction, the proposed reduced-conductor mechanism fails in its current form. Record such a failure as an actual obstruction; do not replace it by a conditional height consumer with the desired estimate supplied as a premise.

# 8. Verification and references

Run:

```bash
python verify_petri_plucker.py
```

The included script checks (i) all four centres and ordinary-node Hessians; (ii) the six pairwise linear resultants; (iii) the octic discriminant; (iv) the $3\times3$ and $6\times6$ evaluation determinants and the Petri composite; (v) the adapted projection derivatives and the explicit three-fibre branch resultant at 5; and (vi) all maximal-minor multiplication identities in an illustrative $8\times6$ example. It is **not** a stable-model, Lean, or global arithmetic-height certificate.

**Existing repository mechanisms:**

- [`Multipoint` and Frey refinements](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/README.md) (evaluation determinant, finite cokernel, $L^2$ row bounds and four-model intersection).
- [`DeterminantEnvelope`](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/DETERMINANT_ENVELOPE.md) (complete minors, Cauchy--Binet, quotient norms and mixed-column warning).
- [`PrymAdelicPacket`](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/PRYM_ADELIC_PACKET.md), [`PrymCorrelatedPacket`](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/PRYM_CORRELATED_PACKET.md) (one common global section and full remainder bookkeeping).
- [`PrymDoubleConic`](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/PRYM_DOUBLE_CONIC.md) (the earlier closely related smooth-hyperelliptic local Petri regression; it used full thickness, not reduced radicals).
- [`PrymKernelObstructions`](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/PRYM_KERNEL_BLOCKERS.md) (why local quotient-norm gains alone do not imply a global degree upper bound).

**Published input:** R. de Jong, *On the height of Gross--Schoen cycles in genus three*, *Research in Number Theory* **4** (2018), article 38, especially Propositions 9.2, 9.3 and 9.6, <https://doi.org/10.1007/s40993-018-0131-0>.

---

**Iteration verdict.** We now have a *specific*, previously developed route with a new four-projection construction and a clean local Petri–Plücker test. The missing global estimate is still substantial. The proper next move is to build the unsplit evaluation packet for one projection and test its **signed** local defect at a thick node, not to produce another collection of unrelated quartics or declare the height inequality a consequence of conjectures outside the project.
