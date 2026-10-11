---
title: "Parshin--Petri iteration: fixed-prime excess is logarithmic, and the exterior-power gate"
author: "Research checkpoint (not a Lean proof)"
date: "9 October 2026"
geometry: margin=0.83in
fontsize: 10.5pt
colorlinks: true
linkcolor: blue
---

# Executive result

**Original target.** For semistable nonhyperelliptic genus-three curves, control the hyperelliptic-divisor height by *reduced* nodal support, the archimedean Faltings delta term, and the normalized field discriminant. In the explicit double-conic family, an independent target is the unconditional lower bound $R_N\ge cN$ for the weighted radical of four linear expressions in $5^N$.

The active GitHub branch `codex/parshin-ramification` was inspected through `6024ed70e7acb42` (10 October 2026 UTC). Recent Lean milestones include `CompactPlucker`, `CorrelatedWedge`, `PicardCanonicalPetri`, and `PicardDelignePetri`. The latter remains a conditional arithmetic degree comparison: actual stable geometry, genuine metrics, and arithmetic degree producers have not been instantiated. No new repository changes or Lean kernel build are claimed in this note.

**New unconditional arithmetic theorem** (using the published theorem of Yu on $p$-adic linear forms). Define $x=5^N$, $N\ge1$, and

$$
L_1=x-1,\quad L_2=3x+1,\quad L_3=2x+1,\quad L_4=5x+3,
\qquad(w_1,w_2,w_3,w_4)=(2,6,1,4).
$$

For $S=\{2,3,5\}$ put

$$
R_N=\sum_{i=1}^4w_i\sum_{q\notin S,\ q\mid L_i}\log q,
\qquad
E_N=\sum_{i=1}^4w_i\sum_{q\notin S,\ q\mid L_i}(v_q(L_i)-1)\log q.
$$

Then there exists an absolute constant $C>0$ such that

$$
\boxed{\left|R_N+E_N-13N\log5\right|\le C\log(N+2)\quad\text{for every }N\ge1.}\tag{A}
$$

In particular the *entire fixed exceptional-prime contribution* is negligible on the $N$-scale. This result was not among the theorems established in the `CompactPlucker.RadicalExcess` checkpoint, which only formalized an exact decomposition and explicitly listed exceptional prime growth as unbounded work.

**No global radical lower bound is claimed.** Equation (A) shows that the missing theorem is entirely a bound on repeated prime powers at the *moving* primes $q\ge7$.

# 1. Pairwise separation outside the exceptional set

Write $L_i(X)=a_iX+b_i$ with $(a_i,b_i)=(1,-1),(3,1),(2,1),(5,3)$. The six constants $a_jb_i-a_ib_j$, in lexicographic pair order, are

$$
\boxed{-4,-3,-8,-1,-4,-1.}\tag{1}
$$

They are the signed resultants of the linear factors. If a prime $q\ge7$ divides both $L_i(x)$ and $L_j(x)$, it divides $a_jL_i(x)-a_iL_j(x)=a_jb_i-a_ib_j$, contradicting (1). Hence each $q\ge7$ appears in at most one factor. Also $5$ divides none of the four factors.

Consequently the ordinary sum of logarithmic sizes decomposes **exactly**:

$$
\sum_{i=1}^4w_i\log L_i(5^N)=R_N+E_N+S_N,\qquad
S_N=\sum_{i=1}^4w_i\sum_{p\in S}v_p(L_i(5^N))\log p.\tag{2}
$$

The size on the left is

$$
13N\log5+6\log3+\log2+4\log5+O(5^{-N}),\tag{3}
$$

since $\sum_iw_i=13$ and the coefficients of $5^N$ are $1,3,2,5$. The implied constant is absolute and elementary. The remaining task is to bound $S_N$.

# 2. The exceptional-prime contribution is $O(\log N)$

For an integer $m>0$ let $v_p(m)$ be its usual $p$-adic valuation. Direct parity and residue checks give $v_5(L_i)=0$ for all $i$, $v_2(L_3)=0$, $v_3(L_2)=v_3(L_4)=0$. The *exact* exceptional contribution is

$$
\begin{split}
S_N={}&\bigl[2(2+v_2(N))+6v_2(3\cdot5^N+1)+4v_2(5^{N+1}+3)\bigr]\log2\\
&+\bigl[2\mathbf1_{2\mid N}(1+v_3(N))+v_3(2\cdot5^N+1)\bigr]\log3.
\end{split}\tag{4}
$$

The elementary lifting-the-exponent identities are

$$
v_2(5^N-1)=2+v_2(N),\qquad
v_3(5^N-1)=\begin{cases}0,&N\text{ odd},\\1+v_3(N),&N\text{ even}.
\end{cases}\tag{5}
$$

Three residual valuations must be controlled uniformly:

$$
\begin{split}
v_2(3\cdot5^N+1)&=v_2((-3)5^N-1),\\
v_2(5^{N+1}+3)&=v_2((-1/3)5^{N+1}-1),\\
v_3(2\cdot5^N+1)&=v_3((-2)5^N-1).
\end{split}\tag{6}
$$

In every case the fixed bases $5$ and $-3$, $-1/3$, or $-2$ are units in the indicated $p$-adic field, and the expression inside $v_p$ is nonzero for all positive $N$. Yu's quantitative theorem on $p$-adic logarithmic forms bounds, for *fixed* algebraic $p$-adic units $\alpha_1,\alpha_2$ and nonzero $\alpha_1^n\alpha_2-1$,

$$
v_p(\alpha_1^n\alpha_2-1)\le C_{p,\alpha_1,\alpha_2}\log(n+2).\tag{7}
$$

One may apply Theorem 1 of K. Yu, *p-adic logarithmic forms and group varieties II*, Acta Arithmetica 89 (1999), to $(\alpha_1,\alpha_2)=(5,-3),(5,-1/3),(5,-2)$ at $p=2,2,3$ respectively. For $p=2$, one may use the theorem's rational corollary, or work over the fixed unramified quadratic extension containing $\zeta_3$; the normalized valuations of rational integers are unchanged. The constants are effective in principle, but their numerical size is irrelevant here. Equation (7), (5) and (4) give

$$
\boxed{S_N=O(\log(N+2)).}\tag{8}
$$

Equations (2), (3), (8) prove **(A)**. **Crucially**, (7) is used only at the two *fixed* primes 2 and 3. Its constants do not remain uniform when $p$ varies with $N$.

# 3. The exact remaining arithmetic obstruction

For every $c\in(0,13\log5)$, equation (A) makes the following conditions equivalent up to $O(\log(N+2))$:

$$
R_N\ge cN-O(\log(N+2))
\quad\Longleftrightarrow\quad
E_N\le (13\log5-c)N+O(\log(N+2)).\tag{9}
$$

Thus a positive linear weighted radical bound follows from *any* uniform saving $E_N\le(13\log5-\eta)N+O(\log N)$ with $\eta>0$. Such a saving is not known or proved here. Every high-power event has the explicit local description

$$
q^k\mid L_i(5^N)\quad\Longleftrightarrow\quad
5^N\equiv -b_i a_i^{-1}\pmod{q^k},\qquad(q\ge7).\tag{10}
$$

For a *fixed* $q$, these are $q$-adic progressions in $N$ and p-adic logarithms bound their depth. The unresolved feature is **uniform control over many moving $q$**. This is an arithmetic-transversality issue, not a defect of the finite-flat evaluation algebra.

There is a small unconditional lower bound: by Bang--Zsigmondy's primitive-prime-divisor theorem, for each $N\ge3$ there is a prime $q\notin S$ dividing $5^N-1$ with multiplicative order $\operatorname{ord}_q(5)=N$. Then $q\equiv1\pmod N$, whence

$$
R_N\ge2\log(N+1).\tag{11}
$$

It is far weaker than $cN$ but provides an all-$N$ baseline independent of the unknown repeated-prime excess.

# 4. A precise exterior-power no-go statement

Let $E:W\to V$ be an injection of $6$-dimensional (or target $\ge6$-dimensional) Hermitian vector spaces, and let $\mu:U\to W$ be a $6\times6$ map. With top exterior powers and compatible norms,

$$
\bigwedge^6(E\mu)=(\det\mu)\bigwedge^6E,
\qquad
\boxed{\frac{\|\operatorname{Pl}(E\mu)\|}{\|\operatorname{Pl}(E)\|}=|\det\mu|}\tag{12}
$$

in orthonormal frames, provided $E$ has full column rank. This is exactly the mechanism formalized in the earlier Plücker modules; it does not generate a new inequality. For a smooth hyperelliptic degeneration whose *intrinsic stable Petri determinant* is $s$ times a unit, the quotient necessarily vanishes to first order in $|s|$ even when $E$ remains uniformly noncollapsing. For an elliptic-tail Petri local model with determinant $s^2$, it vanishes to second order. The same statement holds for integral maximal-minor ideals over a DVR when $E$ has unit maximal-minor content.

The previously proved **positive** compact-family limit of $\|\operatorname{Pl}(E_2)\|/\|\operatorname{Pl}(E_1)\|^4$ concerns a coordinate packet in a specific *smooth* complex limiting regime; it cannot be promoted to a universal lower bound on the *Petri-composed* quotient (12). The stable-packet transition at 5 from the previous round is exactly the missing factor $s$.

**Decision:** Do not spend another round proving exterior-power identities or compact noncollapse for one more family. The raw linear-algebra gate is saturated. The arithmetic-transversality gate (9)--(10), or a genuinely independent global metrized-degree inequality, must now supply an asymmetric estimate.

\newpage

# 5. Exact numerical regression and caveats

The attached exact factorization script verifies resultants, disjoint supports outside $S$, valuations (5), the exact decomposition (2), and the following samples:

| $N$ | $R_N$ | $S_N$ | $E_N$ | nonexceptional repeated factor |
|---:|---:|---:|---:|:---|
| 3 | 55.719 | 20.794 | 0 | none |
| 6 | 110.199 | 29.060 | 0 | none |
| 7 | 131.603 | 20.794 | 7.784 | $7^2\mid 5^8+3$ |
| 9 | 177.074 | 24.953 | 0 | none |
| 12 | 237.121 | 27.674 | 0 | none |
| 14 | 276.833 | 26.863 | 2.944 | $19^2\mid2\cdot5^{14}+1$ |
| 15 | 306.769 | 20.794 | 0 | none |
| 18 | 353.529 | 36.802 | 0 | none |
| 20 | 406.700 | 25.477 | 0 | none |

*The table is illustrative. Yu's theorem, rather than numerical factoring, supplies the uniform bound (8). The arithmetic geometric height inequality is not proved. No new Lean build or repository commit was performed.*

# Next single acceptance gate

**Formalize and prove the fixed-$S$ explicit formula (4) and the six resultant identities in Lean**, using the existing `CompactPlucker.RadicalExcess`. Use Yu's theorem as a correctly cited external arithmetic theorem; do not smuggle $O(\log N)$ into a supplied assumption and call it a proved Lean estimate. Separately attempt a *uniform moving-prime excess saving* (9) through Frey/Parshin coverings, or prove a conductor-sensitive metrized-degree estimate with an explicit one-sided analytic inequality. Failure of either gate should be stated as a mathematical obstruction, not repaired by another formalized identity.

# References

1. K. Yu, *p-adic logarithmic forms and group varieties II*, Acta Arithmetica 89 (1999), Theorem 1. https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/en/publishing-house/journals-and-series/acta-arithmetica/all/89/4/110761/p-adic-logarithmic-forms-and-group-varieties-ii
2. K. Yu, *Linear forms in p-adic logarithms III*, Compositio Math. 91 (1994), pp. 241--276. https://www.numdam.org/article/CM_1994__91_3_241_0.pdf
3. Bang--Zsigmondy theorem on primitive divisors of $a^n-b^n$ (classical).
4. Repository `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification`, head `6024ed70e7acb42`, modules `CompactPlucker`, `CorrelatedWedge`, `Petri_branch`, `PicardDelignePetri`.
