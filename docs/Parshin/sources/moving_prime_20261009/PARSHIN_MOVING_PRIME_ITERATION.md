# Moving-prime radical bound from Stewart--Yu: research iteration

**Date:** 9 October 2026 (America/New_York). **Repository:** [arithmetic-cohomology](https://github.com/ChangweiZhou/arithmetic-cohomology), branch `codex/parshin-ramification` at `28fedc6`; `main` at `f1df985`.

**Target:** the original four-sequence reduced-node/radical problem, *not* the easier thickness-weighted BMY diagnostic. **Status:** unconditional paper-level number-theoretic theorems deduced from a published result; no claim of an end-to-end Lean proof, a linear-in-`N` bound, or a general genus-three height inequality.

## 1. Updated GitHub proof boundary

Commit `28fedc6` formalizes the local `StablePacketBridge` produced in the preceding round. The checked identities include the degree-twelve packet's determinant `s^6`, a corresponding bilinear Gram determinant `s^12`, plane quadratic content `(s)` when stable evaluation is primitive, and a characteristic-five separability certificate. Its validation report lists **3,152 focused Lake jobs, 32 kernel-checked declarations, no forbidden escapes**, and standard axioms only. It explicitly does **not** construct the actual stable quotient algebra, stable Hodge sheaf, Arakelov metrics, or a global conductor bound. The `main` branch remains unmerged. This is a valid, useful local certificate but not the requested global estimate.

**Late GitHub refresh:** the branch advanced during this iteration to `65f77701d70643a`, *Prove graded normality descent and completed Picard cover birationality*. Its report constructs useful ring-theoretic normality/injectivity and formal-series generation lemmas, but explicitly leaves the actual target-node grading, stable model and adelic metric realization open. It does not alter the number-theoretic conclusions below.

The previously committed `CompactPlucker.RadicalExcess` proves the exact decomposition of the four weighted radicals into logarithmic size minus prime-power excess. The question is whether one can now prove *any* positive uniform saving on this excess, rather than merely re-express it. The answer is yes on a super-logarithmic scale, by an external arithmetic theorem.

## 2. Original integer family and ledger

Let

$$
\begin{aligned}
&L_1(N)=5^N-1,\qquad L_2(N)=3\cdot5^N+1,\\
&L_3(N)=2\cdot5^N+1,\qquad L_4(N)=5^{N+1}+3,\\
&(w_1,w_2,w_3,w_4)=(2,6,1,4),\qquad S=\{2,3,5\}.
\end{aligned}
$$

Set `rad_S(m)=prod_{p|m, p notin S} p`, and write

$$
R_N=\sum_{i=1}^4w_i\log\operatorname{rad}_S(L_i(N)).
$$

Define the *moving-prime repeated-power excess*

$$
E_N=\sum_{i=1}^4 w_i\sum_{\substack{p\notin S\\p\mid L_i(N)}}(v_p(L_i(N))-1)\log p
$$

and the *exceptional-prime mass* `S_N=sum_i w_i sum_{p in S} v_p(L_i(N)) log p`. Then, by unique factorization,

$$
\boxed{R_N+E_N+S_N=\sum_i w_i\log L_i(N)
       =13N\log5+6\log3+\log2+4\log5+O(5^{-N}).}\tag{1}
$$

The linear-form resultants are, in pair order `(12,13,14,23,24,34)`, `4,3,8,1,4,1`. Thus **no prime outside `S` divides two of the four factors**. No height conjecture is used here.

## 3. The published input: Stewart--Yu, Theorems 1 and 2

Let `X+Y=Z` be coprime positive integers, and set `G=rad(XYZ)`. The **actual 2001 paper**, C. L. Stewart and Kunrui Yu, *On the abc conjecture, II*, Duke Math. J. 108 (2001), 169--181, [original PDF (University of Waterloo)](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s0012-7094-01-10815-6.pdf), contains:

1. **Theorem 1**, p. 170: `log Z <= C_1 G^(1/3) (log G)^3`, with an absolute effective constant.
2. **Theorem 2**, pp. 170--171: if `p'` is the minimum of the greatest prime factors of `X,Y,Z` (with largest prime factor of 1 defined to be 1), then, for `Z>2`,

$$
\boxed{\log Z < p'\,G^{\,C_2\log_3G^*/\log_2G},\qquad
G^*=\max(G,16).}\tag{2}
$$

Here `log_2 u=log log u`, `log_3 u=log log log u`. The constants are absolute and effectively computable but not numerically extracted in this note. **Theorem 2 is the stronger mechanism** for our problem: all four additive triples have `p' <= 3`, because one summand is either 1 or 3.

The four coprime positive triples, respectively, are

$$
\begin{array}{c|c}
 i&(X,Y,Z)\\\hline
1&(5^N-1,\,1,\,5^N)\\
2&(3\cdot5^N,\,1,\,3\cdot5^N+1)\\
3&(2\cdot5^N,\,1,\,2\cdot5^N+1)\\
4&(5^{N+1},\,3,\,5^{N+1}+3)
\end{array}
$$

Every `G_i` is `rad_S(L_i(N))` times a product of primes from `{2,3,5}`, so

$$
\boxed{\log G_i=\log\operatorname{rad}_S(L_i(N))+O(1),\qquad p_i'\le3,}\tag{3}
$$

with the same absolute bound for all four indices.

## 4. Unconditional theorems for the four sequences

**Theorem A (elementary inversion of Stewart--Yu).** There is an effectively computable absolute constant `c>0` such that, for all sufficiently large integers `N`, *each of the four factors* satisfies

$$
\boxed{\log\operatorname{rad}_S(L_i(N))\ge
c\,\frac{\log N\,\log\log N}{\log\log\log N}.}\tag{4}
$$

As a consequence, with potentially a smaller absolute constant,

$$
\boxed{R_N\gg\frac{\log N\,\log\log N}{\log\log\log N}.}\tag{5}
$$

More precisely, if `C_2` denotes *a valid absolute constant* in (2), then

$$
\liminf_{N\to\infty}\frac{R_N\log\log\log N}{\log N\,\log\log N}\ge\frac{13}{C_2}.
$$

**Proof.** Put `y_i=log G_i`. Since `Z_i>=5^N` and `p_i'<=3`, take natural logarithms of (2) to get

$$
\log N+O(1)\le C_2\,y_i\frac{\log\log y_i}{\log y_i}.\tag{6}
$$

For large `y`, `f(y)=y log log y/log y` is increasing. Set `T_N=(1-\epsilon)C_2^{-1} (log N)(log log N)/(log log log N)`. Direct substitution yields `C_2 f(T_N)=(1-\epsilon+o(1)) log N`. Thus (6) rules out `y_i<=T_N` for sufficiently large `N`. Because (3) gives `log rad_S(L_i)=y_i+O(1)`, the claimed asymptotic lower bound follows, uniformly over the four indices. Weight by `2+6+1+4=13`. This uses no `abc` conjecture, no assumptions on the factorization, and no semistable-model geometry. **QED.**

For comparison, applying only Stewart--Yu **Theorem 1** gives the weaker but explicitly shaped estimate

$$
\boxed{R_N\ge39\log N-117\log\log N-O(1).}\tag{7}
$$

Indeed if `u_i=log rad_S(L_i)<3 log N`, Theorem 1 bounds `N log5` by an absolute constant times `e^(u_i/3)(4log N)^3`, yielding `u_i>=3log N-9loglog N-O(1)`; otherwise that bound is automatic. Theorem 2 improves it by an unbounded factor `loglog N/logloglog N`.

**Corollary B (the first proven moving-prime saving).** By (1) and the fact `S_N>=0`, there exists `c'>0` such that

$$
\boxed{E_N\le13N\log5-c'\frac{\log N\,\log\log N}{\log\log\log N}}
$$

for all sufficiently large `N`. This is a genuine uniform **one-sided upper bound** on the moving-prime repeated-exponent mass, but the saving is sublinear, not `eta N`. It therefore **does not answer** the requested `R_N >= c N` question.

## 5. An elementary stronger lower bound on an infinite subsequence

**Theorem C (cyclotomic order ladder).** For every integer `k>=2`, setting `N=2^k`,

$$
\boxed{R_{2^k}\ge [k(k+1)-2]\log2
=\frac{(\log N)^2}{\log2}+\log N-2\log2.}\tag{8}
$$

**Proof.** For `j=2,...,k`, let `F_j=5^(2^(j-1))+1`. As the exponent `2^(j-1)` is even, `F_j = 2 (mod 8)`; hence `F_j/2>1` is odd and has an odd prime factor `q_j`. Such a prime obeys

$$
5^{2^{j-1}}\equiv-1\pmod {q_j},\qquad
\operatorname{ord}_{q_j}(5)=2^j.
$$

Therefore `2^j | q_j-1`, so `q_j>=2^j+1`. Distinct `j` give distinct `q_j`; for `j>=2` none lies in `{2,3,5}`. Finally `F_j | 5^(2^k)-1`, so the `q_j` all divide the **first** factor `L_1(2^k)`. Its weight is 2, whence

$$
R_{2^k}\ge 2\sum_{j=2}^k\log q_j
\ge2\sum_{j=2}^k j\log2=[k(k+1)-2]\log2.
$$

This proof is elementary: it does not even require the Bang--Zsigmondy theorem. **QED.**

For arbitrary `N` with `2^k|N`, the same bound holds because `5^(2^k)-1 | 5^N-1`.

## 6. What these mechanisms do (and do not) accomplish

* **Stewart--Yu Theorem 2:** a genuine one-sided arithmetic constraint, originating in p-adic logarithmic forms and the small fixed summands `1` and `3`. Unlike our earlier determinant equalities, this proves every `rad_S(L_i(N))` grows faster than `N^A` for any fixed `A>0`.
* **Cyclotomic order ladder:** a second, entirely elementary mechanism: distinct divisibility levels force **different prime divisors of prescribed multiplicative orders**. It beats the general bound on `N=2^k` but does not yield a `cN` lower bound.
* **Stable packet / Petri--Pluecker:** precise algebraic local comparison of the curve's hyperelliptic contact and evaluations. Nothing in the new number-theoretic proofs turns that comparison into a universal metrized height inequality.

These results still fall far short of the user's desired `R_N >= cN`. On the present test family, the sharp **conditional** benchmark is easy: the ordinary `abc` conjecture applied to the four primitive triples individually would give, for every `epsilon>0`,

$$
R_N\ge \frac{13}{1+\epsilon}N\log5-O_\epsilon(1),
$$

whereas (1) shows `R_N<=13Nlog5+O(1)`. Thus `abc` would imply `R_N/N ->13log5`. We have **not** proved this asymptotic or a positive fraction of its slope.

## 7. Single next gate

A worthwhile new arithmetic gate must produce an **exponential-in-`N` lower bound on the radical** of even one of the four factors, or establish a total excess saving `E_N <= (13log5-eta) N`. Further refinements of `log N` and polylogarithmic estimates cannot by themselves reach the stated goal.

For genus three, retain `D_thick` and `R_reduced` as distinct invariants, and identify any analytic Pluecker metric with the actual stable Hodge lattice before using it for a conductor inequality. The recent `StablePacketBridge` is **not** such a metrized comparison.

**Lean handoff:** the algebraic applications of Theorem 1/2 can be put behind explicit theorem parameters (external published arithmetic inputs). In contrast, the three finite coprime additive triples, fixed-S radical conversion, resultant coprimality, the cyclotomic factorization and the order ladder have elementary mathematical proofs suitable for direct Mathlib implementation without importing Stewart--Yu as an axiom.

## Sources

- C. L. Stewart and K. Yu, *On the abc conjecture, II*, Duke Math. J. **108** (2001), 169--181. Theorem 1, p. 170; Theorem 2, pp. 170--171. [University of Waterloo full PDF](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s0012-7094-01-10815-6.pdf); DOI `10.1215/S0012-7094-01-10815-6`.
- GitHub [`codex/parshin-ramification` at `28fedc6`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/28fedc63b3960c), `docs/Parshin/STABLE_PACKET_BRIDGE_2026-10-09.md`, reported source-frozen Lean audit. No GitHub changes have been made by this iteration.
