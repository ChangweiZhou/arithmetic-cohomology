# Parshin–Petri research iteration: primitive-order strata and Wieferich excess

**Research date:** 9 October 2026 (US Eastern).  
**Pinned GitHub state:** `ChangweiZhou/arithmetic-cohomology`, Parshin branch at `49e9bc1` and main branch at `f1df985` (initial inspection).  
**Target:** the original genus-three hyperelliptic-height problem and the specific weighted radical lower bound for four linear sequences. This iteration proves **new project-level number-theoretic consequences of classical theorems**, not a genus-three height theorem or an unconditional linear radical bound.

## 1. Repository absorption and proof boundaries

The newest Parshin commit at initial inspection is `49e9bc1` (*Theorem B from a stable Picard model*), whose report and verification receipt show 92 new declarations checked in a focused Lean audit, after `65f7770` (*Picard invariant normalization*) and `28fedc6` (*StablePacketBridge*, with 32 audited declarations). Among the useful established algebra are:

- the plane/stable packet transition determinant `s^6` and the associated Gram transition `s^12` (at the abstract matrix level);
- stable-model Hodge/Petri basis-lifting and separating-node cokernel linear algebra, **conditioned on actual geometric pushforward identifications**;
- the `CompactPlucker.RadicalExcess` exact decomposition of total log-size into weighted radical, repeated-prime excess and exceptional `S` cost.

The repository explicitly leaves the actual global stable-model realization, geometric dualizing pushforwards, Hermitian metric comparisons and the signed height estimate unresolved. No full independent Lean build was run in this iteration. These prerequisites are **not** silently considered solved.

**End-of-iteration refresh:** the Parshin head advanced to `df79226` (*FixedSExcess*, 70 newly audited declarations), proving the fixed-`S` valuation identities, separation and the reduction conditional on an explicitly supplied Yu theorem. This is complementary to our new primitive-order/Wieferich decomposition and does not yet include a Bang–Zsigmondy producer. `main` separately advanced to `3ae3153` for DRR/Mumford work. Neither update claims the original radical or hyperelliptic-height inequality.

## 2. Definitions

Put `S={2,3,5}` and, for `N>=1`,

\[
A_1(N)=5^N-1,\quad A_2(N)=3\cdot5^N+1,\quad
A_3(N)=2\cdot5^N+1,\quad A_4(N)=5^{N+1}+3,
\]

and define

\[
R_N=2\log\operatorname{rad}_S A_1(N)
+6\log\operatorname{rad}_S A_2(N)
+\log\operatorname{rad}_S A_3(N)
+4\log\operatorname{rad}_S A_4(N).
\]

Here `rad_S(m)` is the product of its **distinct** prime divisors outside `S`, and `tau(N)` denotes the number of positive divisors of `N`.

For every prime `q>=7` put `d_q=ord_q(5)`. We only consider `q` for which `d_q|N`. Define the **intrinsic base-5 Wieferich excess**

\[
\mathcal W_5(N)=
\sum_{\substack{q\ge7\ \mathrm{prime}\\d_q\mid N}}
\bigl(v_q(5^{d_q}-1)-1\bigr)\log q
\]

and the **index-lifting excess**

\[
\mathcal J_5(N)=
\sum_{\substack{q\ge7\ \mathrm{prime}\\d_q\mid N}}v_q(N)\log q.
\]

Both are finite, nonnegative sums.

## 3. Theorem A: a divisor-sensitive unconditional radical bound

**Theorem A.** For every integer `N>=2`,

\[
\boxed{R_N\ge\tau(N)\log N-2\log2.}\tag{A}
\]

Writing `N_odd=N/2^{v_2(N)}`, the following refinement is also valid:

\[
\boxed{
R_N\ge \tau(N)\log N
+2\bigl(\tau(N_{\rm odd})-1-\mathbf1_{2\mid N}\bigr)\log2.
}\tag{A+}
\]

**Proof.** Bang–Zsigmondy gives, for every divisor `d|N` with `d>=3`, a primitive prime divisor `q_d` of `5^d-1`. Neither exception of the theorem applies to `(5,1)` at any such `d`. Then

\[
\operatorname{ord}_{q_d}(5)=d,
\qquad q_d\equiv1\pmod d,
\qquad q_d\ge d+1.
\]

Distinct `d` give distinct `q_d`. They divide `5^N-1`, and none belongs to `S` because `ord_2(5)=1`, `ord_3(5)=2`, while `5` cannot divide `5^N-1`. Hence

\[
R_N\ge2\sum_{\substack{d\mid N\\d\ge3}}\log(d+1)
\ge2\sum_{d\mid N}\log d-2\mathbf1_{2\mid N}\log2.
\]

The divisor-pairing identity `sum_{d|N} log d = tau(N) log(N)/2` proves (A) (and even the version with an indicator rather than a fixed subtractive constant). For **odd** divisors `d>=3`, every `q_d` is odd and satisfies `2d|q_d-1`, so `q_d>=2d+1`; add `log 2` for every such odd divisor to obtain (A+). QED.

**Consequences.** If `N=2^k`, (A) reads

\[
R_{2^k}\ge[k(k+1)-2]\log2,
\]

recovering our earlier ad hoc power-of-two argument as a special case of a universal theorem. If `N` has `k` *distinct* prime factors, `tau(N)>=2^k`, hence

\[
R_N\ge2^k\log N-2\log2.
\]

For the primorial `N_k=\prod_{j\le k}p_j`, the prime number theorem yields

\[
R_{N_k}\ge\exp\left((\log2+o(1))
\frac{\log N_k}{\log\log N_k}\right).
\]

This grows faster than any fixed power of `log N_k`, though it remains sublinear in `N_k`. It complements the Stewart–Yu lower bound from the previous round, which remains stronger for exponents with few divisors (notably primes).

## 4. Theorem B: all squarefullness in `5^N-1` splits into two mechanisms

**Theorem B (exact).** For every `N>=1`, the excess of repeated primes outside `S` in the first sequence has the decomposition

\[
\boxed{
\sum_{\substack{q\ge7\\q\mid 5^N-1}}
\bigl(v_q(5^N-1)-1\bigr)\log q
=\mathcal W_5(N)+\mathcal J_5(N).
}\tag{B1}
\]

Moreover,

\[
\boxed{0\le\mathcal J_5(N)\le\log N.}\tag{B2}
\]

A prime `q>=7` dividing `5^N-1` has multiplicity greater than one **if and only if**

\[
\boxed{
q\mid N\quad\text{or}\quad 5^{q-1}\equiv1\pmod{q^2}.
}\tag{B3}
\]

The second alternative is the **base-5 Wieferich** condition.

**Proof.** Put `d=ord_q(5)|N`. Since `q` is odd, lifting the exponent gives

\[
v_q(5^N-1)=v_q(5^d-1)+v_q(N/d).
\]

Because `d|q-1`, we have `q\nmid d`, hence `v_q(N/d)=v_q(N)`; subtract one and sum to obtain (B1). Each prime appearing in `J_5(N)` divides `N`, and its coefficient is at most `v_q(N)`, so `J_5(N)<=log N`, proving (B2).

Write `q-1=d m`, where `q\nmid m`. A second use of LTE gives

\[
v_q(5^{q-1}-1)=v_q(5^d-1),
\]

so `v_q(5^d-1)>1` is exactly the Wieferich condition. Combining it with the first equality proves (B3). QED.

**Important examples.** At `N=42`, `ord_7(5)=6`, and `v_7(5^{42}-1)=2` whereas `v_7(5^6-1)=1`: the square is caused solely by `7|N`. Conversely, `q=20771` is a base-5 Wieferich prime, with `ord_q(5)=10385`, `q\nmid10385`, and `q^2|5^{10385}-1`: this is a genuinely intrinsic square, not index lifting. All assertions were checked by exact modular arithmetic.

## 5. A sharp one-factor acceptance criterion

The exceptional valuations are explicit:

\[
v_2(5^N-1)=2+v_2(N),\qquad
v_3(5^N-1)=\begin{cases}1+v_3(N),&2\mid N,\\0,&2\nmid N.
\end{cases}
\]

Thus the removed `S`-part is at most `12N`, and the trivial index-lift correction is at most `N`. Since `5^N-1>=4\cdot5^{N-1}`, Theorem B yields an **explicit, unconditional inequality**

\[
\boxed{
R_N\ge 2N\log5-2\mathcal W_5(N)-4\log N-2\log15.
}\tag{C}
\]

The unknown \(\mathcal W_5(N)\) is the *only* unsolved multiplicity term on the right. It is supported on base-5 Wieferich primes whose multiplicative orders divide `N`.

Therefore, if for some fixed `epsilon>0` one could prove

\[
\mathcal W_5(N)\le(1-\epsilon)N\log5
\quad\text{for all sufficiently large }N,
\]

then **the first of the four sequences alone** would prove

\[
\boxed{R_N\ge2\epsilon N\log5-O(\log N),}
\]

solving the original test-family question. Conversely, a hypothetical subsequence for which `R_N=o(N)` forces

\[
\boxed{\mathcal W_5(N)\ge(1-o(1))N\log5.}
\]

This is a stringent **necessary condition** for failure of every proposed positive linear radical bound: almost the whole exponential size of `5^N-1` would have to be carried by powers of base-5 Wieferich primes.

**No unconditional estimate \(\mathcal W_5(N)=o(N)\) is supplied here.** This is the remaining arithmetic difficulty, not a proven bound. The other three shifted factors remain additional sources of radical and potential squarefull costs, so a future proof need not resolve \(\mathcal W_5\) alone.

## 6. Exact regression and proof-quality audit

The attached Python verifier factors selected values of `5^N-1`, checks `ord_q(5)` and both valuations *for every prime factor*, certifies the two exceptional mechanisms, checks all inequalities, and factors several complete weighted four-factor samples. It asserts all enumerated factors are prime, and checks exact integer identities before reporting log values. This is a **finite regression**, not a proof of Bang–Zsigmondy, LTE or any bound for all `N`.

| `N` | `tau(N)` | bound (A+) | `2 log rad_S(5^N-1)` | Wieferich excess | index-lift excess |
|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 3.584 | 6.868 | 0 | 0 |
| 6 | 4 | 7.167 | 10.760 | 0 | 0 |
| 12 | 6 | 14.909 | 28.687 | 0 | 0 |
| 30 | 8 | 29.982 | 88.013 | 0 | 0 |
| 42 | 8 | 32.674 | 122.748 | 0 | 1.946 |
| 60 | 12 | 51.905 | 183.193 | 0 | 0 |

No original genus-three inequality is inferred from these numerical values. The **proof of (A), (B), (C)** is the mathematical argument above, using the cited published theorems.

## 7. New grand-strategy decision

1. Preserve **two distinct active routes**. Geometry: realize the existing primitive packet on actual stable curves and prove a *one-sided* adelic comparison. Arithmetic: bound the Wieferich excess and/or exploit the three additional linear factors. Do not conflate the two routes.
2. Focus arithmetic experiments on **prime and nearly prime exponents**. When `tau(N)` is large, Theorem A already supplies many forced primes; a potential hard sequence has low divisor complexity or abnormally large primitive Wieferich excess.
3. Do not conclude the 2026 paper *Prime ideal divisors of parametric recurrence sequences* gives an exponential radical bound for our sequences: its Theorems 2.1–2.2 assume a `k`-term parametric family with specified triple-root nonexceptionality and exclude finitely many roots-of-unity parameters. Our two-term fixed-base sequences do **not** meet those hypotheses; in fact its displayed radical lower bound is a power of `n` rather than an exponential in `n` (https://arxiv.org/html/2602.06667v2).
4. A genuine advance beyond this iteration must prove an aggregate inequality like `W_5(N) <= (1-epsilon) N log 5`, or an independent bound on the total four-form excess, rather than another exact determinant identity.

### References

- Bang–Zsigmondy theorem and its precise exceptions, Theorem 13 of [*The divisibility of powers by powers*](https://www.maths.ed.ac.uk/~chris/papers/n_squared6.pdf).
- Keith Conrad, [*The Radical of an Integer*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/integersradical.pdf), on generalized Wieferich primes.
- Stewart–Yu, *On the abc conjecture*, 2001, Theorem 2 (used in the preceding iteration; not needed to prove A–C).
- Darsana N. and S. S. Rout, [*Prime ideal divisors of parametric recurrence sequences*](https://arxiv.org/html/2602.06667v2), 2026, Theorems 2.1–2.2.
- [GitHub checkpoint: Parshin branch](https://github.com/ChangweiZhou/arithmetic-cohomology/tree/codex/parshin-ramification).
