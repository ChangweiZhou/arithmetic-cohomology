# Picard vertical iteration: the reduced-node obstruction and Hensel towers

**Research date:** 2026-10-09.  
**Repository checked:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification` at `41507b0c3884578d7efa46e243df4b5f20648c42` (latest thickness erratum); the preceding vertical integration is `2c8107cb4055701890a0037c6967a90f0d807191`.  
**Scope:** This note proves an elementary number-theoretic Hensel-tower lemma and derives an exact reduced/thickness arithmetic ledger from the tame Picard local stable-model description. Claims about the global Arakelov self-intersection are explicitly conditional on the complete stable-model, Hodge-height, and Noether metric identifications. It does *not* establish or refute Parshin's original inequality including field-discriminant costs. No new Lean kernel build is asserted.

## 1. The corrected target

Let

\[
C_t: y^3=x^4+x+t,\qquad \Delta_t=256t^3-27,
\qquad t\in\mathbf Z_{>0},\quad 3\nmid t.
\]

Parshin's 1990 paper, printed pages 251–252, distinguishes ordinary singular points on a regular semistable model from singularities remaining after contraction of the \((-2)\)-curves. Equations (9)–(10) use the latter (denoted \(\delta'_v\)); equation (10) permits constants \(c_1,c_2,c_3\), and includes a term proportional to \((2g-2)\log|D_{K/\mathbf Q}|\). Thus our coefficient-three / no-field-term expression is only an *intrinsic diagnostic*, not Parshin's original assertion.

For a number field \(K\) over which \(C_t\) has a stable model, let \(W_K\) be the Arakelov self-intersection divided by \([K:\mathbf Q]\), and define the *thickness* and *contracted* finite contributions

\[
\begin{split}
D_K&=\frac1{[K:\mathbf Q]}\sum_{w\nmid\infty}\sum_{e\in E_w}n_{w,e}\log Nw,\\
R_K&=\frac1{[K:\mathbf Q]}\sum_{w\nmid\infty}\delta'_w\log Nw.
\end{split}
\]

Here \(n_{w,e}\) is the integral smoothing order in \(uv=\pi_w^{n_{w,e}}\); \(\delta'_w\) counts the remaining contracted singularities. For a single rational node of thickness \(n\), \(D_w=n\log Nw\) but \(R_w=\log Nw\). The arithmetic Noether formula contains \(D_K\), not \(R_K\).

An exact identity, proved in the repository's `ThicknessErratum.Ledger`, is

\[
\boxed{W_K-3(R_K+\delta_F)=\bigl[W_K-3(D_K+\delta_F)\bigr]+3(D_K-R_K).} \tag{1}
\]

## 2. The local arithmetic lemma

**Proposition 1 (minimum reduced/thickness gap).** Assume the tame Picard stable-reduction result previously developed in stages XL-B–XL-D: for every \(p\ge5\) dividing \(\Delta_t\) with \(k_p=v_p(\Delta_t)\), there is precisely one geometric separating node, of normalized thickness \(k_p/6\). Let \(K\) be any number field over which these fibres are stable, and assume the contracted node is counted with its correct rationality/residue normalization. Then

\[
\boxed{D_p=\frac{k_p}{6}\log p,\qquad
0\le R_{K,p}\le\frac{\gcd(6,k_p)}{6}\log p.} \tag{2}
\]

Consequently

\[
\boxed{D_K-R_K\ge E_6(t):=\frac16\sum_{\substack{p\ge5\\p\mid\Delta_t}}
\bigl(k_p-\gcd(6,k_p)\bigr)\log p.} \tag{3}
\]

**Proof.** If \(w\mid p\) has ramification index \(e_w\) and residue degree \(f_w\), the node order in the local DVR is
\(n_w=e_w k_p/6\), a positive integer. Thus \(6\mid e_w k_p\), or
\(e_w\) is a multiple of \(e_p^{\min}=6/\gcd(6,k_p)\). The contribution of one rational contracted node over every \(w\mid p\) is

\[
R_{K,p}=\frac{\log p}{[K:\mathbf Q]}\sum_{w\mid p}f_w
\le\frac{\log p}{e_p^{\min}[K:\mathbf Q]}\sum_{w\mid p}e_wf_w
=\frac{\gcd(6,k_p)}6\log p.
\]

Geometric non-rationality could only lower the contracted count. The thickness term is
\(D_p=\frac{\log p}{[K:\mathbf Q]}\sum_{w\mid p}f_w n_w=\frac{k_p}{6}\log p\). Sum over the primes. \(\square\)

The formula shows equality of the *minimal* local budgets for exponents \(k\in\{1,2,3,6\}\); already \(k=4,5\), and every \(k>6\), produce a positive gap. Larger ramification indices can only reduce \(R_K\) further.

## 3. An unbounded discrepancy along explicit integer parameters

**Proposition 2 (Hensel tower).** For every positive multiple \(n=6m\) of six, there is an integer \(t_n\) satisfying

\[
\boxed{5^n\le t_n<5^{n+1},\qquad 3\nmid t_n,\qquad
v_5(256t_n^3-27)=n.} \tag{4}
\]

**Proof.** The polynomial \(F(T)=256T^3-27\) has
\(F(3)\equiv0\pmod5\) and \(F'(3)=768\cdot3^2\equiv2\pmod5\).
Hensel's lemma produces a unique compatible sequence of roots
\(a_n\in[0,5^n)\) modulo \(5^n\). Exactly one of the five lifts
\(a_n+j5^n\), \(j=0,1,2,3,4\), is a root modulo \(5^{n+1}\). Among \(j=1,2,3,4\), at most two yield a multiple of three, and at most one is the exceptional Hensel lift; choose a remaining \(j\). Then \(t_n=a_n+j5^n\) has all properties in (4). \(\square\)

The certificate `verify_reduced_boundary.py` constructs such parameters for \(n=6,12,18,24,30,36\), checking the valuations by exact integer arithmetic.

At the prime five, the local budget therefore satisfies

\[
D_5=\frac n6\log5,\qquad R_{K,5}\le\log5,
\qquad 3(D_5-R_{K,5})\ge\left(\frac n2-3\right)\log5.
\]

Other primes contribute nonnegative gaps. Since \(t_n<5^{n+1}\),

\[
\boxed{3(D_K-R_K)\ge\frac12\log t_n-\frac72\log5.} \tag{5}
\]

This is an **unconditional integer/Hensel construction combined with the explicit tame local stable-reduction description**. It is independent of the analytic torsion calculation. It establishes an unbounded difference between the two finite budgets for every admissible stable field.

## 4. Conditional arithmetic consequence

**Theorem 3 (reduced diagnostic is not uniformly bounded at coefficient three).** Assume the integrated Picard global geometry and metric comparison supplies the *two-sided*, uniform estimate

\[
\left|W_K(C_t)-3\bigl(D_K(C_t)+\delta_F(C_t)\bigr)\right|\le B
\quad(t>0,\ 3\nmid t), \tag{6}
\]

with a constant \(B\) independent of \(t\) and the chosen semistable extension \(K\). The earlier smooth-complex-limit and primitive-section mechanism predicts, in fact, convergence of the bracketed expression. Under (6), every field \(K_n\) over which \(C_{t_n}\) is semistable satisfies

\[
\boxed{W_{K_n}(C_{t_n})-3\bigl(R_{K_n}(C_{t_n})+\delta_F(C_{t_n})\bigr)
\ge\frac12\log t_n-\frac72\log5-B\longrightarrow+\infty.} \tag{7}
\]

This follows immediately from (1) and (5). **It is not a contradiction to Parshin (10)**: his inequality includes a number-field discriminant cost, allows constants \(c_1,c_2,c_3\), and has additional hypotheses on the stable model and rational singularities. In particular, the field \(K_n\) varies with \(n\). Without a proof of (6) in the exact same model/metric convention, (7) remains conditional.

This result makes the change of target precise: a uniformly bounded thickness defect does *not* imply the same for the contracted-node defect. The correction grows linearly with \(\log t_n\).

## 5. The opposite arithmetic regime: squarefree discriminants

For comparison, \(G(m)=F(3m+1)\) is an irreducible cubic polynomial with \(G(0)=229\) squarefree; hence no prime square divides every value of \(G\). The unconditional theorem of Hooley on squarefree values of cubic polynomials gives infinitely many \(m\ge0\) for which \(\Delta_{3m+1}\) is squarefree. (Consult Hooley, *J. reine angew. Math.* **229** (1968), 147–154.) For every odd prime dividing such a discriminant, \(k_p=1\), and \(e_p^{\min}=6\). Therefore the local intrinsic lower bound \(E_6(t)\) vanishes. Equality \(D_p=R_{K,p}\) requires the *actual* field to have minimal ramification \(e_w=6\) and a rational contracted node at every place over \(p\), rather than following solely from squarefreeness.

This creates two arithmetic regimes in one geometrically critical family:

* **Simple-contact parameters:** thickness and contracted count can coincide on minimally ramified stable fields; the family remains a valid coefficient-three calibration for that particular normalization.
* **Deep-contact parameters:** the same genus-three geometry has an unbounded reduced-boundary deficit; one cannot replace the thickness sum in Noether by contracted nodes without paying for it elsewhere.

## 6. Why the number-field discriminant is central

When \(k_p=1\), local semistability requires \(e_w\) divisible by six. The normalized field-discriminant contribution is then at least \((1-1/e_w)\log p\ge(5/6)\log p\), using the lower bound \(v_w(\mathfrak D_{K_w/\mathbf Q_p})\ge e_w-1\). Thus a squarefree \(\Delta_t\) forces a large positive field term (at least \((5/6)\log\Delta_t\), ignoring extra ramification).

Conversely, for \(k_5\) divisible by six, semistability at five need not require ramification: the node can have large thickness over an unramified local field. The growing reduced-boundary deficit at five therefore has **no compulsory local field-discriminant compensation at that same prime**. Any global inequality must use the discriminant costs at other places, global arithmetic restrictions on \(256t^3-27\), and/or archimedean terms. This is precisely the global correlation that the many local Petri and Hodge certificates cannot provide by themselves.

## 7. Concrete next termination gate

Do not add another isolated algebraic family. The immediate deliverable should be a theorem in one geometric setting \((\mathcal C/R,\omega,\nu)\) establishing all of the following simultaneously:

1. \(D\) is the thickness boundary appearing in arithmetic Noether, while \(R\) is the contracted count of Parshin (10), with explicit local-degree normalization;
2. the actual \(C_t\) stable model, global Hodge lattice and primitive modular section produce the two-sided thick-defect estimate (6), with compatible metric constants;
3. the field-discriminant term is kept in the final Parshin-style ledger rather than discarded by replacing it with an intrinsic constant.

The last theorem is *not* supplied by the new Lean `ThicknessErratum` module; it proves the corrected algebraic consumer and states the geometric/metric inputs separately. A kernel-certified global proof must provide those inputs, not merely instantiate a structure with them.

### Primary references

- A. N. Parshin, *On the application of ramified coverings in the theory of Diophantine equations*, Math. USSR-Sbornik **66** (1990), 249–264, pp. 251–252, equations (9)–(10). [Full text](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&option_lang=rus&paperid=1608&what=fullteng)
- C. Hooley, *On the square-free values of cubic polynomials*, J. reine angew. Math. **229** (1968), 147–154. [Bibliographic entry](https://eudml.org/doc/150838)
- Repository thickness erratum report, commit `41507b0`.
- Repository Picard vertical integration report, commit `2c8107c`.
