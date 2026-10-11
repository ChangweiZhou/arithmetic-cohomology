# Strict audit and enlargement of the 6 October elliptic-quotient theorem

**Date:** 10 October 2026. **Provenance:** Original 6 October manuscript `elliptic_quotient_absorption_iteration.tex` (758 source lines), its exact checker, and the 10 October Néron--Hodge draft branch `codex/parshin-neron-stable-hodge-20261010`. This document distinguishes mathematical arguments using published external theorems from exact computer checks and from Lean formalizations. It does **not** assert completion of the full genus-three arithmetic BMY statement or ABC.

## 1. Verdict and new extended-range theorem

Let

\[
 C_{s,a}:\quad (XZ-Y^2)^2=s^2(X^4+aX^2Z^2+Z^4),\qquad s,a\in\mathbf Q,
\]

with smooth generic fibre. Write \(D_0,D_1\) for normalized **full** stable node thickness of the two boundary types, \(h_F=h_F(\operatorname{Jac}C)\), \(\delta_F\) for the actual Faltings delta, and \(W=\overline\omega_C^{\,2}\). In the genus-three Noether normalization of the source,

\[
12h_F=W+D_0+D_1+\delta_F-12\log(2\pi).
\]

**Audited central theorem, paper-level:** The genus-one quotient Jacobians \(E_0,E_1,E_2\) of any smooth genus-three curve with a Klein-four action and genus-zero total quotient satisfy

\[
\boxed{\sum_{i=0}^2\Delta^{\mathrm{st}}_{E_i}\le 2D_0(C).}\tag{A}
\]

This follows from the simultaneously compatible Berkovich skeleta, a character-sensitive degree-two edge budget, and normalized stable lengths. The external geometric input is the forward (existing-morphism-to-skeleton) theorem of Amini--Baker--Brugallé--Rabinoff (ABBR); it is valid in residue characteristic 2. The reverse lifting theorem, **not used**, has a tame-ramification hypothesis.

**New enlarged-domain theorem:** There exists a fixed constant \(C_{\mathrm{ext}}\) such that

\[
\boxed{W(C_{s,a})\le D_0(C_{s,a})-D_1(C_{s,a})+C_{\mathrm{ext}}}\tag{B}
\]

holds for *every rational pair* in the **union**

\[
|a|\le1,\qquad \bigl(0<|s|\le\tfrac14\ \ \text{or}\ \ |s|\ge2\bigr).
\]

The first component is the original 6 October theorem. The second is **newly proved here** by an explicit uniform bound on the complex elliptic quotient \(j\)-invariants; there is no requirement on the numerator or denominator heights of \(s,a\). The proof is a rigorous deduction **from** (A), the degree-eight isogeny, standard elliptic height identity, arithmetic Noether and Wilms's delta lower bound. It is not an end-to-end Lean proof.

For the one-parameter subfamily \(a=0\), the new large-parameter range improves to **\(|s|\ge1\)**, and (B) holds there with a uniform constant (including the old \(0<|s|\le1/4\) range).

## 2. Actual quotient equations and invariants

The sign involutions on the Ciani form produce three genus-one quotients and a genus-zero total quotient. Define

\[
L=1-(a+2)s^2,\quad R=1-(a-2)s^2,\quad T=10+3a-3(a^2-4)s^2.
\]

The exact rational invariants from the original manuscript are

\[
j_0=16\frac{(a^2+12)^3}{(a^2-4)^2},\qquad
j_1=j_2=64\frac{T^3}{(a+2)(a-2)^2R L^2}.\tag{C}
\]

They were checked in the original 36-test suite, re-executed on 10 October (all tests passed), and independently sampled in the new checker. Degree-two quotient pullback/norm gives a polarized degree-eight isogeny

\[
E_0\times E_1\times E_2\longrightarrow \operatorname{Jac}(C),
\qquad |h_F(C)-\sum_i h_F(E_i)|\le\tfrac12\log 8.\tag{D}
\]

The geometric isogeny has no parameter-dependent degree, including at 2. The bound (D) refers to **stable** Faltings heights and not to a discriminant of arbitrary Weierstrass models.

## 3. Independent local skeletal proof, including residual characteristic 2

Work over a complete algebraically closed non-Archimedean field of characteristic zero, whose **residue field may have characteristic 2**. Let \(B=C/G\) be the genus-zero total quotient. Apply ABBR forward skeletal compatibility to the finite covering diagram \(C\to D_i\to B\). Choose a common base skeleton containing the branch data, refine so all inverse-image skeleta and maps are compatible, and retain the stable core of \(C\). Refinement only subdivides stable edges or attaches trees; in particular the sum of *nonbridge* lengths remains \(\delta_0(C)\).

For an elliptic quotient with potentially multiplicative reduction, pull back the unit harmonic flow from its Tate circle, setting it to zero on all attached trees. If \(f_i:C\to D_i\) is degree two, the pulled-back edge coefficient \(b_i(e)\) has absolute value \(0,1,2\). Harmonicity makes it zero on every bridge. The expansion factor identity yields

\[
\sum_{e\in\Gamma_C}\operatorname{len}(e)b_i(e)^2
=2\ell_{E_i},\qquad \ell_{E_i}=\max(0,-v(j_i)).\tag{E}
\]

The three flows carry the three distinct nontrivial **real** characters of \(G=(\mathbf Z/2)^2\). If \(|b_i(e)|=2\), the local degree exhausts the degree-two cover, so the covering involution fixes every point of the open source edge. It preserves that edge's orientation. It acts by \(-1\) on the two other character flows, forcing both other coefficients to vanish. If no coefficient has absolute value two, all three squares sum to at most three. Thus **edgewise**

\[
\sum_i b_i(e)^2\le4.\tag{F}
\]

Summing (E) and (F), discarding zero bridge terms, gives

\[
2\sum_i\ell_{E_i}\le4\delta_0(C),
\]

which is (A) after stable base change and normalized global summation.

**Why p=2 is not excluded.** The sign action is on the real vector space of graph cycles, not on a characteristic-two residue-field vector space. A wild degree-two covering can have an edge expansion factor two; it is **precisely the case addressed** by the slope-two exclusion. ABBR's forward skeleton theorem (Theorem 1.2, Corollaries 4.18/4.28) requires no tameness. Their inverse *lifting* theorem is a different statement and is not used. The edge lengths are the normalized valuations of actual smoothing parameters; good potentially elliptic reduction contributes zero length even in residue characteristic two.

**Scope of audit:** We checked the logical dependencies against ABBR's statements and independently verified the finite graph combinatorics. We did not construct a Lean object representing compatible Berkovich skeleta or verify all algebraic stable-model identifications inside a proof assistant.

## 4. Stable elliptic discriminant, normalization, and the dyadic denominator

At a finite place of \(\mathbf Q\), normalized valuations satisfy \(v_p(p)=1\). Over a semistable extension of ramification index \(e\), node lengths and Tate-circle lengths scale by \(e\), and division by the extension degree restores the local \(\log p\) contribution. For a rational elliptic quotient,

\[
\Delta_E^{\rm st}=\sum_p \max(0,-v_p(j(E)))\log p=\log\operatorname{den}(j(E)).\tag{G}
\]

This is **not** the minimal discriminant exponent of an additive equation over \(\mathbf Q_p\), and it remains valid at 2 after *stable* base change. No wild conductor correction is to be appended to (G).

For \(a=m/n\), \(\gcd(m,n)=1,n>0\), put \(D=n(m^2-4n^2)\), \(N=16(m^2+12n^2)^3\). Then \(j_0=N/D^2\), and

\[
\gcd(N,D^2)=2^c,\quad 0\le c\le16,\qquad
2\log|D|=\Delta_{E_0}+c\log2.\tag{H}
\]

All odd primes cancel trivially because \(m^2+12n^2\equiv16n^2\) when \(p\mid(m^2-4n^2)\). At 2 the four primitive parity cases are: \(c=\min(4,2v_2(n))\) for even \(n\); \(c=0\) for odd \(m,n\); \(c=4\) for \(n\) odd and \(4\mid m\); and \(c=\min(16,4+2v_2(k^2-n^2))\) for \(n,k\) odd with \(m=2k\). Independent exact checks covered 14,735 primitive pairs. The logarithmic tangential cost therefore satisfies

\[
\boxed{\log|n(m^2-4n^2)|\le D_0(C_{s,a})+8\log2},\tag{I}
\]

without a prime-two exclusion. The full valuation multiplicities remain present.

## 5. Hodge/Néron comparison and the isogeny metric

The latest Néron note introduces a genuine lattice-level bridge. Over a semistable extension let

\[
\Lambda=\omega(\mathcal J/R)_{\rm inv}\simeq H^0(\mathcal X,\omega_{\mathcal X/R}),\qquad
H_i=\omega(\mathcal E_i/R)_{\rm inv},
\]

with the right-hand comparison supplied by the Raynaud/Cais Picard--dualizing theorem, on a regular semistable model \(\mathcal X\). The Jacobian norm maps induce *contravariant* maps \(P_i:H_i\to\Lambda\); the Jacobian pullback maps induce traces \(T_i:\Lambda\to H_i\). The character identity gives

\[
\sum_iP_iT_i=2\operatorname{id}_{\Lambda},\qquad
2\Lambda\subseteq\sum_iP_iH_i\subseteq\Lambda.\tag{J}
\]

For any DVR extension, if \(\theta=\operatorname{length}_R(\Lambda/\sum_iP_iH_i)/v_R(2)\), then \(0\le\theta\le3\). No idempotent \((1+\sigma_i)/2\) is asserted integral at residue characteristic two.

The **algebraic** inclusion (J) appears in draft Lean modules in GitHub PR #52 as a theorem from supplied integral quotient maps. The actual Néron/Picard construction and the semistable dualizing comparison are still **external geometric theorems, not Lean-constructed modules**. The a=0 residue-frame wedge factor \(4\) and explicit dyadic \(\kappa_2\) formulas are **special to the one-parameter slice** and must not be copied verbatim into the general Ciani two-parameter frame.

The degree-eight isogeny inequality (D), and the standard elliptic modular discriminant identity

\[
12h_F(E_i)=\Delta_{E_i}^{\rm st}+A_\infty(E_i),\qquad
A_\infty(E_i)=-\log\|\Delta_{\rm mod}(E_{i,\mathbf C})\|_{\rm Hdg},\tag{K}
\]

provide the required **uniform metric** comparison. The absolute isogeny-height difference is at most \(\frac12\log8\), independently of all primes and all ramification degrees. The Néron lattice sandwich is a complementary integral check, **not** another term to add to (D).

## 6. New proof of a larger compact-moduli region

The original 6 October band \(|a|\le1,0<|s|\le1/4\) has bounded complex \(j_i\). We now treat \(|a|\le1,|s|\ge2\) independently. Put \(q=s^2\ge4\). From \(|a|\le1\) one has

\[
|L|=(a+2)q-1\ge q-1\ge 3q/4,
\quad R=1+(2-a)q\ge q,
\]
\[
0<T=10+3a+3(4-a^2)q\le13+12q\le(61/4)q,
\]
\[
(a+2)(a-2)^2\ge1,\quad |a^2-4|\ge3.
\]

Substitute these estimates in (C):

\[
0<j_0\le\frac{16\cdot13^3}{9}<404000,
\qquad
0<j_1=j_2\le\frac{16\cdot61^3}{9}<404000.\tag{L}
\]

Thus on the union of the original band and the new large-\(s\) band, the three complex elliptic quotient moduli lie in the fixed compact set \(|j|\le404000\). Because \(\|\Delta_{\rm mod}\|\) is continuous and nonzero on that compact set, \(A_\infty\) is uniformly bounded above. Insert (A), (D), (K) into Noether, and apply Wilms's universal genus-three bound \(\delta_F>-6\log(2\pi^4)\). It follows that

\[
\boxed{W\le D_0-D_1+C_{\rm ext}}.
\]

For the a=0 slice, the region \(|s|\ge1\) has \(q\ge1\) and

\[
0<j_1=j_2=64\frac{(5+6q)^3}{(1+2q)(1-2q)^2}
\le\frac{64\cdot 11^3}{2}=42592,
\]

with \(j_0=1728\). Hence that *larger* one-parameter range has the same coefficient-one conclusion. All constants depend on a fixed modulus cutoff, not the rational parameter heights.

## 7. Outside compact moduli: what can and cannot be claimed

For **every smooth rational** \((s,a)\) in the Ciani family, even off band, the proven finite skeletal statement plus (D), (K), Noether and Wilms yields the **exact signed upper bound with a variable archimedean cost**

\[
\boxed{W(C_{s,a})\le D_0-D_1+A_\infty(E_0)+A_\infty(E_1)+A_\infty(E_2)
  +6\log8+12\log(2\pi)+6\log(2\pi^4).}\tag{M}
\]

This retains the actual elliptic modular norms rather than silently replacing them with \(O(1)\). The error is bounded only when the quotient moduli remain in a compact set. It is a useful **entire-parameter theorem with explicit analytic remainder**, not yet a uniform coefficient-one theorem on all rational parameters.

An additional **explicit rational-function version** removes the implicit modular norm. There is a universal real constant \(C_{\rm mod}\) such that every elliptic curve over \(\mathbf Q\) satisfies

\[
A_\infty(E)\le\log(1+|j(E)|)+C_{\rm mod}.
\]

To see this, choose a period \(\tau\) in the standard modular fundamental domain, \(y=\Im\tau\ge\sqrt3/2\), and put \(q=e^{2\pi i\tau}\). The product formula for the modular discriminant gives \(|\Delta(\tau)|\ge c|q|\) uniformly on the fundamental domain because \(|q|\le e^{-\pi\sqrt3}\) and the infinite product is bounded away from zero. Thus \(A_\infty\le-\log|q|-6\log y+C\). On \(y\le2\), this is uniformly bounded. On \(y>2\), the Fourier expansion \(j(\tau)=q^{-1}+744+O(q)\) gives \(-\log|q|\le\log(1+|j|)+C'\). Absorbing \(-6\log y\) by a fixed upper bound proves the claim. This gives, **for every smooth rational pair \((s,a)\)**, the computable result

\[
\boxed{W(C_{s,a})\le D_0-D_1+\log(1+|j_0(s,a)|)+2\log(1+|j_1(s,a)|)+C_{\rm abs}.}\tag{M'}
\]

This bound is not a uniform coefficient-one BMY statement: the \(j\)-terms can grow without bound. It is a genuinely **all-parameter inequality** with no undefined geometric error term, and reduces to (B) whenever the elliptic moduli are uniformly compact.

There is a demonstrable obstruction to the particular compact-moduli argument: for \(a=0\), take primitive Pell solutions \(U_k^2-2W_k^2=1\) and \(s_k=W_k/U_k\). Then \(s_k\to1/\sqrt2\),

\[
1-2s_k^2=U_k^{-2},\quad 1+2s_k^2=2-U_k^{-2},
\quad j_1(s_k,0)\asymp U_k^4\to\infty.\tag{N}
\]

Thus \(A_\infty(E_1)+A_\infty(E_2)\) is not uniformly bounded on all rational s. It may be paid by additional finite/global compensation, but that would be a **new theorem**. This does **not** furnish a counterexample to the desired coefficient-one inequality itself.

## 8. Comparison and formalization state

| Item | October 6 | October 10 | Audit / present result |
|---|---|---|---|
| Finite simultaneous elliptic quotient bound | Paper argument with ABBR | Not re-used explicitly | Retained, sharp local factor 2, including p=2 |
| Rigid parameter band | \(0<|s|\le1/4,|a|\le1\) | a=0 all rational s, weaker coefficient 2 | Strong coefficient 1 also for \(|s|\ge2,|a|\le1\) (new); for a=0 \(|s|\ge1\) |
| Quotient height metric | Degree-eight isogeny + modular form | Explicit residue frames and Hodge norm | Compatible; no double-counted lattice cost |
| Dyadic integral comparison | Stable \(j\)-denominator, no Néron matrix | Integral 2-sandwich and a=0 \(\kappa_2\) | General Néron 2-sandwich applies to all Ciani quotients; numeric a=0 frame formula does not generalize automatically |
| Entire rational parameter region | Not proved uniformly | a=0 full range with coefficient 2, conditional on prior height theorem | All 2param smooth rational pairs satisfy (M) with variable archimedean cost |
| Fully kernel-checked end-to-end proof | No | No | Still no. Exact checks are not Néron/skeletal/Arakelov formalizations |
| Original Frey/ABC point-height target | Not addressed | Not addressed | Still requires strict point-height savings and reduced conductor/radical controls |

## 9. Reproducibility and evidence

- Original 6 October source was retrieved from the user's Library and its checker executed anew, **36/36 groups passed**.
- Independent \`verify_skeletal_audit.py\` checked the generic Klein-four norm relation, three rank-one projectors, wedge determinant \(|4|\), 33 admissible signed-flow triples, **10,880** rational large-band parameter samples, **832** one-parameter large-s samples, **14,735** primitive dyadic denominator tests, and Pell divergence. These validate algebraic formulas and arithmetic, **not** the global geometric theorem.
- Primary cited inputs: ABBR, *Lifting harmonic morphisms I*, Theorem 1.2 and Corollaries 4.18/4.28; Cais, *Canonical extensions of Néron models of Jacobians*; Faltings/Raynaud isogeny height; Wilms, *New explicit formulas for Faltings' delta-invariant*, Cor. 1.2; Silverman on Tate uniformization.
- GitHub: `codex/parshin-ramification` was at `c557f3c` when reviewed; Néron algebra interface in draft PR #52 remains outside that branch. This audit should be merged as **documentation/proof results**, not mislabeled as an end-to-end kernel check.

**Bottom line.** The important previously forgotten two-parameter theorem is mathematically reusable, the forward skeletal argument survives residue characteristic 2, and the method admits a new disjoint large-real-parameter band. The off-band global obstacle is precisely the unbounded **archimedean quotient modular term**, not an unresolved generic dyadic wild conductor correction. The ABC radical/point-height problem is independent and still open.
