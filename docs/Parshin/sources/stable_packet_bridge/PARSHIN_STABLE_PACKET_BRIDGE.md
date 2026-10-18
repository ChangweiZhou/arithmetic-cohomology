# Parshin–Petri research iteration: the actual stable-evaluation lattice at a hyperelliptic prime

**Date:** 9 October 2026, New York. **Target:** the original genus-three hyperelliptic height bound by **reduced nodes** (and the four weighted exponential radicals), not the auxiliary thickness inequality. **Repo checked:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification@45a18bb2ccd976` (`main@f1df98525e832`).

**Deliverable status.** Explicit algebraic local lattice comparison, a precise characteristic-five étaleness certificate, and a finite/complex Plücker compatibility theorem. Algebraic identities checked by SymPy; the complex norm regression checked independently with NumPy. The geometric identification uses ordinary finite-flat weighted-curve arguments explained here but **was not Lean-certified this turn**. No global Arakelov inequality, Vojta theorem, or radical lower bound is claimed.

## 1. Single change to the globally primitive packet

Let `rho` satisfy `rho^2-rho+1=0`; thus `rho` and `1-rho` are units in the Eisenstein integers. The double-conic family near its smooth hyperelliptic reduction is

\[
Q=XZ-Y^2,\quad G=X^4+Y^4+Z^4,\quad Q^2+s^2G=0.
\]

For the arithmetic test `a=5^{2m}`, take `s=5^m / sqrt(1+5^{2m})` over `Q_5(rho)`; its valuation is `m`. The stable weighted complete intersection is

\[
\mathscr C_s:\quad Q=sW,\qquad W^2=-G
\quad\text{in}\quad\mathbb P(1,1,1,2).
\]

**The weighted family is a smooth local stable model at five.** The special fibre is the double cover of the smooth conic `Q=0` given, after `X=u^2,Y=uv,Z=v^2`, by `W^2=-(u^8+u^4 v^4+v^8)`. The affine octic `u^8+u^4+1` has gcd `1` with its derivative over `F_5` (verified by exact finite-field Euclidean algorithm). Consequently the branch divisor is reduced, the double cover is smooth, and it has genus three. The complete intersection misses the sole singular point of the ambient weighted projective space; flatness and smoothness over the DVR follow from the local Jacobian/flat complete-intersection criterion. Weighted adjunction for degrees `(2,4)` in weights `(1,1,1,2)` gives `omega = O(1)`, hence `omega^2 = O(2)`. This directly realizes the stable canonical and bicanonical frames used below. No global arithmetic-Noether realization is claimed.

The original unit-centre projection `pi=[Y:X-rho Z]` is retained. However, replace the **three base fibres** `0,1,rho` by

\[
\boxed{b=0,\quad 1,\quad 1-\rho.}
\]

These three values have pairwise **unit** differences `1`, `1-rho`, `-rho`. The selected plane canonical and quadratic minors are still `1` and `-1`:

\[
(1-0)=1,\qquad (1-0)^2((1-\rho)-0)((1-\rho)-1)=-1.
\]

This replacement is necessary: **the former fibre `b=rho` meets the branch divisor of the hyperelliptic special fibre**, since `Res_z(Q_rho,G_rho)=0` over characteristic zero. The three revised fibres are *unbranched at the hyperelliptic limit*, including at residue characteristic five.

## 2. Exact finite étale certificate at five

Work on the affine chart `T=X-rho Z=1`, `Y=b`, `Z=z`, hence `X=1+rho z`. Put

\[
Q_b(z)=\rho z^2+z-b^2,\qquad
G_b(z)=(1+\rho z)^4+b^4+z^4.
\]

For the stable model the fibre algebra is

\[
B_{s,b}=R[z,W]/(Q_b-sW,\ W^2+G_b).
\]

Here `R` is a complete DVR over `Z_5[rho]`, with `s` in its maximal ideal. When `s=0`, the first equation is a *separable quadratic* in `z` and, at each of its two roots, the second equation is an *étale quadratic* in `W`. The exact certificates are:

| b | `Disc_z(Q_b)` | norm to Q | `Res_z(Q_b,G_b)` | norm to Q |
|---|---|---:|---|---:|
| 0 | 1 | 1 | 1 | 1 |
| 1 | 1+4rho | 21 | 3(9rho-10) | 819 |
| 1-rho | 5-4rho | 21 | -3(9rho+1) | 819 |

The norm integers `1,21,819` are **all prime to five**, and `2` is a five-adic unit. It follows that all **12 stable special-fibre points are geometrically distinct and unramified** after the indicated unramified splitting extension. The stable fibre algebra is finite étale of rank four on each chosen base fibre. This argument is geometric, not merely a numerical experiment: the displayed discriminants and resultants certify the Jacobian criterion.

## 3. Exact plane-to-stable algebra lattice and its elementary divisors

The *plane-model* fibre algebra is

\[
A_{s,b}=R[z]/(Q_b(z)^2+s^2G_b(z)).
\]

Its quartic leading coefficient is `rho^2(1-s^2)`, a DVR unit for `s` in the maximal ideal, and it has an integral basis `1,z,z^2,z^3`.

The stable algebra `B_{s,b}` has an integral basis `1,z,W,zW`. Modulo `s`, its defining equations are a monic quadratic in `z` and monic quadratic in `W`; it is étale of rank four. Finite generation follows from the monic quartic relation for `z` and the monic quadratic for `W`; Nakayama, together with generic rank four, promotes the indicated four generators to an integral basis. The generic-fibre map `A_{s,b} -> B_{s,b}` is an isomorphism after inverting `s` (since `W=Q_b/s`).

The relation

\[
 z^2=\rho^{-1}(b^2-z+sW)
\]

gives the **actual embedding** of the plane power basis into the stable one:

\[
J_b=\begin{pmatrix}
1&0&b^2/\rho&-b^2/\rho^2\\
0&1&-1/\rho&b^2/\rho+1/\rho^2\\
0&0&s/\rho&-s/\rho^2\\
0&0&0&s/\rho
\end{pmatrix},\qquad
\boxed{\det J_b=s^2/\rho^2.}
\]

The bottom-right block is `s` times an invertible matrix, so its elementary divisors are `1,1,s,s`. Thus

\[
\boxed{B_{s,b}/A_{s,b}\simeq(R/(s))^2.}
\]

For **all three fibres** (the entire degree-12 packet):

\[
\boxed{B_s/A_s\simeq(R/(s))^6,\qquad \det J_s=s^6/\rho^6=s^6.}
\]

In particular, the relative discriminants in these two integral bases satisfy the standard trace-Gram identity

\[
\boxed{\operatorname{disc}(A_s)=s^{12}\operatorname{disc}(B_s).}
\]

Since `B_s` is étale, its discriminant is a five-adic unit. Therefore the *plane* auxiliary discriminant has valuation **`12 v_5(s)`**, and **every bit of it is the square of the explicit integral-lattice index**. No parasitic discriminant is being silently deleted.

## 4. The genuine Petri contact is one, not six, lattice units

Use the canonical frame `(T,U,V)` and the stable bicanonical frame

\[
(T^2,TU,U^2,TV,UV,W).
\]

The plane quadratic frame is `(T^2,TU,U^2,TV,UV,V^2)`. Since

\[
Q=TV+\rho V^2-U^2=sW,
\quad V^2=\rho^{-1}(U^2-TV+sW),
\]

the six-by-six frame transition `M_s` has

\[
\boxed{\det M_s=s/\rho.}
\]

Let `E_{2,st}^B` be the 12-by-6 stable bicanonical evaluation map into the **stable** degree-12 algebra. Modulo the maximal ideal of `R`, it has full rank six:

* restriction of the five conic quadratics is `H^0(Q,O_Q(2))`, of dimension five, and evaluations at six pairwise distinct points on the conic span its dual;
* the last section `W` separates the two sheets of the hyperelliptic cover at every unbranched point (char five is not two).

Therefore `I_6(E_{2,st}^B)=R`. The *plane quadratic evaluation on that same stable algebra* is

\[
E_{2,pl}^B=E_{2,st}^B M_s.
\]

By the exact Plücker-content identity already present in the repository,

\[
\boxed{I_6(E_{2,pl}^B)=(s),\qquad I_6(E_{2,st}^B)=R.}
\]

The Petri matrix in these frames is the same `M_s` up to unit operations; its cokernel is `R/(s)`. Hence

\[
\boxed{\operatorname{Ind}_{5}(C_{5^{2m}})=v_5(s)=m.}
\]

Meanwhile, the **old** plane packet evaluated into `A_s`, not `B_s`, and was primitive: `I_6(E_{2,pl}^{A})=R`. There is no contradiction: the target lattices `A_s` and `B_s` differ by `(R/(s))^6`. This exact target correction was absent from the preceding `UnitCentre` and `CompactPlucker` conclusions.

## 5. Exact complex Plücker comparison at a smooth hyperelliptic limit

Equip each geometric evaluation row at `(T,U,V)=(1,b,z)` with the same positive Fubini--Study denominator `u=(1+|b|^2+|z|^2)^{1/2}`, using `u` for canonical and `u^2` for bicanonical. For `s != 0`, the stable and plane evaluations are linked *columnwise* by `M_s`, so exterior powers satisfy

\[
\boxed{\mathsf P(E_{2,pl}^B(s))=|s|\,\mathsf P(E_{2,st}^B(s)),}
\]

as `|rho|=1`. At `s=0`, all 12 stable points are distinct and both `E_1^B(0)` and `E_{2,st}^B(0)` have full column rank. Hence

\[
\boxed{\lim_{s\to0}\frac{\mathsf P(E_{2,pl}^B(s))}{|s|\mathsf P(E_1^B(s))^4}
=\frac{\mathsf P(E_{2,st}^B(0))}{\mathsf P(E_1^B(0))^4}>0.}
\]

This is a **paper-level proof of an exact order-one analytic vanishing** rather than a guess based on a symbolic discriminant. In the chosen row metrics and column frames, the numerical limit is approximately `0.00125432191478`. The independently calculated ratios at `s=0.2,0.1,0.05,0.02` tend to this value, while the exact ratio `P(E_plane,2)/P(E_stable,2)` is `|s|` to numerical precision.

As in the previous iteration, this positive constant depends on coordinate row metrics. The genuinely Hodge/Quillen-normalized Arakelov section must still be constructed; coordinate Fubini--Study positivity is not a universal lower bound for the **actual** metric.

## 6. What this does and does not achieve toward the original question

### Actual new mechanism

In one **single fixed packet**, we have now identified the previously missing three-way comparison:

| Source of apparent cost | Exact valuation at `s=5^m` | Mechanism |
|---|---:|---|
| plane-vs-stable degree-12 evaluation algebra lattice | `6m` | six generators `W,zW` across three fibres |
| relative trace discriminant (plane vs stable) | `12m` | square of the lattice determinant |
| plane bicanonical vs stable bicanonical evaluation on same lattice | `m` | `det Petri=s/rho` |
| stable bicanonical evaluation | `0` | fibre is finite étale, full column rank |
| geometric `delta` boundary at the hyperelliptic prime | `0` | smooth hyperelliptic special fibre |

This concretely reconciles **UnitCentre**, **PetriTraceDuality**, **CompactPlucker**, and the Horikawa/Petri local index. The key distinction is that *one* Petri factor `s` is geometrically intrinsic, while the six auxiliary `s` factors in the fibre algebra are projection/basis artifacts.

### Remaining barrier

There is still no inequality forcing the finite hyperelliptic contact `m log 5` to be paid by **reduced nodes at other primes** or an allowed archimedean/field term. The calculation is local and a compatibility theorem, not a global bound. It does, however, eliminate the feared unidentified five-adic packet transition for this explicit family.

### The next sharply defined theorem

Reuse this explicit comparison on the **global** 12-point packet and prove a full adelic arithmetic degree comparison, with the local `s^6` and `s^12` corrections at the hyperelliptic place and codifferent corrections at every parasitic ramification prime. Then compare the signed sum with the *reduced* nodal budget. Stop if the resulting expression merely reproduces the Petri/Noether identity without a new one-sided inequality.

## 7. GitHub and verification

Read GitHub head `45a18bb2ccd976`, including `CompactPlucker` (`c95d242`) and `PicardFittingBridge` (`45a18bb`). The new proof is **not** in GitHub, and no repository mutation or fresh Lean kernel build occurred this turn. `verify_stable_packet_bridge.py` reproduces the exact matrix and resultant identities and numerical wedge limit. `verification_receipt.json` records the results and scope. A Lean follow-up should construct an actual scheme-theoretic finite étale `B_{s,b}` first, then prove the displayed matrix, its cokernel, and the two Plücker ideals without supplying them as hypotheses.
