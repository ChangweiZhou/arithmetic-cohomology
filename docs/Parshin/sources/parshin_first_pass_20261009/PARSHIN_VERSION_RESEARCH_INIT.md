# Picard XL-A–XL-H retrospective and the first Parshin-version theorem

**Research checkpoint:** 9 October 2026 (US Eastern).  
**Repository inspected:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification`, GitHub head `65f77701d70643a3378ee5ab63194118b210ac40` during this audit.  
**Scope:** The original Parshin reduced-node arithmetic BMY programme. Robin de Jong's genus-three modular-form and special divisor formulae are **not used**.

## Executive verdict

The Picard pencil calculation is a successful *calibration of the local coefficient-three mechanism*. The tame blowup/normalization, nodal cotangent defect, three Hodge differentials, two divided bicanonical sections, Petri cokernel and the explicit ninth-power Hodge section form a coherent paper-level proof strategy. The codified algebraic modules and their kernel audits do **not** amount to an end-to-end Lean construction of the proper stable Scheme and metrized determinant/Deligne objects. The mathematician's remaining responsibilities are: (i) a referee-grade proof of global normalization and excellent completion/descent, including the unit-root étale descent; (ii) full sheaf-level Hodge and bicanonical base-change and integral norm compatibility, including the wild prime 3; (iii) crepant comparison of stable A_{n-1} nodes to the regular semistable Arakelov surface; and (iv) common normalizations of the rational sections, their Deligne metric and the Faltings delta invariant. These are real proof obligations but do not currently require a new local identity.

The reduced-node Parshin inequality **requires genuinely new global arithmetic estimates**; it is not the same theorem as the Picard thickness result.

## 1. Internal mechanism recovered from the Picard family

For `C_t: y^3=x^4+x+t`, `t>0`, `3∤t`, put `Δ_t=256t^3−27` and `D=D_thick=(1/6)log Δ_t`. At tame places, after semistable extension the special fibre has a genus-two component and an elliptic tail, meeting at one separating node `UV=s` of thickness `n=v_R(s)`.

* The integral Hodge basis has determinant `Θ=s Ω`, hence `ord Ω=−n` when measured against that basis.
* `ord Δ=6n`, so `Σ=3^(−18) Δ² Ω^9` has `ord Σ=12n−9n=3n`. At 3 the previously computed `Ω=9 Ω_good` cancels the scalar `3^(−18)` and gives order zero when `3∤t`.
* The two divided mixed bicanonical sections give the **geometric** Petri multiplication Smith matrix `diag(1,1,1,1,s,s)` after the actual sheaf bases are constructed. Its cokernel has length `2n`.
* The nodal canonical map `Ω¹→ω` has cokernel `R/(s)`, length `n`. Thus `3n=2n+n` is simultaneously an explicit Hodge-discriminant count and a Petri-plus-cotangent count.
* By the **general** determinant-of-cohomology definition of the Deligne pairing and relative duality, for `E=f_*ω`, `F=f_*ω²`, the Petri determinant defines an intrinsic line map `j_ν:(det E)^3→〈ω,ω〉`. Its order at the Picard node is `2n`. Composing `j_ν^⊗3` with `Σ` gives a section `Ψ` of `〈ω,ω〉^⊗3`, of order `9n`. If the actual model and metrized line are supplied, arithmetic degree yields `3W=9D−log ||Ψ||` (up to a fixed convention constant) and therefore `W−3(D+δ_F)=O(1)` by compactness of `Y³=X⁴+1+εX`, `ε=t^(−3/4)`.

**Mathematical boundary:** the finite quotient-ring, grading and tensor identities have been checked; the actual global Scheme, sheaf pushforwards and metrics remain geometric producers rather than theorems obtained merely from an abstract six-coordinate model. In particular a priori equality of the **annihilator** ideals is not a proof of a general global **Fitting** identity. The intrinsic `j_ν` line map avoids that diversion.

## 2. Parshin's actual arithmetic target

In *On the application of ramified coverings in the theory of Diophantine equations*, Math. USSR-Sb. 66 (1990), printed pp. 251–252, Parshin distinguishes the thick count of nodes on a regular semistable resolution from `δ'_v`, the number remaining after contraction of the `(-2)` chains. His equation (10), after normalizing by `[L:Q]`, has the form

`W ≤ c1 (R_red + δ_arch) + c2 (2g−2) d_L + c3`, with `d_L=log |Disc(L/Q)|/[L:Q]`.

For genus three, `2g−2=4`. The idealized coefficient in equation (9) is `c1=3`, whereas equation (10) asks for unspecified absolute coefficients `c1,c2,c3`. In our Picard family there is one rational geometric contracted node over each semistable place above a prime dividing `Δ_t` and no other bad nodes, once the actual stable reduction has been established.

## 3. NEW: arithmetic different and contracted-node complement

Let `L/Q` have degree `N`. Fix a rational prime `p` such that the stable geometric fibre has exactly `m_p` nodes, all rational over every residue field at `w|p`, and that contraction of exceptional `(-2)` curves leaves these `m_p` nodes. For each `w|p`, denote by `e_w`, `f_w` the ramification and residue degrees, and by `a_w` the **different exponent** in the `L_w` valuation. Recall the standard identities

`Σ_{w|p} e_w f_w=N`, `a_w≥e_w−1`, and `a_w=e_w−1` for tame extensions.

Normalize local contributions by `[L:Q]` and use `log Nw=f_w log p`:

* `R_p=(m_p/N) Σ_{w|p} f_w log p`;
* `d_{L,p}=(1/N) Σ_{w|p} f_w a_w log p`;
* `S_{L,p}^{wild}=(1/N)Σ_{w|p} f_w(a_w−e_w+1) log p ≥0`.

A direct substitution proves the **ramification–conductor complement theorem**

\[
\boxed{R_p+m_p d_{L,p}=m_p\log p+m_p S_{L,p}^{wild}.}\tag{3.1}
\]

For a *tame* prime the wild excess vanishes, and `R_p+m_p d_{L,p}=m_p log p` regardless of the ramification indices, residue degrees, or whether `L/Q` is Galois. This is an exact identity, not an inequality and not a conjecture.

For the Picard pencil `m_p=1` at `p|Δ_t`, define `d_L^{bad}=Σ_{p|Δ_t}d_{L,p}`, `d_L^{other}=d_L−d_L^{bad}`, `S_L^{wild}=Σ_{p|Δ_t} S_{L,p}^{wild}` and `rad Δ_t=∏_{p|Δ_t}p`. Summing (3.1) yields

\[
\boxed{R_{red}=\log\operatorname{rad}(\Delta_t)-d_L^{bad}+S_L^{wild}.}\tag{3.2}
\]

Hence the former thickness–reduced gap is not an arbitrary collection of local anomalies:

\[
\boxed{D-R_{red}=\tfrac16\log\Delta_t-\log\operatorname{rad}(\Delta_t)+d_L^{bad}-S_L^{wild}.}\tag{3.3}
\]

The correction at wild ramification is **minus** the nonnegative wild excess. If all bad `p≥5` are tame, `S_L^{wild}=0`.

## 4. NEW: exact Parshin-defect reduction

Assume the previously derived **same-metric Picard thick identity** has been realized on actual Arakelov surfaces; let

`A(t)=W_Ar(C_t)−3(D_thick(C_t)+δ_F(C_t))`.

The Picard analysis predicts `A(t)=O(1)` (and convergence), but this remains conditional on the final global geometric/metric comparisons. Define the genus-three Parshin defect, omitting the additive `c3`,

`P_{c1,c2}(t,L)=W_Ar−c1(R_red+δ_F)−4 c2 d_L`.

The identity `W=3D+3δ_F+A` and (3.2) yield, without approximation,

\[
\boxed{\begin{aligned}
P_{c_1,c_2}(t,L)
={}&A(t)+(3-c_1)\delta_F(C_t)
+\tfrac12\log\Delta_t-c_1\log\operatorname{rad}(\Delta_t)\\
&+(c_1-4c_2)d_L^{bad}-c_1S_L^{wild}-4c_2 d_L^{other}.
\end{aligned}}\tag{4.1}
\]

At the balanced test coefficients `c1=3`, `c2=3/4`, with tame bad places,

\[
\boxed{P_{3,3/4}(t,L)=A(t)+\tfrac12\log\Delta_t-3\log\operatorname{rad}(\Delta_t)-3d_L^{other}.}\tag{4.2}
\]

Thus the coefficient of the *bad-prime field discriminant cancels exactly*. For an **economical semistable field** with uniformly bounded `d_L^{other}`, the Picard restriction of the balanced Parshin statement is equivalent, up to absolute multiplicative constants, to

\[
\boxed{\Delta_t\ \ll\ \operatorname{rad}(\Delta_t)^6.}\tag{4.3}
\]

This is a **conditional equivalence**, not a proof of (4.3) or of Parshin's conjecture. It is a single-polynomial radical inequality, **not** automatically the full abc conjecture. At other coefficients (4.1) retains the indispensable ramification-different term.

The exact formula also proves a genuine *local-method barrier*: at `k_p=v_pΔ_t=6m` a semistable model can have `e_w=1` and thickness `m`; the reduced cost at that place is one node and the local field-discriminant cost can be zero. Therefore no place-by-place comparison with a fixed coefficient can dominate unbounded thickness. Any proof of the original Parshin form must use **global correlations between different primes**, not only a more exact local Petri matrix.

## 5. Economical global stabilizing field: explicit candidate

Let `r_1,...,r_4` be the roots of `x⁴+x+t`, and let `M_t` be its splitting field. Define

\[
L_t=\mathbb Q\Bigl(r_1,\ldots,r_4,\zeta_3,
\sqrt[3]{(r_i-r_j)/2}\ (1\le i<j\le4),
\sqrt[3]{2},\sqrt[8]{3}\Bigr).
\]

All radicals are taken in a common algebraic closure. Basic degree counting gives

`[L_t:Q] ≤ 24·2·3^6·3·8 = 839808`.

**Unconditional arithmetic properties:** the splitting field is unramified outside primes dividing the quartic discriminant `Δ_t`. For `p≥5` not dividing `Δ_t`, all root differences are units and the displayed Kummer adjunctions are étale because their derivatives are units; so `L_t` is unramified at such `p`. At `p≥5` dividing `Δ_t`, its local ramification is tame because the degree of its Galois closure has only `2` and `3` as prime divisors. Thus, outside the set `{2,3} ∪ supp(Δ_t)`, the extension is unramified and all bad primes `p≥5` are tame. The local degrees at 2 and 3 are bounded uniformly by 839808; the finiteness theorem for extensions of `Q_p` of bounded degree gives

\[\boxed{d_{L_t}^{other}=O(1)}\]

when `d^{other}` comprises only `p=2,3`. The bound is not claimed effective in this note.

**Geometric stabilization gate:** if the paper-level XL-B–XL-E normalizations/gluing work as proved, then at each colliding pair `(r_i,r_j)` take `s³=(r_i-r_j)/2`; it satisfies `s⁶=d` in the factorization `((z²-d)H(z))`. This supplies the tame stable smoothing without an additional ramified extension. The local cube-root unit `γ³=(1-q²)H(z)` can be installed *étale-locally* for checking smoothness/normality; one must descend the resulting geometry rather than unnecessarily adjoining roots of arbitrary unit combinations globally (which could introduce new ramified primes). The fixed `√[3]{2}, √[8]{3}` handle the previous wild good-reduction chart at 3 for `3∤t`. Proving this specific `L_t` globally supports the proper stable Picard model is an **explicit acceptance gate**, not presently a Lean theorem.

## 6. Generalized mechanism beyond Picard

At a stable genus-`g` fibre with `m_p` geometrically rational reduced nodes, the same number-field calculation gives (3.1). Thus a field-discriminant coefficient `(2g−2)c2` compensates the loss of reduced-node cost under arbitrary further tame ramification provided

\[(2g-2)c_2\ge c_1m_p.\]

The combinatorial bound `m_p≤3g−3` shows the uniform sufficient *base-change monotonicity* threshold `c2≥(3/2)c1`, independent of genus. This is **only a monotonicity statement**, not the global arithmetic BMY inequality.

The Petri part does not generalize without modification. For genus `g`, `rank Sym²E−rank f_*ω²=(g−2)(g−3)/2`. Only at `g=3` (also `g=2`) do the ranks match. For nonhyperelliptic generic curves of genus `g≥4`, let `K_2=ker(Sym²E→f_*ω²)`, generically of that rank; a determinant-complex argument gives the **algebraic** line relation

\[
\langle\omega,\omega\rangle\simeq
(\det E)^{\otimes g}\otimes(\det K_2)^{-1}\otimes\mathcal O(I_{Petri}),
\]

under the actual generic surjectivity and base-change hypotheses. The additional syzygy determinant `det K_2` is a new global cost. Hyperelliptic genus-three curves also require a separate path, because their generic quadratic multiplication is not an isomorphism. Moreover, for unbounded moduli, the archimedean metric terms are not automatically bounded by compactness. These are genuine mathematical generalization gaps.

## 7. Acceptance plan for Parshin version

**P0 (field + cost, new):** prove the extension `L_t` is semistabilizing without extra bad primes, instantiate different exponents and the local complement identity (3.1) as real arithmetic invariants, not just floating-weight sums.

**P1 (arithmetical radical estimate, genuinely new):** test the precise bound (4.1), beginning with `c1=3, c2=3/4`. It is not legitimate to replace it by the thick bound. Identify whether (4.3), or a weaker coefficient pair, follows from available diophantine inputs; if not, record it as an explicit conjectural obstruction.

**P2 (larger families):** extend the actual geometric Petri determinant complexes to nonhyperelliptic genus >=4 and measure `det K_2`; treat hyperelliptic genus three separately. Do not claim universal genus-three BMY from the Picard calibration.

**P3 (archimedean/geometric):** establish the global same-metric Deligne pairing, ordinary-versus-admissible correction, base-change and analytic control when the complex fibres move outside compact moduli.

*No new full Lean kernel build or general inequality is claimed in this checkpoint.* The companion script verifies the local rational arithmetic with exact fractions, not the geometric inputs or the radical bound.

## Primary sources

1. A. N. Parshin, *On the application of ramified coverings in the theory of Diophantine equations*, Math. USSR-Sb. 66 (1990), pp. 249–264, especially printed pp. 251–252, eqs. (9)–(10). https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&option_lang=rus&paperid=1608&what=fullteng
2. L. Moret-Bailly, *Hauteurs et classes de Chern sur les surfaces arithmétiques*, Astérisque 183 (1990), pp. 37–58. https://smf.emath.fr/node/41935. His discussion explains the Diophantine strength of weakened arithmetic BMY assumptions; no unproved consequence is imported here.
3. Standard local number-field theory of the different and tame ramification; general determinant-of-cohomology and Deligne pairing, not special genus-three modular-form results.

## 8. Relationship with the concurrently formalized fixed-S / moving-prime project

The shared `codex/parshin-ramification` branch advanced during this review to `df79226a235fc65cb719df8ee4683df8782bccb5`, *Formalize fixed-prime excess formulas and conditional Yu reduction*. Its `FixedSExcess` checkpoint verifies six resultants, moving-prime separation, exact 2- and 3-adic exceptional terms and a conditional application of Yu's fixed-prime logarithmic-form bound. It **does not prove** the needed one-sided saving for the moving-prime radical excess. The note's open gate is a positive saving `E_N <= (13 log 5−eta)N+O(log(N+2))`. This is a second, independent demonstration of the global arithmetic frontier identified by equations (3.1)–(4.2). It should be kept distinct from the Picard polynomial `Δ_t`; no equality between the four-factor Frey/K4 packet and `Δ_t` is asserted.
