# Vojta covering trick versus the genus-three thickness obstruction


> **Substantial refinement, 11 October 2026:** The proposed degree-two étale cover / Prym–Petri experiment has now been worked out at the smooth hyperelliptic genus-three point. See the companion [complete 28/35 classification, canonical quadrics, Prym codifferential, and signed Noether transfer gate](PRYM_PETRI_ETALE_DOUBLE_COVER_TEST_2026-10-11.md).
>
> There are **28** two-torsion covers of branch-partition type \(2+6\), whose genus-five covering curves **remain hyperelliptic**; their Prym first derivative is blind to the original hyperelliptic normal. The **35** balanced \(4+4\) covers have **nonhyperelliptic, nontrigonal genus-five** canonical curves, but the mixed Prym differential is \((dx)^2/y\), precisely the one missing genus-three Petri quadratic. In appropriate smooth framed local charts the Prym splitting coordinate is a unit times the original Petri transverse coordinate: the new Prym theta curve can **repackage deep Petri contact as genus-two separating-node thickness**, rather than suppress it. This is a strong negative result for the suggested *first-order independent Prym signal*, not a disproof of every global Vojta covering descent.
>
> A quantitative **Hodge** transfer exists: \(J(\widetilde C)\) is degree-32 isogenous to \(J(C)\times P\); subtraction of arithmetic Noether gives \(W_3=W_5+(T_5-T_3)-12h_F(P)+O(1)\), with the exact isogeny and genus-normalization constants retained in the companion note. Under a *hypothetical independently proven* \(W_5\le3T_5+O(1)\), an additional sufficient condition is \(T_5-T_3\le3h_F(P)+O(1)\). **This signed comparison is the missing global step, not the existence of a comparison formula.**
>
> The original note below remains relevant to the *different* problem of removing full node-thickness multiplicities in favor of reduced conductor/radical counting. The genus-three Petri contact problem and the truncated-counting thickness problem must not be conflated.


**Research note — 2026-10-11.** Repository: `ChangweiZhou/arithmetic-cohomology`, branch `codex/parshin-branch`. This note records a **research assessment**, not a new theorem on arithmetic BMY, a Lean formalization, or a completed Vojta descent. No proof by authority is intended. Every conditional step below is identified.

## 0. Verdict

A Vojta-style ramified covering argument is relevant to the **reduced-node / radical** problem, but the presently developed genus-three machinery **does not remove full stable node thickness**. Geometric ramification of a covering morphism does not force ramification in the lifted number field. The missing ingredient is a **global arithmetic estimate** coupling truncated counting, point-field discriminants, and actual heights; it is not another placewise stable-node computation.

Two different cover ideas must be kept apart:

1. Covers used to equalize local vanishing weights (the classical covering-trick role in auxiliary-section arguments) can help organize Petri/jet calculations, but do not themselves truncate the node contribution.
2. High-ramification covers used for Vojta-style **truncated counting plus discriminant descent** are closer to the target. In the existing FermatVojta formalization the decisive numerical descent consumes a **conjectural** field-Vojta input and several unconstructed geometric/arithmetic comparisons. Nothing there is an unconditional genus-three BMY upper bound.

The best first target is the **Picard pencil**. A successful cover argument should produce a non-circular radical estimate for its actual discriminant; only then attempt the general genus-three Arakelov metric comparison.

## 1. Frozen target and metric convention

Let `C/K` be a smooth geometrically connected genus-three curve admitting semistable reduction after a finite extension. Normalize all finite-place sums by the number-field degree. Let

- `D_0(C)` = full, multiplicity-weighted smoothing thickness of nonseparating nodes;
- `D_1(C)` = full, multiplicity-weighted smoothing thickness of separating nodes;
- `R_red(C)` = a contracted/reduced-node count (convention and base field must be declared);
- `W(C)=<omega_Ar,omega_Ar>` = self-intersection with the **ordinary Arakelov metric**;
- `d_L=log|Disc(L/Q)|/[L:Q]` = normalized field discriminant for a specified extension `L`.

The known Arakelov/admissible comparison is

```text
W(C) = A(C) + E_fin(C),
A(C) = <omega_a,omega_a>,
E_fin(C) = (1/[K:Q]) sum_{v finite} epsilon(Gamma_v) log(Nv).
```

In particular `E_fin` is **not** an `O(1)` error and does not vanish on separating trees. For a genus-one/genus-two separating node of metric length `ell`, `epsilon=5 ell/3` and `epsilon+4 phi/7=17 ell/7`, even though the toric cycle space is zero. A purely toric-cover/period-Gram argument cannot control the desired `W` merely by bounding the Jacobian's tropical monodromy.

The corrected genus-three identity (under the stated Zhang/de Jong geometric comparisons) is

```text
W = (4/7)(G + Phi_infty) + B_fin,
B_fin = (1/[K:Q]) sum_{v finite} (epsilon_v + (4/7)phi_v) log(Nv),
```

with `G` the normalized Gross–Schoen height term. A signed global upper bound for `G+Phi_infty` is missing for unrestricted genus-three curves. **Do not substitute `A` for `W` in any cover transport.**

For context, the separate Ciani elliptic-quotient mechanism supplies a *paper-level, geometric-input-dependent*, full-parameter rational-family thickness estimate `W+D_1 <= 2D_0+192` in the specified two-parameter family. It still uses **full** thickness and depends on genuine elliptic quotients/degree-eight isogeny; the quotient diagrams are not available for generic genus-three Jacobians.

## 2. Immediate local obstruction: covers do not automatically truncate thickness

A stable smoothing with thickness `m` is modeled formally by

```text
xy = pi^m.
```

After a field extension with ramification index `e`, it becomes `xy=u^(em)` up to a unit. Once all places are combined and the invariant is normalized by the extension degree, the total full-thickness contribution is unchanged. **Base change alone cannot remove thickness.**

For a high-ramification point cover locally described by `z^n=t`, the FermatVojta local bookkeeping retains the three distinct quantities

```text
n    = geometric boundary multiplicity,
e_w  = ramification index of the lifted number field,
s_w  = contact order of the lifted point,
m_v  = original contact order,

n*s_w = e_w*m_v.
```

There is no general identity `e_w=n`. Indeed, in a characteristic-zero DVR, take `t=pi^(n*k)`. The root `z=pi^k` already lies in the original field, giving an unramified point lift (`e_w=1`) with `s_w=k`, arbitrarily large. Thus the cover can have geometric ramification order `n` while paying **zero** new relative field-discriminant cost for a highly tangent point.

Consequently, any descent claiming that branch multiplicity is automatically absorbed by `d(L/K)` is false. The problem must be resolved by a **global** inequality or a genuinely constrained family of arithmetic lifts, not by a placewise ramification identity.

There is a second geometric obstruction: for a degree-`n` cover `Y -> C` of a genus-three curve, Riemann–Hurwitz gives

```text
2*g(Y)-2 = 4*n + deg(R_{Y/C}),
g(Y) = 2*n + 1 + deg(R_{Y/C})/2.
```

So the covered curve is usually **not genus three**. A genus-three BMY statement cannot simply be applied upstairs and divided by the degree. The intrinsic Arakelov metric upstairs also differs from the pulled-back base metric. The existing Prym common-cover research explicitly leaves that anomaly and the global multiplication-kernel degree comparison unproved.

## 3. What the repository already establishes conditionally

### 3.1 FermatVojta: a correct arithmetic ledger, not the missing global theorem

`docs/Parshin/FermatVojta/FORMALIZATION.md` records the normalized truncated-count/different comparison, with its geometric and number-field realizations retained as inputs:

```text
N_up^(1) + d_up
    <= N_base^(1) + d_base + h_D/n + C_global + C_count/n.
```

After adding a **conjectural** field-Vojta inequality, the conditional numerical consumer obtains an `abc`-shaped inequality with coefficient `1-3/n-epsilon`. The report explicitly does **not** construct projective covers, bounded-degree arithmetic lifts, the necessary height comparison or the wild-place uniform corrections. It does not establish an unconditional arithmetic BMY or general thickness elimination.

### 3.2 Picard: the reduced-node obstruction is an explicit radical defect

For `C_t: y^3=x^4+x+t`, `Delta_t=256t^3-27>0`, with the Picard semistable-model/metric hypotheses from the existing research, the full-thickness calibration is

```text
D_thick(C_t) = (1/6) log Delta_t.
```

The existing tame ramification-conductor complement gives (at a rational prime `p` with `m_p` geometrically rational contracted nodes)

```text
R_p + m_p*d_{L,p} = m_p*log p + m_p*S_{L,p}^wild,
```

and for one Picard node per bad prime,

```text
R_red = log rad(Delta_t) - d_L^bad + S_L^wild.
```

In the balanced coefficients `c_1=3`, `c_2=3/4` (hence a `4c_2 d_L=3d_L` correction in genus three), the explicitly derived defect identity is

```text
P_{3,3/4}(t,L)
 = A_Picard(t) + (1/2)log Delta_t
   - 3 log rad(Delta_t) - 3 d_L^other
```

at tame bad primes, with `A_Picard=W-3(D_thick+delta_F)`. Assuming the global Picard metric comparison supplies `A_Picard=O(1)` and an economical stabilizing field has `d_L^other=O(1)`, the balanced reduced-node upper bound is equivalent up to constants to

```text
log Delta_t <= 6 log rad(Delta_t) + O(1),
i.e. Delta_t << rad(Delta_t)^6.
```

This is **a conditional equivalence**, not a proof of the radical bound. For an unramified thick node, the reduced count remains one while the thickness is arbitrarily large: the local ledger cannot close the inequality without a global correlation.

The proposed economical stabilizing field is a concrete candidate in the ramification-complement note; its global stable-model realization remains an explicit acceptance gate.

### 3.3 General genus three: still a signed-height barrier

The corrected Arakelov reduction keeps the genuine positive finite graph cost. In particular, a sufficient (not established) condition for `W <= 3(D_0+D_1)+O(1)` is

```text
G + Phi_infty <= (29/8)D_0 + D_1 + O(1).
```

Neither qualitative bigness nor a lower bound for point heights on a dense open subset implies this upper bound for all prescribed curves. The Yuan–DGH thickness audit further shows that the naive universal moduli-class nefness shortcut fails on smooth complete families; finite covers do not repair the sign of those degrees. This does not refute the **fixed-number-field** target, but rules out an unrestricted geometric positivity replacement.

## 4. A function-field radical sanity check (elementary proof)

This is a genuinely available small lemma, not an arithmetic-number-field theorem. Let `k` be any characteristic-zero field, let `u(T) in k[T]` have degree `d>=1`, and set

```text
F(T)=256*u(T)^3-27.
```

Then `deg(F)=3d`, `gcd(F,u)=1` and `F'=768*u^2*u'`. Hence `gcd(F,F')=gcd(F,u')` up to units and

```text
deg gcd(F,F') <= deg u' = d-1.
```

By the squarefree/radical formula,

```text
deg rad(F) = deg(F)-deg gcd(F,F')
           >= 3d-(d-1)=2d+1.
```

In particular `deg F <= (3/2)deg rad F`. The function-field derivative prevents large aggregate multiplicity without correspondingly large reduced support. The analogous integer polynomial discriminant has **no derivative-based number-field proof**. The point of this test is to identify the type of *global radical compensation* a Vojta mechanism would need to recover, not to claim an `abc` result.

## 5. Proposed next theorem and falsification tests

**First research target (Picard, conditional-cover producer):** Construct a fixed geometric ramified covering / arithmetic lift framework which, together with a clearly stated Vojta-type height hypothesis (if needed), yields a genuine global bound

```text
(1/2) log Delta_t - 3 log rad(Delta_t) <= O(1)
```

for all allowed `t`, with no assumption of that inequality smuggled into the cover-comparison or error terms. Equivalently test `Delta_t << rad(Delta_t)^6`. For an unconditional result the Vojta conjectural hypothesis must be replaced by a proved arithmetic input.

**Required audit gates, in order:**

1. Specify an actual morphism of projective curves/relative models, degree, branch divisor and arithmetic point lifts; do not use affine root counts as bounded-degree lift theorems.
2. At each finite place keep `n`, `e_w`, `f_w`, `s_w`, full thickness, reduced count and the actual different distinct. Check unramified high-contact lifts `t=pi^(nk)` and wildly ramified places; do not assume wild corrections uniformly bounded because only finitely many primes are excluded.
3. Derive the global **truncated-count plus field-discriminant** comparison with exact constants and quantifiers. Verify no cyclic use of the intended radical/BMY estimate and distinguish conjectural field Vojta from a theorem.
4. Transport any resulting estimate to the **ordinary** Arakelov self-intersection, including the epsilon correction, the archimedean Hodge/Quillen term and changes of genus/intrinsic metric under covering.
5. Only if the Picard producer survives should one attempt Ciani (using actual quotient switching) or unrestricted genus-three curves. On generic curves an independent global Gross–Schoen/Ceresa-height upper bound or equivalent signed compensation remains necessary.

**Stop condition:** If the cover construction produces only a local multiplicity identity, or its global comparison presupposes the radical estimate or a genus-three BMY inequality, it has **not** removed thickness. Keep it as a conditional comparator, not a solved milestone.

## 6. Existing repository sources

All paths below refer to this branch, except where indicated:

- [FermatVojta/FORMALIZATION.md](FermatVojta/FORMALIZATION.md): local contact/different bookkeeping and conditional field-Vojta descent.
- [PARSHIN_VERSION_RAMIFICATION_COMPLEMENT_2026-10-09.md](PARSHIN_VERSION_RAMIFICATION_COMPLEMENT_2026-10-09.md): Picard tame complement, discriminant defect and economical stabilizing-field candidate.
- [PICARD_THICKNESS_CANONICAL_THEOREM.md](PICARD_THICKNESS_CANONICAL_THEOREM.md): Picard full-thickness calibration and remaining global scheme/metric gates.
- [GENUS3_CORRECTED_UPPER_BOUND_2026-10-10.md](GENUS3_CORRECTED_UPPER_BOUND_2026-10-10.md): correct ordinary Arakelov metric, signed Gross–Schoen gap and graph ledger.
- [ERRATUM_OMEGA_AR_VS_OMEGA_ADMISSIBLE.md](ERRATUM_OMEGA_AR_VS_OMEGA_ADMISSIBLE.md): explicit separating-node epsilon obstruction to toric shortcuts.
- [YUAN_DGH_THICKNESS_AUDIT_2026-10-10.md](YUAN_DGH_THICKNESS_AUDIT_2026-10-10.md): actual limitations of bigness/height comparisons.
- [CIANI_SKELETAL_AUDIT_2026-10-10.md](CIANI_SKELETAL_AUDIT_2026-10-10.md): elliptic quotient skeleton and metric mechanism, conditional geometry boundary.
- [PrymCoverResearch/FORMALIZATION.md](PrymCoverResearch/FORMALIZATION.md): common-cover graph calculations and outstanding intrinsic-metric/degree comparisons.
- [Ciani full-parameter note, ramification branch](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/sources/ciani_full_parameter_thickness_20261010/CIANI_FULL_PARAMETER_THICKNESS.md): conditional paper-level all-rational-parameter thickness bound and quotient switching.

**No Lean build is claimed for this note. No actual genus-three BMY, reduced-node Parshin inequality or unconditional Vojta application is claimed.**
