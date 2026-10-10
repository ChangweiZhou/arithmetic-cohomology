# Picard XL-C — An exact tangent-derivation and tame Hodge-lattice candidate

2026-10-09. Baseline: `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification`, commit `c83beb8da1c6f4a41a83b8e73be83a8e0ab4a6d1`.

## Scope and status

This report derives a *new exact polynomial tangent-derivation certificate* on the proposed Picard node normalization and, **conditional on the globally constructed stable model**, a Hodge-lattice basis and exact determinant index. The polynomial identities were checked independently by `verify_xlc.py`. The attached Lean file is an **uncompiled candidate**, not a kernel-verified scheme or sheaf proof. Codex's XLB2 audit still explicitly lists normalization, localized quotient-ring gluing, properness, flatness, nodal charts, genera, relative dualizing, and Hodge-pushforward as unfinished.

## Geometric setting

Let `R` be a complete DVR of residue characteristic `p >= 5`, and let the quartic factor after unramified extension as

    f(x) = (z^2 - d) H(z),       z = x - r,
    H(z) = z^2 + alpha*z + beta,   beta in R^×, disc(H) in R^×.

Let `s^6 = d` after a tame extension. Denote `q = s^3/z`, and put

    C = (1 - q^2) H(z).

The proposed finite normalization has equations

    z C^2 = u^3,      q = C^2 v^3,
    y C = u^2,        u v = s.

It satisfies the blowup equations `zq=s^3` and cover equation `y^3=z^2 C`. The previous XLB2 Lean formalization constructs these as actual quotient rings and proves finiteness, but **has not shown that the resulting morphism is the integral closure or that the global model is proper**.

## Exact new polynomial derivation certificate

Write `C_z = partial C / partial z` and `C_q = partial C / partial q`. Set

    M = z*C_z - q*C_q,
    E = C+2*M = (1+3*q^2)*H(z) + 2*z*(1-q^2)*H'(z).

In particular `E(0,0) = beta`, a unit at the node. On the localization with `E` invertible, define a derivation `D` by

    D(z) = 3 z C / E,              D(q) = -3 q C / E,
    D(u) = u,                      D(v) = -v,
    D(y) = y (2 C+M) / E,         D(s) = 0.

Because `D(C) = 3 C M/E`, a direct calculation gives:

    E*D(z C^2-u^3) = 3 E (z C^2-u^3),
    E*D(q-C^2 v^3) = -3 C (q-C^2 v^3),
    E*D(y C-u^2) = 2 E (y C-u^2),
    E*D(uv-s) = 0,
    E*D(zq-s^3) = 0,
    E*D(y^3-z^2 C) = 3 (2 C+M)(y^3-z^2 C).

These are *exact universal polynomial identities*. They prove that `D` descends to a relative derivation of the local quotient whenever `E` is inverted. Equivalently, it is a tangent vector field preserving the actual defining ideal. The last assertion does not presume the quotient is already normal.

## The dualizing generator and regular differential coefficients

**Geometric dependency:** identify the completed node model with `R[[u,v]]/(uv-s)` and its relative dualizing generator with `theta = du/u = -dv/v`. On the generic fibre, `D` is the derivation characterized by `D(u)=u`; hence the following equalities of relative rational differentials follow:

    theta_1 = s dz/y^2 = (3 C v/E) theta,
    theta_2 = z dz/y^2 = (3 u^2/(C E)) theta,
    theta_3 = dz/y   = (3 u/E) theta.

All coefficients are regular at the node: `C` and `E` are units there. No inverse of `u`, `v` or `s` occurs in the coefficients. This constitutes an explicit *local* dualizing-lattice comparison, rather than an assumption that the Hodge frame is regular.

## Component reductions

Assuming the proper stable model is assembled, its special fibre has a genus-2 main component `M0` (v=0) and genus-1 tail `T0` (u=0), meeting at a single separating node.

On `T0`, using `theta=-dv/v`, one has

    theta_1 | T0 = -(3 C/E) dv,    theta_2|T0 = theta_3|T0 = 0.

At the node the first coefficient is `-3`, so `theta_1` restricts to a nonzero holomorphic differential on the genus-one tail, generating `H^0(T0,omega_T0)`.

On `M0`, using `theta=du/u`, one has

    theta_1|M0 = 0,
    theta_2|M0 = (3u/(C E)) du,
    theta_3|M0 = (3/E) du.

At the attaching point `theta_3` is nonzero, while `theta_2` has a simple zero (3 and beta are units). Both are regular elsewhere by the Kummer branch charts and the projective chart at infinity. They are linearly independent and, since `M0` has genus two, span `H^0(M0,omega_M0)`.

For a separating node, regular differentials on the two components give

    H^0(C_0,omega_C0) = H^0(M0,omega_M0) ⊕ H^0(T0,omega_T0).

This follows from the normalization/residue description of the dualizing sheaf: neither component may carry a nonzero residue at its only marked point. Cohomology and base change plus Nakayama then show the three sections generate the integral Hodge lattice of the **proper flat stable model**. This argument is a mathematical conditional proof until its scheme/cohomology dependencies have certified producers.

## Exact tame Hodge index and modular order

Let `omega_1=dx/y^2, omega_2=x dx/y^2, omega_3=dx/y`, so `z=x-r`. A direct determinant calculation gives

    theta_1 ∧ theta_2 ∧ theta_3 = s * (omega_1 ∧ omega_2 ∧ omega_3).

If `n=v_L(s)=e(L/Q_p)*v_p(d)/6`, then the stable Hodge lattice has **index n relative to the naive differential frame**, in the sense that the determinant of the stable frame is `s` times the naive frame. This is exactly the coefficient `v_p(Delta)/6` expected in the arithmetic height computation, conditional on the global model.

For the quartic discriminant, the factorization formula gives

    v_L(Delta)=v_L(d)=6n,

because 4, disc(H) and the two-factor resultant are units for p>=5. Thus for the scalar modular-section candidate

    sigma = Delta^2 * (omega_1 ∧ omega_2 ∧ omega_3)^9

one gets

    ord_L(sigma)=2*(6n)-9n = 3n.

This recovers precisely three times the separating-node thickness, matching the geometric class relation `9 lambda = 3 delta_1` on the Picard boundary. Identifying sigma with the *integrally normalized* chi9 Teichmüller form remains an independent global theorem/normalization check.

## Exact certification boundary

* Proven by `verify_xlc.py`: six ideal-preservation syzygies, the E expression and unit constant, three differential coefficient identities, and the n-to-chi9 exponent equation. SymPy can check these as polynomial identities; no randomized sampling substitutes for these equalities.
* Existing Lean kernel certificate: XLB2's quotient ring, finite module, generic recovery, unit overlap equivalence, and Jacobian determinant (see repository's audit).
* Not proved in Lean: `R[[u,v]]/(uv-s)` as the completed ring of the actual normalization; normality/integral closure; scheme-level gluing and properness; actual dualizing generator and global regularity; cohomology/base change; determinant as a Hodge-lattice equality; global chi9 metric equality.
* Nothing in this iteration proves the wild-prime-3 correction or Parshin's inequality.

## Immediate next producer

Promote the polynomial ideal-preservation identities into `PicardXLC.Tangent`, then create the localization of the actual candidate node ring at `E` and define its relative derivation using those identities. Next, construct the formal node-ring isomorphism, the invertible dualizing generator, and the three global sections on the complete stable model. Only after these producers pass a Lean kernel audit should the local tame height/index equality be advertised as end-to-end certified.

Sources: Stacks Project, [at-worst-nodal families](https://stacks.math.columbia.edu/tag/0C58), [étale local nodal model](https://stacks.math.columbia.edu/tag/0H8M), [relative dualizing sheaf](https://stacks.math.columbia.edu/tag/0E6N). On the hyperelliptic Teichmüller section, Cléry–Faber–van der Geer, [Concomitants of ternary quartics and modular forms](https://arxiv.org/abs/1908.04248).
