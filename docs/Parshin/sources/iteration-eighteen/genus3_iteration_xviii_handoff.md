# Genus-three research: Iteration XVIII — Petri/Horikawa master ledger and a realizable negative K4 case

**Date:** 2026-10-08 (America/New_York).  
**Repository checked:** `ChangweiZhou/arithmetic-cohomology`, branch `codex/parshin-ramification`, observed head `67b3a3d034228c533f23e87ec4b88ced353bf115` (2026-10-09 00:16 UTC).  
**Proof scope:** Classical derivations using **published** theorems of de Jong, Zhang, Cinkir and Mumford plus exact symbolic calculations. This is **not** a new Lean proof and **not** a proof of any arithmetic BMY inequality.

## A. A crucial existing theorem to import rather than rebuild

Robin de Jong, *On the height of Gross–Schoen cycles in genus three*, Research in Number Theory 4 (2018), article 38, DOI 10.1007/s40993-018-0131-0, Sections 4, 5, 8–9:

For a stable generically non-hyperelliptic genus-three curve over a DVR, let

- `E=f_* omega` (rank three), `G=f_* omega^2` (rank six);
- `mu : Sym^2 E -> G` the actual Petri multiplication map;
- `Ind_v = length(coker mu)` (Horikawa index);
- `delta_v` the total nodal length (weighted by smoothing thickness);
- `delta_{1,v}` the separating-node length.

Then de Jong's Propositions 9.3 and 9.6 prove

    ord_v chi18' = 2 Ind_v + 2 delta_v,
    Ind_v = mult_v(closure of hyperelliptic divisor) + 2 delta_{1,v}.

The underlying divisor relation on the stack is `div(det mu)=Hbar_3+2 Delta_1`. It follows from Mumford's determinant isomorphism; the results are not novel conjectures.

The same paper proves in Theorem 8.2 a genuinely arithmetic formula for Gross–Schoen height in terms of the finite `ord chi18'` and analytic `||chi18'||_Hdg`, corrected by the local and archimedean Zhang lambda invariant. The corresponding finite coefficient at v is

    L_v = (1/18) ord_v chi18' - lambda(Gamma_v)
        = Ind_v/9 + delta_v/9 - lambda(Gamma_v).

It is NOT a local summand of the arithmetic BMY quantity W-3D. Do not conflate them.

## B. Petri determinant is identically a unit on flat plane-quartic models

Let R be any DVR and X -> Spec R a flat Cartier hypersurface of degree 4 in P^2_R. Assume its total family is stable with generic non-hyperelliptic fibre. Relative duality/adjunction gives

    omega_{X/R} = O_X(1).

For n=1,2, the short exact sequence

    0 -> O_{P²_R}(n-4) -> O_{P²_R}(n) -> O_X(n) -> 0

and relative projective-space H¹-vanishing give `H^0(X,O_X(1))=R^3` and `H^0(X,O_X(2))=R^6`. Multiplication of linear forms has monomial matrix I_6:

    Sym² R^3 -> R^6 is an isomorphism, hence Ind_v=0.

This applies to all special fibres of a flat stable plane quartic, even reducible nodal ones. Thus this important subset of genus-three cases excludes smooth hyperelliptic reduction and separating-node Petri lengths automatically. The general moduli space does not: at a smooth hyperelliptic special fibre the Petri determinant vanishes without any node.

## C. A *real* genus-three degeneration with negative finite Gross–Schoen profile

Define over `Z_7` the explicit quartic

    C: F(X,Y,Z)=X*Y*Z*(X+Y+Z)+7*(X^4+Y^4+Z^4)=0.

**Generic fibre:** exact Groebner checks of the three affine Jacobian ideals give the unit ideal over Q, so the generic plane quartic is smooth, nonhyperelliptic and of genus three.

**Special fibre:** modulo 7, the equation is exactly `X*Y*Z*(X+Y+Z)=0`: four lines in general position. Each line meets the other three in ordinary nodes; the six intersections are

    [0:0:1], [0:1:0], [1:0:0],
    [0:1:-1], [1:0:-1], [1:-1:0].

The actual special Hessians are units in the relevant affine chart and `G=X^4+Y^4+Z^4` takes respectively the integer values 1,1,1,2,2,2 at these six nodes. Therefore `F` has nonzero coefficient of 7 modulo `7²` in the completed local ring; each total-space local ring is regular and each ordinary node has thickness one. Every rational line has three special points, so the special fibre is stable. Its polarized dual graph is unit-edge K4, with four genus-zero vertices, six edges, Betti number three and genus three.

**Horikawa index:** the plane-quartic adjunction lemma yields `Ind_7=0` *as a result*, not as an input. De Jong's theorem gives `ord_7 chi18'=12`.

**Exact graph computation:** for unit K4 all distinct vertex resistances equal 1/2. Taking the reference vertex 0, the resistance to a point at distance x from an endpoint of an edge is

    edge adjacent to 0:  r(0,x)=x-x²/2;
    edge not adjacent:    r(0,x)=1/2 + x(1-x)/2.

Three edges of each type imply

    tau = 1/4 * [3 * integral_0^1 (1-x)^2 dx
                +3 * integral_0^1 ((1-2x)/2)^2 dx] = 5/16.

The canonical vertex coefficient is valence-2=1, hence

    theta=12*(1/2)=6,   delta=6.

Cinkir's formula in genus three, `28 lambda = 12 tau + theta/2 + 2 delta`, gives

    lambda(K4)=75/112.

For comparison, `epsilon=8/3*tau+theta/6=11/6`; inserting into the relation `lambda=phi/21+(delta+epsilon)/12` gives

    phi(K4)=17/48 = (17/288)*delta.

**Actual negative finite contribution** in de Jong's formula:

    L_7=(1/18)*ord_7 chi18' - lambda(K4)
       =12/18 - 75/112 = -1/336.

After the factor 21 in de Jong's Theorem 8.2, this finite contribution to the canonical Gross–Schoen height is precisely `-(log 7)/16`.

This is a realizable geometric local example, not merely a graph sign diagnostic. It is **NOT** a counterexample to the global nonnegativity of a Gross–Schoen height, nor to the arithmetic BMY conjecture. Other finite and archimedean places can compensate.

**Positive contrast:** when the special fibre is a geometrically irreducible nodal stable plane quartic, the graph has a single vertex with loops, `theta=0`, `tau=delta/12`, `lambda=3delta/28`, and `Ind=0`. Its finite Gross–Schoen profile is `delta/252>0` rather than negative. This would apply to the genus-three fixed-quartic `C_10031` once its scheme-level nodal model is established. It illustrates why the same polynomial degree and Petri index do not determine local sign.

## D. The correct global arithmetic BMY ledger (two exact identities)

Use **unnormalized** quantities in de Jong's conventions. Let `K` be a number field, assume a semistable stable model with nonhyperelliptic smooth generic fibre, and put:

    h = arithmetic degree of the Hodge determinant with Hodge L² metric,
    W = Arakelov self-intersection <omega_bar,omega_bar>,
    D = sum_f delta_v log N(v),
    I = sum_f Ind_v log N(v),
    S_inf = sum_sigma log ||chi18'(C_sigma)||_Hdg,
    d_inf = sum_sigma (delta_F(C_sigma)-12 log(2*pi)).

de Jong's modular-form arithmetic degree and Proposition 9.3, together with the arithmetic Noether identity, give

    18 h = 2 I + 2 D - S_inf,
    12 h = W + D + d_inf.

Elimination of h gives the **exact** identity:

    W - 3 D = (4/3) I - (8/3) D - (2/3) S_inf - d_inf.      (A)

No metric-error constant is dropped. The archimedean term cannot simply be ignored.

For the second expression let `GS` be the height of the **canonical** Gross–Schoen cycle; `Phi = sum_{all v} phi_v log N(v)`, with the infinity convention `log N(v)=1`, and `Eps = sum_f epsilon_v log N(v)`. From de Jong's Corollary 4.2 in genus 3,

    GS = 21 * (h - sum_v lambda_v log N(v)).

At every finite place `lambda_v=phi_v/21+(delta_v+epsilon_v)/12`, and at infinity `lambda_sigma=phi_sigma/21+(delta_F(C_sigma)-12log(2*pi))/12`.

Eliminating h by arithmetic Noether gives the second **exact** identity:

    W - 3 D = (4/7)(GS+Phi) + Eps - 3 D.                  (B)

The algebra of both identities was checked symbolically; their geometric ingredients are classical cited theorems. Equation (B) explains why graph-only positivity is insufficient: it requires an **upper bound** on a global Gross–Schoen height and total phi contribution. The known positivity/lower-bound results point in the opposite direction. de Jong 2018 establishes families with unbounded GS height, so a uniform independent upper bound is impossible; it must be **correlated with D**.

To deduce strict arithmetic BMY from (A), it suffices to prove the global period/modular estimate

    S_inf + (3/2)*d_inf > 2 I - 4 D.

To deduce it from (B), it suffices to prove the global height estimate

    GS + Phi + (7/4)*Eps < (21/4)*D.

These are equivalent restatements of the target (not established inequalities). They make the exact new missing theorem transparent.

## E. Actual divide-and-conquer plan

1. **Petri / Horikawa splitting, with actual arithmetic families:** classify `Ind_v=0` versus `Ind_v>0` (hyperelliptic or separating boundary); use de Jong's proved relation rather than manually constructing an auxiliary index. The flat plane-quartic branch has `Ind_v=0` automatically.
2. **Graph splitting with signed local budget:** for `Ind=0`, track `L_v=delta/9-lambda` rather than only delta or a Green defect. The irreducible nodal and K4 examples demonstrate opposite signs; no attempt to assert all 41 graph types have nonnegative L_v.
3. **Global arithmetic compensation:** choose equation (A) as the direct BMY target because it demands a period/chi18 lower bound relative to the finite Horikawa and discriminant budget; or equation (B) if the project can access an appropriate upper Gross–Schoen height estimate. Both require genuine global analytic-arithmetic input; case division cannot supply this by local graph algebra alone.
4. **Formalization handoff:** instantiate `Petri : Sym² f_*omega -> f_*omega²` for the existing relative plane quartic; use relative adjunction and projective twist sections at n=1,2 to prove it is an integral equivalence; then instantiate the six-node K4 family over `Z_[7]`. Formalize tau/theta/lambda and the `-1/336` finite coefficient, keeping de Jong's modular-form local formula as a clearly cited external theorem until its geometric producer exists in Lean. `IterationSixteen` and `Genus3FromExamples` provide suitable nearby components.

## Source references

- Robin de Jong (2018), [On the height of Gross–Schoen cycles in genus three](https://link.springer.com/article/10.1007/s40993-018-0131-0): Sections 2–5 and 8–9; in particular Prop. 9.3, 9.6, Theorem 8.2, Cor. 4.2.
- Cinkir, graph lambda/tau/theta identities: de Jong's Proposition 5.1 and the cited work of Cinkir.
- `ChangweiZhou/arithmetic-cohomology`, [`docs/GENUS3_ITERATION16_2026-10-08.md`](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/GENUS3_ITERATION16_2026-10-08.md): local 14-node Lean certificates; no stable model or BMY claim.

## Verification

Run `python genus3_iteration_xviii_verify.py` (SymPy). It verifies every chart's smoothness in characteristic zero, six singular residues/Hessians and thickness-one arithmetic, exact K4 resistance/tau/theta/epsilon/phi/lambda, unit Petri matrix, both master-ledger algebraic identities and the bouquet comparison. The attached JSON is diagnostics, not a Lean certificate. No GitHub writes were performed.
