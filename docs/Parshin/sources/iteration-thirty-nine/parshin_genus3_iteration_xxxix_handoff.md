# Iteration XXXIX — dyadic tropical boundary and fixed splitting field

## Repository pin and scope

Read-only baseline: `codex/parshin-ramification` commit `86a11013a072feed5dd09e2989d165865831af1f`; current main not modified. Previous Iteration XXXVIII proved the Legendre valuations, but not a stable model or stable boundary bound. This handoff contains **new paper mathematics**; it has not been incorporated in Lean and is not a command to modify the branch.

## New independent local algebra

For odd integral j set A=-3j(j−1728), B=-2j(j−1728)^2 and f=x^3+Ax+B.

1. Mod 2, f=x(x+1)^2. Hensel supplies a unique even r in Z_2.
2. `disc(f)=2^8 3^6 j²(j−1728)^3`. On division by `x−r`, the remaining quadratic has discriminant `d=-4A−3r²` and `d(3r²+A)^2=disc(f)`. Thus `v_2(d)=8`.
3. Since `(j−1728)/j ≡1 mod 8` is a 2-adic square, both other cubic roots are in `Q_2(sqrt(j))`, their difference has `v_2=4`, and each difference from the even root is a unit.
4. A normalized Legendre cross-ratio is λ=16u with u a unit in `Q_2(sqrt(j))`. Every such quadratic field lies in the fixed `K*=Q_2(sqrt(5),sqrt(7))` (odd 2-adic square classes represented by 1,3,5,7).
5. Under the affine root transformation, the Clover equation acquires only a **unit** fourth-power twist; the finite quotient `O_{K*}^×/(O_{K*}^×)^4` implies that a **single fixed finite local extension** makes all those twists trivial.

An alternative direct Hensel proof uses `F_j(u)=j u²(1−16u)²−(1−16u+256u²)^3`; for `α²=j` unit, `v_2(F_j(α^{-1}))=4`, `v_2(F'_j(α^{-1}))=1`, hence a unit root u exists in `Q_2(α)`.

## New dyadic stable boundary deduction using a published theorem

For the 2-adic closed annulus U={|T|_2=1}, both T and T−1728 are units, so the entire C_T family is smooth over this compact Berkovich affinoid. Its classifying map `U → M_3^an` is continuous. Abramovich–Caporaso–Payne, **Theorem 1.2.1**, gives a continuous tropicalization map to the extended tropical moduli of stable curves, and identifies edge lengths with normalized stable-node smoothing valuations. Total finite edge length is continuous on the finite-edge locus, and generic smoothness excludes infinite edges. Its restriction to the compact image of U is uniformly bounded.

**Consequence:** D_2^st(C_j)=O(1) for all odd integers j. This does not require construction or classification of wild stable models. It does not give an explicit effective numerical constant and does not bound Petri/Horikawa indices.

At every odd prime p, integral j forces λ and 1−λ to be p-adic units; the cyclic-four cover has tame distinct branch reduction after finite extension (p∤4). Hence D_p^st=0 for p≥3. Thus global D_fin^st(C_j)=O(1).

## Published archimedean inputs and normalized consequence

Clover degeneration at λ→0 has two genus-one components joined by two nodes. Over λ=s², both nodes have smoothing exponent 1; relative to log j (j∼256/λ²), the edge lengths are 1/4,1/4. Banana formula gives μ=1/2 and ε=5/18. De Jong's semistable theorem gives δ_F=(7/9)log j−6loglog j+O(1).

TTZ Proposition 4.1 proves constant Clover Prym; the fixed-degree Prym isogeny yields h_F(C_j)=h_F(E_j)+O(1) for the elliptic quotient with j(E_j)=j. Faltings–Silverman gives 12h_F(E_j)=log j−6loglog j+O(1) for integral j→+∞. Numerical arithmetic Noether then gives W(C_j)=(2/9)log j+O(1).

**Warning:** This refutes only a diagnostic intrinsic node-only inequality; it does NOT refute Parshin's original inequality including archimedean δ_F and the number-field discriminant. In fact W−3(D_fin^st+δ_F)=−(19/9)log j+18loglog j+O(1).

## Suggested formalization tasks

- Lean-proof the quadratic discriminant identity from the actual `IntegralJ` cubic and a Hensel root, with `2`-adic normalized valuations; then extract `v2(d)=8` and the odd-unit quadratic classes.
- Build a faithful interface for ACP tropicalization continuity and normalized edge-length interpretation, rather than assuming the desired O(1) as a user axiom; use compactness to discharge the quantitative boundedness consumer.
- Formalize the two-component semistable complex fibre (tame λ=s²) and connect its actual dual graph to existing `Banana.lean`.
- Integrate the published Faltings–Silverman and de Jong identities through the actual canonical curve, Hodge line, and Arakelov norm; distinguish this future Lean milestone from the currently completed paper proof.

## Source links

- ACP: https://doi.org/10.24033/asens.2258
- Torres-Teigell–Zachhuber: https://doi.org/10.1093/imrn/rnw277
- de Jong: https://arxiv.org/pdf/1511.06567
- Parshin 1990: https://doi.org/10.1070/SM1990V066N01ABEH001171

For exact finite/symbolic diagnostics, run `python3 parshin_genus3_iteration_xxxix_verify.py` (no Sage or Lean required).
