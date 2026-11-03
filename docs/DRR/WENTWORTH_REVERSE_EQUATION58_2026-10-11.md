# Wentworth reverse sweep — equation (5.8) reduced

Branch: codex/wentworth-reverse-sweep.
Paper: Wentworth, Precise Constants in Bosonization Formulas I (2008), equations (4.5), (5.3), (5.5), (5.8), https://math.umd.edu/~raw/papers/bose.pdf .

## Reduction

For separating plumbing g=g_+ + g_- and R_t^± = M_± minus a small disk, the genuine genus-normalized Arakelov (1,1)-form on the source component satisfies integral μ_± = 1. Its restricted mass on R_t^± tends to 1. The normalized degenerating form μ_t, pulled back to R_t^±, has restricted mass tending to g_±/g by (4.24), (5.3) and uniform small-neck estimates from Lemma 4.9. Pointwise convergence alone on a varying domain is insufficient; the small-neck mass bound is a separate geometric obligation.

With the original conformal metric h_t=e^{2σ_t^±}h_±, Arakelov curvature (4.5) and Wentworth's Laplacian sign convention give the exact density identity:

  (Δ_± σ_t^±) dA_± = 4π ((g-1) μ_t - (g_±-1) μ_±).

The divergence/Stokes theorem with normal pointing outward from R_t^± (toward the excised disk) says:

  ∫_{∂R_t^±} ∂_n σ_t^± ds_± = ∫_{R_t^±} Δ_± σ_t^± dA_±.

Thus, exactly at finite t,

  -(1/(4π))∫_{∂R_t^±} ∂_n σ_t^± ds_±
    = -(g-1)∫_{R_t^±} μ_t + (g_±-1)∫_{R_t^±} μ_±.

The limit is -g_∓/g for each side, hence the sum is -1 as required by equation (5.8). This is NOT an assumed boundary normal asymptotic, and the normal derivative term cannot be dropped.

## Producer files

- RequestProject/Archimedean/WentworthReverseNormal58.lean: two paper-relative theorems deriving the one-sided limit and their total from mass limits and exact Stokes/curvature identities.
- RequestProject/Archimedean/WentworthReverseAssembly58.lean: removes the former h58 normal-limit premise from the genus-splitting reverse chain, inserting precisely the two curvature/Stokes identities and their mass limits instead. All other analytic leaves remain explicit.
- RequestProject/Archimedean/WentworthReversePositiveGenus.lean: corrects the terminal coefficient theorem to assume constants only for g>=1, as W08 (1.1) does. The constant c0 is a formal degeneration constant, not a required actual genus-zero surface value.

## Honest verification

These are uncompiled Lean source candidates. A typed Arakelov plumbing family, its genuine restricted canonical masses, metric curvature identification and surface Stokes producer remain to be constructed. No CI run or recursive axiom audit was performed. The forward agent's geometric DtN branch is unchanged.

## Next backward leaf

Derive the integrated mass form of (5.3) from the actual normalized holomorphic differentials and block-diagonal period matrix in (4.24), controlling the neck by Lemma 4.9. This is sufficient for the normal anomaly and does not require premature formalization of the full theta or prime-form expressions in Proposition 4.6. The gradient and geodesic curvature branches (5.6)/(5.7) still independently require the uniform (4.7)/(4.8) estimates.
