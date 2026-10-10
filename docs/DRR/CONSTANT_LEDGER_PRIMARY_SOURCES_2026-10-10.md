# Constant ledger: primary-source verification

Checked 2026-10-10. This supplement checks the literature attributions behind
`ConstantLedger.lean`; it does not audit Lean proofs or construct a metric
comparison. Write `L = log(2π)` and `z = ζ′(−1)`.

## Verified formulas

[Wentworth, *Precise constants in bosonization formulas I*, p. 340](https://math.umd.edu/~raw/papers/bose.pdf#page=2),
Theorem 1.3, gives
`c_g = (1−g)c₀ + gc₁`, `c₁ = −8L`, and
`c₀ = −24z + 1 − 6L − 2log2`.
Remark 1.5 gives `a_old(g) = (1−g)a_old(0)` and
`a_old(0) = c₀−c₁`. These are accurately transcribed in the ledger.

The [Addendum](https://math.umd.edu/~raw/papers/CAG-Addendum.pdf),
p. 1 equation (3), repeats those `c_g` values. Its equations (5)–(8), (10)
on p. 2 and (15) on p. 3 agree with the ledger's stated input relations.
Definition 3.2 on p. 4 fixes the Addendum's `a_Add(g)` through its determinant
and theta-norm expression. Equation (19), p. 5, gives

`a_Add(g) = (1−g)a_Add(0)`,

`a_Add(0) = 24z − 1 + 2log2 + 2L`.

This directly supports `wentworthDeligneA0`. The adjacent text explicitly
notes the opposite Jorgenson sign; the repository's `wentworthJorgensonA0`
is exactly its negative. Jorgenson's original manuscript was not independently
inspected in this review.

## Two localized printed discrepancies

- Equation (9), p. 2, prints `λ(M)^{+1/2}`. The immediately preceding squared
  identity contains `λ(M)^{−1}`, requiring `λ(M)^{−1/2}` after taking the positive
  square root.
- Proposition 3.3, p. 4, prints `4π(g+1)L`. Its proof and Remark 3.4 on p. 5
  explicitly give `a_Add(g) = −c_g − 4(g+1)L`.

Both disputed symbols were checked visually. These discrepancies occur within
the inspected document's fixed notation. Their identification uses the source's
own neighboring derivations, rather than only the ledger's conditional
contradictions. No separately issued official erratum is claimed.

## Interpretation and remaining limits

Direct algebra gives
`a_old(0) = −a_Add(0) + 4L`, hence
`a_old(g) = −a_Add(g) + 4(1−g)L`.
This verifies an offset between the printed formulas. It does not establish
that the author intentionally changed conventions, or supply a geometric
identification between them. They must not be equated merely because both are
called Deligne's constant. No numerical conclusion about `ζ′(−1)` follows
without that additional identification.

Faltings, *Calculus on arithmetic surfaces*, §6, p. 411, remains **unverified**:
the [publisher record](https://annals.math.princeton.edu/1984/119-2/p04)
was accessible, but the original page was not. No metric quotient or operator
normalization is authenticated from that page. The verified Wentworth formulas
still require explicit attachment to the repository's actual determinant line,
Laplacian normalization, and metrics. The normalized Quillen/Deligne comparison
and arithmetic DRR therefore remain open.
