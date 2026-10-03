# S6: the normalized trace pairing on actual Čech cochains (τ-gate)

Status: **proved in Lean** (pinned Lean 4.28.0 / Mathlib), built with `lake build`; the 11 endpoints in
`RequestProject/PNSerreDuality/CechTracePairingAudit.lean` use only `propext`, `Classical.choice`,
`Quot.sound`. No whole-repository build or CI run is claimed.

This continues from `fc8ea9b` (strict AMP2, S3B two-term Čech cone, multiplication transpose on cohomology),
whose results are preserved unchanged.

## What is constructed

For `ℙ^{m+1}_R` with the standard cover and the existing Laurent coordinates `ΛC` (which identify sections
on `D₊(X_I)` with admissible Laurent sums, compatibly with restriction):

`τ_p(x, y) = [X₀⁻¹ ⋯ X_{m+1}⁻¹] ( x_{0,…,p} · y_{p,…,m+1} )`

for **arbitrary** cochains `x` of `O(a)` and `y` of `O(b)`; `·` is the existing Laurent convolution
(`laurentProduct`), not pointwise multiplication.

| Result | Statement | File |
|---|---|---|
| bilinearity | `cechTracePairingLin a b p q`: an `R`-bilinear map between the actual base-linear Čech terms of cardinalities `p+1`, `q+1` | `CechTracePairing` |
| differential identity | `cechTracePairing_d`: `τ_{p+1}(d x, y) + (-1)^p τ_p(x, d y) = 0` (cochains vanishing on `∅`) | `CechTracePairing` (from `laurentPairing_d`) |
| missing-coordinate vanishing | `laurentTrace_eq_zero_of_nonneg`: no `X_i⁻¹` in either factor ⇒ no residue term | `LaurentTracePairing` |
| multiplication transpose | `cechTracePairing_globalSectionMul`: `τ(f_s x, y) = τ(x, g_s y)` for a genuine global section `s`, all degrees | `CechTracePairing` |
| normalization | `cechTracePairing_eq_serrePairingPN`: on a global section and a top cocycle, `τ_0` is the accepted S5A `serrePairingPN` | `CechTracePairing` |

The differential identity is proved exactly as proposed: in the expansion of `d x` on `{0,…,p+1}` every term
omitting an index `i ≤ p` is regular in `X_i` on both factors; only the term omitting `p+1` survives, with sign
`(-1)^{p+1}`; in the expansion of `d y` on `{p,…,m+1}` only the term omitting `p` survives, with sign `+1`.

## Not done here

No `HomologicalComplex.Hom` into a dual complex, no quasi-isomorphism, no identification of the S3B matrix
entries with multiplication maps, and no cone comparison or regression. TAIL, Ext gluing and the canonical
`SERRE_λ` remain open.
