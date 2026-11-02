# Literal Riemann zeta derivative at zero

`ArithCoh.Jorgenson.ForwardRiemannZetaScalar.hasDerivAt_riemannZeta_zero` now proves
`HasDerivAt riemannZeta (-Complex.log (2 * (Real.pi : ℂ)) / 2) 0`.
It uses the original Mathlib zeta and Gamma functions, the previously checked removable formula, and the actual Gamma derivative. No regularized constant is assumed.

The exact producer and ordinary-import audit passed on 2026-10-13; all three axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. Producer SHA256: `329fd09588d3b8bb63595e2ca9b97ee3822c91af2cf089b69cc5702e644ef9ce`. The historical “Uncompiled” header is retained unchanged from the candidate; this check covers these exact full-source bytes. Detailed source, setup, artifact and terminal records remain local.

This supplies the literal derivative premise of Wentworth's `jumpModelNormalizedDet_eq_half`. Its receiver can use `.deriv` and `Complex.log_ofReal_re`, together with Mathlib's `riemannZeta_zero`. The receiver has separate ownership and validation; the geometric jump-to-model comparison is still required.

## Final theorem boundary

At the preceding source pin `73e8e570`, `deligne_factorization` still takes the actual degeneration recurrence, genus-one value, and P¹ spectral value as inputs. `riemann_roch_exact_isometry` still takes a scalar `quillen_id`; it does not construct the canonical determinant-line map. The checked physical odd graph, quotient and sign fibres are reusable genus-one inputs. Intrinsic spin-form metric identification, accepted full eta spectral evaluation, geometric degeneration, P¹ normalization and the actual Quillen/DRR map norm identity remain separate gates. The paper's oriented ±2ra convention must be resolved on that actual map before identifying constants.
