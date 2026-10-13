# Actual Riemann special values in the Wentworth jump model

The existing real-multiplicity-two circle-model calculation now uses Mathlib’s actual Riemann zeta values, without special-value hypotheses. `WentworthJumpModelRiemannSpecialValues` exports:

- `jumpModel_riemannZeta_zero_re`
- `jumpModel_riemannZeta_deriv_zero_re`
- `jumpModelLogDet_actualRiemann_eq_logPi`
- `jumpModelNormalizedDet_actualRiemann_eq_half`

The derivative is the exact `hasDerivAt_riemannZeta_zero` checked on Jorgenson at `5ceff35cef53a6eff701424a430db8fdd6794099`. Its unchanged producer and zero-regularization prerequisite are included here. Their historical “Uncompiled” source comments are retained to preserve the accepted bytes; this note records their later accepted status.

On 2026-10-13 the model and receiver passed bounded producer checks (2.962 s and 2.733 s), followed by the separate ordinary-import audit (30.081 s). All five recursive axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The exact six-source closure used three previously accepted donor families, with no prerequisite builds. The existing model changed only by deleting two redundant `ring` commands after their goals were already solved. Limits remained 180 seconds, 6500 MiB virtual memory and one thread.

This closes the two numerical special-value inputs in `WentworthForwardJumpHalf`. The geometric hypothesis `hJumpRatio → 1/2` still requires identification of the physical jump operator and the trace-ideal/Fredholm/primed-zeta determinant comparison. No square-torus determinant convention or physical geometric determinant is inferred from this scalar model. The full receiving branch was not built.
