# Integral exact-row split core (2026-10-13)

The original `ExactRow.Section`, integral projective `chooseSection`, `split`,
and its application/projection formulas are extracted without changing their
statements or proofs. The new `imageQuotientEquiv_mk_split` identifies the native
image quotient of a split coordinate with its quotient factor, for every section.

The exact core and its own ordinary audit passed on Lean 4.28.0: two source
checks, five reports using only `propext`, `Classical.choice`, and `Quot.sound`.
The previously checked `ExactRowQuotientCore` was reused with source-matched
artifacts; no prerequisite was rebuilt. The 180-second/6500-MiB caps were unchanged.

`ExactRow.lean` retains all old imports and the determinant declarations, importing
the extracted core in place of the moved declarations. This compatibility facade
and the larger geometric consumers remain uncompiled. In particular, this does
not validate the incoming original supported S6 H0 or two-order graded determinant
comparison. Detailed source bindings and terminal evidence remain local.
