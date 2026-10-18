# Actual physical quotient: exactly two sheets

`ForwardSpinCoverPhysicalExactTwoSheets` and its ordinary audit passed two bounded checks on 2026-10-13, with eight standard-only axiom reports. The historical candidate header is preserved in the exact checked source.

The original map between the independently constructed physical complex-period quotients sends `[z]cover` to `[z]base`, proved by `originalCoverPhysicalToBaseHom_mk`. It is surjective; its kernel consists exactly of zero and the nonzero order-two physical deck point. `originalCoverPhysicalToBaseHom_fibre_exact` and `originalCoverPhysicalToBaseHom_two_sheets` prove that every original base point has exactly the two distinct lifts `x` and `x + deck`. This includes the original x/y/diagonal covers and their real period scaling.

The definitions and mathematical statements are unchanged. Proof repairs explicitly normalize circle doubling, quotient-equivalence cancellation and the original coordinate values. No two-sheet or degree premise is supplied. Detailed source/setup/artifact/terminal records remain local.

The associated sign-line quotient is the next uncompiled candidate. Topological covering charts, intrinsic form metrics and canonical Quillen identification remain separate. This is a narrow checked milestone, not a full-branch build.
