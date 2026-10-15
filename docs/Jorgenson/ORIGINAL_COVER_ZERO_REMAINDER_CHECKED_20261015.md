# Original cover zero counts, actual expansion and cutoff remainder: checked

Date: 2026-10-15. Publication base: `c1ba28c5fc30d289881ccdea511b99c6b16d961a`.

## Checked endpoint and normalization

For every original x, y or diagonal index-two cover, arbitrary real a and b>0, and every positive time t, the SAME independently defined actual cutoff remainder satisfies

`originalCoverHeatRemainder_eq_scalar_add_spin`:

`twoTermHeatRemainder (spinDoubleCoverIndexEigenvalue c a b) (spinDoubleCoverTwoTermExpansion c a b hb) 1 t = twoTermHeatRemainder (spinHalfIndexEigenvalue a b false false) (originalSpinTwoTermExpansion a b hb false false) 1 t + twoTermHeatRemainder (spinHalfIndexEigenvalue a b (spinCoverEpsilon c) (spinCoverDelta c)) (originalSpinTwoTermExpansion a b hb (spinCoverEpsilon c) (spinCoverDelta c)) 1 t`.

The leading coefficient L=b/(4*pi) is inherited from the actual scalar/spin Fourier heat. The cover leading coefficient is derived as 2*L, algebraically 2*b/(4*pi), by adding the two checked heat estimates. The covering expansion has constant 0, exponent 1, time 1 and error constant 2*originalSpinHeatErrorConstant a b. It is a constructed TwoTermExpansion, with its actual remainder proof, not a caller-supplied expansion.

The zero-index multiplicities are cover/scalar/nontrivial-spin = 1/1/0. The cover origin equivalence and count hold already for b != 0; the spin zero-count statements use b>0 and the original nontrivial characteristic. The scalar count is reused from its previously accepted owner. These are spectral zero-index cardinalities, not a new theorem identifying a geometric harmonic norm or canonical kernel frame.

The cutoff remains literally `(Ioc (0 : R) 1).indicator`, that is 0<t<=1, including its right endpoint. The generic positive-heat function subtracts the actual Nat.card zero index from the full trace. Thus the cover and scalar remove one and the nontrivial spin removes zero. Inside the cutoff the cover model is 2*L/t-1, while scalar and spin models are L/t-1 and L/t. Outside it the same full-heat direct sum and zero counts supply the identity. No cutoff is altered and no integral or zeta value is assumed.

The previously checked all-integer covering heat identity retains both positive and negative Fourier labels and every primitive frequency: x-cover (r/2,n), y-cover (m,r/2), diagonal cover (r/2,n-r/2). The raw spectrum remains 4*pi^2/b^2*((n-a*m)^2+(b*m)^2). No metric or primitive-period rescaling is inserted.

## Four small checked prefixes

1. Cover zero pair: `spinDoubleCoverEigenvalue_zero_iff` and `spinDoubleCoverZeroIndex_card_one`.
2. Nontrivial-spin gap and zero count: `integerPlusHalf_sq_ge_quarter`, `spinHalfEigenvalue_gap_of_xTwist`, `spinHalfEigenvalue_gap_of_yTwist`, `spinHalfEigenvalue_nontrivial_gap`, `spinHalfEigenvalue_nontrivial_ne_zero`, `originalSpinZeroIndex_empty`, `originalSpinZeroIndex_card_zero`.
3. Actual covering heat estimate and expansion: `spinDoubleCoverHeat_twoTerm` and `spinDoubleCoverTwoTermExpansion`.
4. Actual cutoff-remainder receiver: `originalCoverHeatRemainder_eq_scalar_add_spin`.

All twelve original declaration statements and the single definition body are preserved. Eleven complete declaration bodies are byte-identical to both the pinned originals and current owner preimages. The receiver has only the reviewed explicit expansion/cast/zero simplification before its original `change`: `simp only [spinDoubleCoverTwoTermExpansion, originalSpinTwoTermExpansion, Nat.cast_one, Nat.cast_zero, add_zero, sub_zero]`. No hypothesis, scale, cutoff branch or remaining proof line changes.

## Exact current validation

The independent gates passed producer plus focused audit in sessions 12040, 78478, 23736 and 13792, with audit counts 2/7/2/1. Their final automatic releases were respectively 11:43:11.735808, 11:46:29.027183, 11:48:27.384185 and 12:06:35.165040 UTC on 2026-10-15. All eight source-bound terminals exited zero. The twelve reports were parsed again from the four exact audit logs and use only propext, Classical.choice and Quot.sound; there is no sorryAx. Each target retained 180 seconds, 6500 MiB and one thread, in separately coordinated windows. No cap or heartbeat increase was used.

The combined project closure is 35 exact source paths: eight newly checked core/audit files and 27 previously published owners matching the fresh base tree. All 31 producer receipts and all eight terminal/log/stderr records were rehashed. The original text import closure was also rehashed: 4,803 modules, including 4,768 official source modules. Own-header metadata qualification and source-bound receipts supply the distinct runtime evidence; static source reachability is not presented as an aggregate build. The final receiver reused 30 accepted families / 420 compatible artifact facets. No new official artifact acquisition or dependency build was needed for these gates.

## Ownership, facade scope and remaining obligations

The four old owners are exact-move compatibility facades. All original imports and all 14 unmoved declarations remain byte-identical, with the historical commentary retained. Each whole facade is explicitly uncompiled. HalfSpectrum and EllipticSpectralControl both reexport the same narrow SpinZeroModeCore, without redeclaring its results. Earlier half-frequency, scalar zero-count/zeta-definition and spin SpectralControl ownership is preserved.

A retained source defect remains: `spinDoubleCoverHeat_summable` still refers to `coverEigen`; the old covering SpectralControl route and all subsequent Mellin/zeta claims remain unvalidated through these facades. That route was neither imported nor repaired by this focused cut. The current published preimage of ForwardSpinCoverSpectralControl was verified against its retained Git blob despite that old owner being absent from the partial live checkout.

This packet closes the actual zero-count/positive-heat cutoff subtraction and actual covering TwoTermExpansion/remainder direct sum. It does not prove cover Mellin convergence, Mellin-remainder linearity, cover/scalar/spin zeta direct sum, a spin or cover determinant ratio, or reduced-period scalar normalization. The previously checked raw scalar b^2*|eta(a+i*b)|^4 determinant remains accepted without being rebuilt here.

Physical quotient measure and L2 disintegration, intrinsic Dolbeault/adjoint domains, canonical Serre/Quillen frame, zero-mode norm, exact geometric 2*pi factors, the elliptic anchor and compact-family degeneration remain separate. There is no whole-branch or aggregate-facade compilation claim.

See the [complete source-bound receipt](../../verification/jorgenson-original-cover-zero-remainder-20261015/receipt.json) and the exact audit logs for [cover zero](../../verification/jorgenson-original-cover-zero-remainder-20261015/audit-cover-zero.log), [spin zero](../../verification/jorgenson-original-cover-zero-remainder-20261015/audit-spin-zero.log), [cover expansion](../../verification/jorgenson-original-cover-zero-remainder-20261015/audit-cover-two-term.log) and [cutoff remainder](../../verification/jorgenson-original-cover-zero-remainder-20261015/audit-remainder.log).
