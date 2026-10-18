# Original Haar small-mass determinant presentation series

Two producers and an ordinary eight-report axiom audit passed on 2026-10-13 using Lean 4.28.0, Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365, default heartbeats, 180 seconds/source, 6500 MiB virtual memory and one thread. All reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The preparation labels in the exact source bytes predate this acceptance.

The carrier is the original complex probability-Haar boundary Hilbert space H. For a particular sequence of original rank-one vectors u,v, the degree-n coefficient is the sum over ordered tuples t : Fin n → ℕ of det(⟨v(tᵢ),u(tⱼ)⟩)/n!. The mass m is ∑ₖ‖vₖ‖‖uₖ‖, proved equal to ∑ₖ‖rankOne(uₖ,vₖ)‖.

`WentworthHaarDeterminantCoefficients` proves absolute convergence of each tuple sum when the mass summands are summable, the bound ‖coefficient n‖ ≤ mⁿ, the constant coefficient one, and coefficientwise invariance under the literal plumbing transform (S u,S†v).

`WentworthHaarSmallMassDeterminantSeries` proves absolute convergence over degree for m<1, the quantitative bound ‖series−1‖ ≤ m/(1−m), and invariance of the full presentation-defined series under the same actual sewing. The local proof repair makes the real product-sum functions, index types, and sum values explicit; no resource limit or mathematical hypothesis was enlarged.

Producer SHA256 values:
- Coefficients: `8a688af2728e3ebea8c5dd7c22329c9c19f870efd56cfb061a1dc87157956348`
- Small-mass series: `2f1f28e0c95c2aab5ab71226a7dd566206330ff08a10ddb457ebef639bb5b49e`
- Ordinary audit8: `9a4853c640a00e32efde5e98e6203450e3cc9abc9ffba2bad09cf033902e4929`
- Captured three-check receipt: `bba69ad95e06afef680ceb6e8fb8e39c2ef7ed0430a211d0a831a41a11d0cbd0`

This constructs and controls a series from the literal rank-one presentation. Its equality with finite matrix determinant limits and independence of arbitrary presentations still require proofs. Attachment to the complete original geometric two-cap correction and its global jump/primed-zeta determinant comparison also remain separate. Therefore this result does not yet prove the physical jump ratio or Wentworth's final paper constant. Previously recorded broad facades remain uncompiled.
