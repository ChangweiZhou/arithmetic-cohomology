# Checked square-spectrum integration boundary

Recorded 2026-10-12, against checked commit `fbe3a111899211a499b5b67be1aa01077fbbd74c`.

## Accepted source and evidence

`RequestProject/Jorgenson/ForwardSquareSpectralZetaDirichlet.lean` has SHA256 `007b120f6f878a4d91575b3eb7a4c4e39c8da1bf5f63d05eedb41bb7ffaee256`.
Its ordinary-import audit `Verification/JorgensonSquareSpectralZetaDirichletAudit.lean` has SHA256 `27a593c4b7cf3e6814454e03f17f33f19ca8390f21d2fe9df24af2230f626195`.
All four reports use only `propext`, `Classical.choice`, and `Quot.sound`.
The source-bound runtime, setup and audit evidence is in
`verification/jorgenson-square-spectral-zeta-dirichlet-20261012/`.
The genuine generic interchange was checked separately in commit
`7f41e56997b3fbd1904e8a9f3612bf7dad34a92b`, with evidence in
`verification/jorgenson-heat-mellin-dirichlet-20261012/`.

The accepted namespace is `ArithCoh.Jorgenson.ForwardFlatTorus`:

- `squarePositiveHeat_eq_theta`: actual positive heat equals `Q(4*pi*t)-1`.
- `squarePositiveHeat_mellin`: its actual Mellin transform has the factor
  `(4*pi)^(-s)` for `Re(s)>1`.
- `squareRegularizedZeta_hasSum`: the actual nonzero Fourier eigenvalue
  complex-power series sums to the constructed square zeta function.
- `squareRegularizedZeta_dirichlet`: the corresponding infinite-sum identity.

The eigenvalues are `4*pi^2*(m^2+n^2)`. The raw Euclidean square has area one;
probability normalization of the L2 measure is not an eigenvalue rescaling.
Together with the accepted regularization this gives analytic continuation
at zero, with value -1, for that computed original differential spectrum.

## Reuse for the incoming source-level API

Incoming `ForwardSquareOperatorDirichletAgreement.lean` at commit
`4a41f4c281be049ead29e2f8c3baeb3f67c5b8e3` has git blob
`9138951e8f3486312e5004e630992ab4c003f463`. Its source explicitly says it has
not been compiled. It is preserved byte-for-byte; this note does not accept
its declarations or its uncompiled derivative dependency.

Its separate namespace `ArithCoh.Jorgenson.ForwardSquareSpectral` can retain
its public API while becoming thin wrappers around the accepted producer:

- Use `ForwardSquareSpectralZetaDirichlet` as the direct checked import.
- Identify its `squareEigenvalue` with the accepted identical definition.
- Reuse `squarePositiveHeat_eq_theta` and `squarePositiveHeat_mellin` for
  `square_positiveHeat_eq_theta` and `square_positiveHeat_mellin`.
- Unfold its `squareSpectralDirichlet` and use the symmetry of
  `squareRegularizedZeta_dirichlet` for `squareSpectralDirichlet_eq_regularized`.
- The accepted `squareRegularizedZeta_hasSum` supplies summability directly.

These are source-level integration recommendations, not checked wrappers.
Any wrapper patch still requires its own small producer and ordinary audit.
No derivative-at-zero source is needed for the Dirichlet identification.

## Remaining boundaries

Incoming `ForwardSquareMellinDerivative.lean` at `69d3eb7f` is also explicitly
uncompiled. The independently frozen derivative candidate has been given
`...squareRegularizedZeta_deriv_zero_eq_finitePart` as its distinct theorem
name to avoid collision with that source's `...squareRegularizedZeta_deriv_zero`.
Neither derivative source is declared accepted by this note.

The actual Kronecker finite-part / eta evaluation, paper-level d-Laplacian
convention comparison, genuine elliptic anchor and geometric degeneration
remain separate proof obligations. Incoming affine Jacobian and infinity
chart identities are relevant local algebraic candidates, but do not by
themselves construct a compact surface, glued family, homology marking or
period comparison. No inference about the other publisher's identity is
made from Git author metadata.
