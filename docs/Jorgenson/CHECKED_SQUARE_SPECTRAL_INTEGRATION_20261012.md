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
its declarations or its uncompiled derivative dependency. This paragraph
records the earlier review: the external owner subsequently removed that
duplicate module in commit `4b13ef48`, retaining the checked producer.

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
The later source-bound local acceptance below supersedes the earlier
uncompiled status only for the exact archived derivative attempt03.

The actual Kronecker finite-part / eta evaluation, paper-level d-Laplacian
convention comparison, genuine elliptic anchor and geometric degeneration
remain separate proof obligations. Incoming affine Jacobian and infinity
chart identities are relevant local algebraic candidates, but do not by
themselves construct a compact surface, glued family, homology marking or
period comparison. No inference about the other publisher's identity is
made from Git author metadata.

## Local derivative acceptance and collision boundary (15:30 UTC)

The exact archived `ForwardSquareZetaDerivativeZero.lean` attempt03 passed
producer and ordinary audit in session76300, captured at14:48:33 UTC.
Its SHA256 is `1d9a130012d396ca75fc61c92fe0b56921516768f821602dd774aa884c1afcae`;
the audit SHA256 is
`f71165398502ba527268e5691bd1eaa9f42428ef9c86d9b918b35fc02d1e7c03`.
All three audited endpoints use only the standard three axioms:
`squareRegularizedZeta_hasDerivAt_zero`,
`squareRegularizedZeta_deriv_zero_eq_finitePart`, and
`squareZetaRegularizedDeterminant_eq_finitePart`, in
`ArithCoh.Jorgenson.ForwardThetaGaussian`.

This local acceptance is **not yet a published checked milestone**. The exact
source, audit, genuine setups, compiler rows, and terminal are preserved in
`verification/square-zeta-derivative-zero-20261012/attempt03/`.
Its binding SHA256 is
`092cf0cf857cbf8c3d869bf72834e109c3f1fd8cdd67f71daa9d94e5734473f7`;
its terminal SHA256 is
`b92fc4d889be0d3edcc0a5a2ab4ed7aa40ca8e48e5fa91bb5691222ddd3da6e6`.
The result evaluates the derivative using the actual unevaluated finite part,
not the eta value.

The external derivative at `ee3d2200`, still present at
`10ce572293b3e9f1ae989e7fe00d155ff128f30b`, has blob
`8297c61f58be364436fd85189c4582af2ba7695f`.
Its determinant definition and determinant theorem names collide with
accepted03. Its larger proof source has **not** inherited accepted03's check.
The local attempt04 renames those two identifiers to
`squareSpectralRegularizedDeterminant` and its theorem; SHA256
`fc7709d80f8fcd811859965ad1c6de6bf99ac57d876e84a0b780a3d44c9573ec`.
It remains preserved and **uncompiled**, with no revived compiler grant.
Prefer one owner's checked derivative producer plus thin API reuse over
building a second determinant calculation. No external source was edited.

The five incoming Kronecker inputs RowKernel, RowIntegral, GammaFactor,
RationalRow, and MonotoneError have unchanged imports and byte-identical
bodies from `@[expose]` onward to the corresponding preserved local drafts.
Their headers differ. All five remain source-only, and continuation belongs
to the external paper stream. Exact hashes and comparisons are in the local
`verification/drr-integration-reconciliation-20261012T1530/REVIEW.json`.

## Normalization dictionary for DRR integration

Source pin: main `1daf1c6024ef2d7798601c6f4c74ba09e54fff33`.
Eight relevant source files were compared byte-for-byte with that remote pin.
Paper pin: `DelConstant_JJ_30May2019.pdf`, SHA256
`4d5994f70df575f0b87a0a04cc2d96c7d07e45d84e04a669f755dff925c9c9b4`.
Page44 was also visually inspected.

- Paper pages2–3 define detH(E) as detH0 tensor (detH1) inverse and H as
  **squared norm**. Equation(0.4) orients the map from detH(E)^12 to
  O(Delta)^r tensor <K,K>^r tensor <detE,detE tensor K^-1>^6 tensor IC2(E)^-12.
  Page44 calls pi_E(Upsilon) its image. These passages do not specify reversal
  of that whole map or dualization of the whole determinant line.
- M5 uses ordinary generator norms and forward-map defect
  d = -log(norm(mu)*Ntarget/Nsource). Tensor power n multiplies d by n.
- `DeligneIsomInput b` in QuillenHeatZeta_Lemma7 requires norm ratio exp(b/2),
  hence d=-b/2. The same-carrier, same-map DRR comparison d=a_DRR therefore
  corresponds formally to b=-2*a_DRR. This is only parameter conversion;
  it supplies no actual universal constant or geometric map identification.
- Keep a_J, a_W, and b distinct. DeligneConstant_Lemma1 defines the paper
  formula a_J; QuillenHeatZeta_Lemma5 and DRR's ofWentworth use a_W=-a_J.
  That formula identity does not identify the operator or metrics.
- Printed page44(9.1) has +2*r*a_J in the squared-norm source/target equation,
  giving d=+r*a_J. DeligneConstant_Lemma4.quillen_id explicitly assumes
  -2*r*a_J, giving d=-r*a_J if its h-values represent log H. These are
  different source conventions, not interchangeable checked geometric facts.
- Printed(9.2)/(9.3) shift the ordinary source log-norm by +a_J and target
  log-norm by +(1-r)*a_J. With the literal positive(9.1), their difference
  is 2*r*a_J; the wrapper's negative hypothesis cancels it. Norm-versus-
  squared-norm conversion alone does not resolve the discrepancy.
  This remains an **unresolved source-convention finding**, not a correction
  or claim of an error in the paper. The local packet contains no separate
  erratum; its Additional Remarks on pages35 and45 do not resolve this sign.
- Page7 fixes Delta_d=2*Delta_dbar and Delta_c=Delta_d/(2*pi).
  Probability normalization of the L2 measure alone leaves eigenvalues
  unchanged. Zero-mode removal does not supply the H0/H1 determinant norms.
- Theorem7.4 on pages40–41 explicitly uses hF=log HF and hQ=log HQ with
  hF-hQ=-c_Delta,Ar(X)-2*log(2*pi). The corresponding ordinary norm ratio
  is exp(-c/2-log(2*pi)). Identifying the generic `faltingsOfQuillen Q b`
  constructor with this actual Faltings metric would therefore require
  b=-c-2*log(2*pi); its freely chosen parameter is not thereby a genus-only
  constant.

Useful producer split: the paper stream owns its actual map and metric
comparison; DRR owns the GAGA/integral determinant identification; Wentworth
owns the actual integrated spectral-norm-to-M5 adapter. The existing
degree-one spectral/L2 identity has twelfth-power defect6*Re(zeta1'(0))
on the same actual determinant vector. It does not fill the universal
Deligne comparison. No new proof or compiler call is asserted by this note.
