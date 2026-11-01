# Actual scalar and canonical unit-line smooth cores

## Checked scope

The canonical unit metric is now connected to the original global smooth scalar
space and the original smooth unit-line descent space. This closes the smooth
core and mixed pairing part of the scalar comparison gate; it does not identify
the closed scalar generator or construct the Green kernel.

* `ComplexFibreScalarUnitCore` multiplies an actual smooth scalar by the evaluated
  canonical unit in every existing algebraic frame. Analyticity and the genuine
  frame cocycle prove smoothness and descent. Evaluation in the unit frame proves
  injectivity, and the actual canonical metric gives its scalar pointwise norm.
* `ComplexFibreUnitScalarReconstruction` evaluates an arbitrary original section
  in the canonical unit frame at each genuine curve point. The existing descent
  law proves independence of chart center and equality to original smooth local
  representatives. This proves global manifold smoothness and both inverse
  identities, yielding `complexFibreScalarUnitCoreEquiv`.
* `complexFibreScalarToUnitCore_dbar` identifies the literal original line dbar
  with the scalar dbar times the actual unit coefficient. It uses the existing
  Wirtinger half derivatives and proves holomorphic unit differentiation is zero.
* `ComplexFibreCanonicalScalarPairing` transports through the existing top-open
  equivalence to the precise source of the original integrated pairing. The full
  mixed Hermitian pairing, not only its diagonal, becomes the literal scalar
  partition-weighted chart integral with the original area density `A`.

None of the inverse map, global scalar smoothness, metric normalization,
intertwining equation, or pairing identity is supplied as a hypothesis. The only
geometric inputs are the original arithmetic curve, embedding, smooth relative
dimension one, and for integration the existing genuine partition `P` and area
coefficient density `A`. No fresh scalar regularity predicate replaces the
pre-existing global smooth scalar submodule.

## Original-paper normalization and remaining gate

The source remains G. Faltings, *Calculus on arithmetic surfaces*, Annals of
Mathematics 119 (1984), 387–424, DOI
[10.2307/2007043](https://doi.org/10.2307/2007043). The original scan's printed
pages 392–394 were visually verified for the preceding canonical-unit milestone;
its SHA256 is
`1b6637e294c1d7de109f1c6180d138e295c66f6768ffd194d5aeac21113623a5`.

The paper's canonical probability form is built from an orthonormal basis of
holomorphic differentials, `mu = (i/(2g)) sum omega_j wedge conjugate(omega_j)`.
The area density `A` in the present theorem is still the existing explicit
geometric input. It has not been identified with this canonical form.

The positive operator on printed p.393 is locally
`Delta_F = -(1/(2 pi rho)) (partial_xx + partial_yy)` for `mu = rho dx dy`.
The repository's dbar convention leads formally to the factor `2/pi` relative
to the integrated `T* T`. The present theorem preserves the exact smooth dbar
expression, but is not yet a comparison of adjoints, closed domains or generators.
The constant zero mode still needs connectedness. Positive genus and the actual
holomorphic differential basis remain necessary for the canonical probability
form.

The additive source Green function is `log G`, with positive `log|z|` singularity;
its negative gives the positive inverse kernel. Neither the normalized inverse
nor the continuous logarithmic regular part is produced by this milestone.

## Verification scope

The accompanying source-matched receipts record bounded local kernel checks and
selected recursive axiom outputs, with Lean 4.28.0 and pinned Mathlib
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`. These are focused checks of the exact
listed sources. They are not a whole-project build or a hosted workflow.
