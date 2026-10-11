# Canonical unit metric on the original complex fibre

## Scope

This milestone supplies the canonical positive smooth coefficient metric on
the genuine pullback of the structure sheaf, in the existing
`ComplexFibreSmoothLineCoefficientMetric` type. It closes the concrete
nonvanishing and frame-transport part of critical-path gate G0a.

It is not a completed scalar Green construction or a proof of Faltings's
determinant insertion theorem. The canonical measure, the normalized scalar
operator comparison, its constant zero mode, the Green kernel, and the
diagonal regular part remain independent obligations.

## Construction

1. `PulledUnitFrame` evaluates the already constructed genuine base-change
   isomorphism on every algebraic open. This is a global algebraic frame.
2. The original pulled-back unit section has coordinate one in that frame.
   Every other algebraic frame sends that unit to an invertible regular
   function; every complex-valued ring evaluation is therefore nonzero.
3. `ComplexFibreCanonicalUnitMetric` uses the existing actual analytic
   frame-transition coefficient to this global frame. The new equality
   `complexFibreCanonicalUnitCoefficient_eq_evaluated_section` identifies it
   with evaluation of the actual pulled-back section on the original frame
   open. It is not an independently supplied coefficient function.
4. Existing transition analyticity and nonvanishing give smooth positive
   weights `h_i = normSq(u_i)^(-1)`. The actual cocycle proves the required
   inverse metric transition law. These weights make the genuine global unit
   have squared norm one in every chart.
5. The uniqueness endpoint proves that any metric with this unit norm has
   exactly these weights on all chart targets. No partition is chosen.

The constructed metric and all its properties depend only on the existing
arithmetic curve, embedding and smooth-relative-dimension-one hypothesis.
No nonzero-section, frame isometry, Green asymptotic, or metric compatibility
hypothesis is introduced to construct it. Uniqueness naturally quantifies
over another metric satisfying the prescribed unit normalization.

## Original-source normalization

G. Faltings, *Calculus on arithmetic surfaces*, Annals of Mathematics 119
(1984), 387–424, DOI [10.2307/2007043](https://doi.org/10.2307/2007043).
The user-supplied original scan was read and its printed pages 392–394 were
rendered and visually inspected. PDF SHA256:
`1b6637e294c1d7de109f1c6180d138e295c66f6768ffd194d5aeac21113623a5`.

The source uses the Hermitian pairing `(i/2) integral omega wedge conjugate(eta)`
on holomorphic one-forms. Its canonical probability form on p.393 is
`mu = (i/(2g)) sum_j omega_j wedge conjugate(omega_j)`. This must not be
silently replaced by an arbitrary smooth area form or the residual Arakelov
area of the cotangent metric.

On the same page the positive operator is defined by
`partial dbar f = -(pi Delta(f)/(2g)) sum_j omega_j wedge conjugate(omega_j)`.
For `mu = rho dx dy`, the coordinate calculation gives
`Delta_F = -(1/(2 pi rho)) (partial_xx + partial_yy)`.
This calculation is source analysis, not a Lean operator-comparison theorem.
The current integrated dbar convention has Wirtinger half derivatives, so
any eventual comparison with its closed `T* T` must justify the factor
`2/pi`, the measure, and the common closed domain.

The source's additive `g = log G` has **positive** `log|z|` singularity on
p.394; **minus** that function is the inverse kernel of the positive
operator. The later Green construction must retain this sign and the actual
zero-mean normalization. No diagonal value of the additive integration
representative may substitute for the logarithmic regular part.

## Next strict gate

Use the constructed unit metric in the original integrated line carriers.
Compare their scalar smooth core and closed generator with the source's
operator at the stated factor. Construct the canonical probability form
from original holomorphic differentials independently. Only after these
identifications may the existing two-point heat construction yield the
source-normalized Green inverse and its regular part.

The paper starts with a connected compact Riemann surface of positive
genus. This metric construction needs neither restriction. Any later claim
that the entire scalar zero eigenspace consists of constants must separately
retain or establish connectedness; smooth relative dimension one does not
imply it. The positive-genus canonical probability form and the separately
specified genus-zero case must also remain distinct.

## Verification

The accompanying verification JSON records exact source hashes, bounded
local commands, results and selected recursive axiom output. This is a
focused source check, not a whole-project or Faltings-root build. No hosted
workflow is part of this milestone.
