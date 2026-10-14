# Original horizontal/vertical stalk attachment

Source base: Faltings `1ba86ff5d2cc8796f2b4527e49de354a77321213`.

## Checked A1 equation

`OriginalHorizontalVerticalStalkComap.lean` now proves, for the original projective-flat arithmetic curve `C`, its actual finite-flat horizontal Cartier divisor `E`, a nonzero finite prime `v`, and a point of the genuine meeting fibre:

- `originalHorizontalVertical_stalkComap`: the germ of the pulled-back original vertical ideal equals the image of the original surface vertical stalk kernel under `E.ι.stalkMap`.
- `originalHorizontalVertical_meeting_stalkKernel_actual`: the kernel of the literal meeting-fibre stalk map equals that same original surface-ideal image.

No stalk-comap equation, kernel comparison, Artinianity or length conclusion is assumed. The original meeting morphism and local ideals are reused from the existing forward sources. These are the actual equations isolated by `OriginalHorizontalVerticalStalkComapCriterion`, rather than an alternative model of the meeting scheme.

Both producers and the ordinary three-declaration axiom audit passed under Lean 4.28.0 and the pinned Mathlib source. All reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The 18-source closure reuses 15 accepted project families, including Mumford's unchanged original curve-record prefix. Detailed invocation, source and artifact evidence remains local.

## Atomic source integration

Thirteen existing base/meeting/local-ideal declarations move into `OriginalHorizontalVerticalLocalCore`. Their original public names and mathematical definitions are retained. Two incoming API spellings are corrected: the closed-point theorem's namespace, and the implicit named arguments of `pullback.condition`.

The three original forward modules retain every previous import and all remaining declaration bodies, and import the new core. These broad compatibility facades were not compiled in this bounded check. All newly introduced module/public-import edges target module-header sources; no known ordinary-source public-import mismatch is being deferred.

## Next existing consumers

A1's kernel-comparison premise is now produced. Reuse `quotientKerSupEquivQuotientMap`, `originalHorizontalVertical_surfaceQuotientEquivFibreStalk`, and the genuine fibre-stalk Artinian/finite-length producers from `ForwardVerticalStalkQuotientComparison` and `ForwardVerticalFibreStalkArtinian`. Their current broad consumer closures still need validation and direct attachment to this theorem; no new quotient or intersection-number model is needed.

The arithmetic `hVertical` increment still requires its original cohomology/determinant-degree and intersection comparison. The existing insertion short exact sequence, `SheafLambdaExact`, residue-cardinality and finite-degree producers are reusable inputs, with the vertical quotient's H1 retained. Local finite length alone does not prove that increment. The horizontal same-insertion Green norm, infinite increment and divisor decomposition remain separate RR obligations.
