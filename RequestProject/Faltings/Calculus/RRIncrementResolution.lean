import RequestProject.Faltings.Calculus.ArithmeticRiemannRoch_Lemma3
import RequestProject.Faltings.Calculus.ArithmeticRiemannRoch_Defs
import RequestProject.Faltings.Calculus.InfiniteMoveArchimedean

/-!
# Resolution of the three RR increment rules

The end-to-end arithmetic Riemann–Roch theorem
(`rr_with_noether_constant_of_three_rules` in `NoetherToRRReverse.lean`)
takes three increment rules as hypotheses:
- `hHorizontal`: χ-increment for horizontal (section) divisors
- `hVertical`: χ-increment for vertical (fibre component) divisors
- `hInfinite`: χ-increment for infinite fibres

This module resolves each increment rule from minimal geometric data,
using the already-proved algebraic infrastructure. The increments are
provided in the `match` form
`χ(d+c) - χ(d) = ½·(pair(d+c, d+c-ω) - pair(d, d-ω))`,
which is what the proved lemmas establish directly.
By bilinearity of `ipair` this is equivalent to the
`½·pair(c, 2d+c-ω)` form used in `NoetherToRRReverse.lean`.

## Horizontal (sections)
`section_move_match` (PROVED in `ArithmeticRiemannRoch_Lemma3.lean`):
given `SectionMoveData R` (with `adjunction` and `chi_pullback`),
proves the χ-increment for a section move.

## Vertical (fibre components)
`comp_move_match` (PROVED in `ArithmeticRiemannRoch_Lemma3.lean`):
given `FibreComponentData R` (with `chi_change` and `bridge`),
proves the χ-increment for a component move.
The `bridge` field is PROVED by `fibre_bridge`
(`FibreComponentGeometry.lean`); `chi_change` is the curve-RR increment.

## Infinite fibres
`scalingLaw_gives_match` (PROVED in `InfiniteMoveArchimedean.lean`):
given `ArchimedeanScalingLaw`, rewrites the χ-scaling law in
intersection form.

The remaining geometric inputs (explicit, named, minimal):
- `SectionMoveData.adjunction`: `(S,S) = -(S,ω)` for a section
- `SectionMoveData.chi_pullback`: χ-increment from the section insertion SES
- `FibreComponentData.chi_change`: curve-RR increment on the component
- `ArchimedeanScalingLaw.chi_scale`: archimedean χ-scaling (Theorem 1(ii))
-/

set_option autoImplicit false

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings

variable {D : Type*} [AddCommGroup D]

/-- Horizontal increment from `SectionMoveData`, in `match` form.
    This is `section_move_match`, re-exported for the resolution ledger. -/
theorem horizontal_increment_of_sectionData
    (R : RRData D) (S : SectionMoveData R) (d : D) :
    R.chi (d + S.sect) - R.chi d
      = 1 / 2 * (R.ipair (d + S.sect) (d + S.sect - R.omega)
          - R.ipair d (d - R.omega)) :=
  section_move_match R S d

/-- Vertical increment from `FibreComponentData`, in `match` form.
    This is `comp_move_match`, re-exported for the resolution ledger. -/
theorem vertical_increment_of_componentData
    (R : RRData D) (C : FibreComponentData R) (d : D) :
    R.chi (d + C.comp) - R.chi d
      = 1 / 2 * (R.ipair (d + C.comp) (d + C.comp - R.omega)
          - R.ipair d (d - R.omega)) :=
  comp_move_match R C d

end ArithCoh.Faltings.Calculus
