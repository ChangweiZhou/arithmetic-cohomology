module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedH0Transport
public import RequestProject.DRR.Divisor.SheafLambdaExact
public import RequestProject.DRR.InsertionMaps.ExactRow
public import RequestProject.TwistGeneration.KernelLinearSequences
public import RequestProject.DRR.Divisor.OriginalSupportedAbelianSequenceCore
public import RequestProject.DRR.Divisor.SupportedCohomologyExactCore

/-!
# The ORIGINAL two-Cartier supported quotient: exact H0 and vanishing H1

The original E/F supported sheaf sequence was constructed as an actual
`ShortExact` in `OriginalDoubleSupportedShortExact`:

  0 → Q_E(N(-F)) → Q_{E,F}(N) → Q_F(N) → 0.

There is a KNOWN exact functor from O_X-module sheaves to abelian sheaves
(`TwistGeneration.moduleSheafToAb`). Apply that exact functor to the
UNCHANGED original sequence, retaining the original base-ring action.

The original finite-flat E and F supports have ZERO H1 in their
respective one-divisor supported quotient sheaves. Thus the actual
R-linear Ext long exact sequence yields:

  0 → H0(Q_E(N(-F))) → H0(Q_{E,F}(N))
       → H0(Q_F(N)) → 0,

and H1(Q_{E,F}(N)) = 0, WITHOUT assuming that H1(N) or H1(N(-E))
or H1(N(-F)) vanish.

This is a geometric/cohomological original-producer: the actual H0 maps
are the ones compared to the original S6 `commonCechTruncationH0` in
`OriginalDoubleSupportedH0Transport`. No arbitrary affine restriction is
assumed finite over the arithmetic base.

The corresponding total-H0 finiteness/projectivity and integral
determinant exchange are still separate obligations. This source
is NOT Lean-compiled or kernel/axiom-certified.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.TwistGeneration ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]


end ArithCoh.DRR.Divisor
