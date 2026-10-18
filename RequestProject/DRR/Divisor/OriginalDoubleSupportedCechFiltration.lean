module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedFiltration
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedCech

/-!
# The original global two-Cartier SUPPORTED filtration in S6 Čech maps

We have ACTUAL finite-flat supported sheaves
  Q_E(N(-F)) := i_{E*} i_E^*(N(-F))
  Q_F(N)     := i_{F*} i_F^* N
and the canonical total quotient sheaf
  Q_{E,F}(N) := coker(N(-F)(-E) -> N).

The preceding geometric source constructs the original sheaf maps
  Q_E(N(-F)) -> Q_{E,F}(N) -> Q_F(N)
and proves their composite zero. It also identifies Q_E(N(-F))
as the true categorical cokernel of the E-insertion, using the
ORIGINAL short-exact divisor sequence.

This file sends those SAME geometric maps to the UNCHANGED original
S6 `commonCechTruncation` complex, and proves the actual
commuting square with BOTH original ambient insertion maps:

  N(-F)  ----> N
   |             |
   v             v
  Q_E(N(-F)) -> Q_{E,F}(N).

The lower-left carrier is the actual finite-flat supported quotient
whose H0 data were already proved finite projective by
`curveInsertionQuotientH0_projective`. The upper arrows use
the genuine original two-term S6 source maps. No arbitrary
chart R-finiteness, vanishing of H¹(N), comparison scalar,
or class-level RR is assumed.

The remaining producer is to prove finite/projective H0 of the TOTAL
quotient from this global extension, construct and compare its
original integral determinant lattice against BOTH quotient
filtrations, then prove the signed actual two-stage
`arithmeticInsertion` equality.

No Lean compilation or axiom printing.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The actual supported E-quotient inclusion into the original
total double-Cartier quotient, represented in the SAME S6
truncation, not an isomorphism of independently invented lattices. -/
def originalDoubleSupportedCechFromInner
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (commonCechTruncation C (restrictQuot E.ι (twistDown F.ι N)))
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N)) :=
  commonCechTruncationMap C
    (originalInnerSupportToDoubleQuotient C E F N hN)

/-- The ORIGINAL S6 finite-flat E-restriction followed by the
TOTAL quotient inclusion agrees with the ORIGINAL F-kernel
inclusion followed by N -> Q_total. Equality is on the
original full two-term Čech chain maps, retaining their
integral degree-one cycle/cokernel information. -/
theorem originalDoubleSupportedCech_filtrationSquare
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleSupportedCechFromInner C E F N hN).comp
      (ExtensionModel.ambientProjection
        (curveInsertionExact C E (twistDown F.ι N)
          (locallyRankOne_twistDown F.ι N F.cartier hN))) =
    (originalDoubleQuotientCechProjection C E F N).comp
      (ExtensionModel.ambientInjection
        (curveInsertionExact C F N hN)) := by
  rw [curveInsertionExact_projection C E (twistDown F.ι N)
    (locallyRankOne_twistDown F.ι N F.cartier hN),
    curveInsertionExact_injection C F N hN]
  change
    (commonCechTruncationMap C
      (originalInnerSupportToDoubleQuotient C E F N hN)).comp
      (commonCechTruncationMap C
        (insertionSequence E.ι (twistDown F.ι N)).g) =
    (commonCechTruncationMap C
      (originalDoubleSupportedQuotientProjection C E F N)).comp
      (commonCechTruncationMap C (insertionSequence F.ι N).f)
  rw [← commonCechTruncationMap_comp,
    ← commonCechTruncationMap_comp]
  exact congrArg (commonCechTruncationMap C)
    (originalInnerSupportToDoubleQuotient_projection C E F N hN)

/-- The same true supported filtration is a complex after passage to
the unchanged ORIGINAL S6 Čech functor: the composite of its two
actual maps equals the image of the ZERO original sheaf map.
This preserves the entire original cycle term and does not
conflate the supported quotient with a quotient of global H0(N). -/
theorem originalDoubleSupportedCech_filtrationZero
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleQuotientCechToLast C E F N).comp
      (originalDoubleSupportedCechFromInner C E F N hN) =
    commonCechTruncationMap C
      (0 : restrictQuot E.ι (twistDown F.ι N) ⟶
        restrictQuot F.ι N) := by
  change
    (commonCechTruncationMap C
      (originalDoubleSupportedQuotientToLast C E F N)).comp
      (commonCechTruncationMap C
        (originalInnerSupportToDoubleQuotient C E F N hN)) = _
  rw [← commonCechTruncationMap_comp,
    originalDoubleSupportedFiltration_zero C E F N hN]

end ArithCoh.DRR.Divisor
