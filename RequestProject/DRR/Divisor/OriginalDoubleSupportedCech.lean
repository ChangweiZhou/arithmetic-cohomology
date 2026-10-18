module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedQuotient
public import RequestProject.DRR.Divisor.CurveInsertionSequence
public import RequestProject.SerreLambda.CommonCechH0Naturality

/-!
# The ORIGINAL global double-Cartier quotient maps in the S6 Čech model

The new double quotient is the actual sheaf cokernel of the
ORIGINAL N(-F)(-E) -> N. This module passes precisely that quotient,
its E/F order-change and both supported restriction maps into the
UNCHANGED ambient S6 commonCechTruncation complex.

The original one-divisor E and F restriction chains now factor
through the same global total quotient complex. This is an
actual two-term chain-map equality, not merely a Picard class or
an isomorphism after extending scalars.

The degree-one original cycle terms and their cokernels are
retained. There is NO claim that the commonCechTruncation of the
total cokernel has finite-projective cohomology, that its
H¹ vanishes, or that the cokernel is the represented Cartier SUM
divisor. Proving finite-flat global supported quotient H⁰,
the canonical quotient-lattice determinant transport, and the
graded two-stage S6 insertion equality remain open.

Uncompiled Lean source candidates; no executed axiom audit.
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

/-- The ORIGINAL quotient-map chain morphism from unchanged S6
Cech truncation of N to the true original double quotient. -/
def originalDoubleQuotientCechProjection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    TwoTermHom (commonCechTruncation C N)
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N)) :=
  commonCechTruncationMap C
    (originalDoubleSupportedQuotientProjection C E F N)

/-- The true original supported restriction to F from the
global common quotient, on the SAME original S6 complex. -/
def originalDoubleQuotientCechToLast
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    TwoTermHom
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))
      (commonCechTruncation C (restrictQuot F.ι N)) :=
  commonCechTruncationMap C
    (originalDoubleSupportedQuotientToLast C E F N)

/-- The exact ORIGINAL S6 geometric F-restriction is the composite
through the true common global double-Cartier quotient. This is a
chain-map equality preserving the full degree-one Cech carrier. -/
theorem originalDoubleQuotientCechToLast_factorization
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleQuotientCechToLast C E F N).comp
      (originalDoubleQuotientCechProjection C E F N) =
        ExtensionModel.ambientProjection (curveInsertionExact C F N hN) := by
  calc
    _ = commonCechTruncationMap C
      (originalDoubleSupportedQuotientProjection C E F N ≫
        originalDoubleSupportedQuotientToLast C E F N) :=
      (commonCechTruncationMap_comp C _ _).symm
    _ = commonCechTruncationMap C (insertionSequence F.ι N).g := by
      rw [originalDoubleSupportedQuotientToLast_projection C E F N]
    _ = ExtensionModel.ambientProjection
        (curveInsertionExact C F N hN) :=
      (curveInsertionExact_projection C F N hN).symm

/-- ORIGINAL E-support restriction through the SAME global double
quotient, using the concrete sheaf order swap, not a chosen
comparison class or determinant scalar. -/
def originalDoubleQuotientCechToFirst
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))
      (commonCechTruncation C (restrictQuot E.ι N)) :=
  commonCechTruncationMap C
    (originalDoubleSupportedQuotientToFirst C E F N hN)

/-- The ORIGINAL E-restriction factors through the SAME actual
double-Cartier quotient as F, even though E and F insert in
different orders. No H¹ of N or its kernel is killed. -/
theorem originalDoubleQuotientCechToFirst_factorization
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleQuotientCechToFirst C E F N hN).comp
      (originalDoubleQuotientCechProjection C E F N) =
        ExtensionModel.ambientProjection (curveInsertionExact C E N hN) := by
  calc
    _ = commonCechTruncationMap C
      (originalDoubleSupportedQuotientProjection C E F N ≫
        originalDoubleSupportedQuotientToFirst C E F N hN) :=
      (commonCechTruncationMap_comp C _ _).symm
    _ = commonCechTruncationMap C (insertionSequence E.ι N).g := by
      rw [originalDoubleSupportedQuotientToFirst_projection
        C E F N hN]
    _ = ExtensionModel.ambientProjection
        (curveInsertionExact C E N hN) :=
      (curveInsertionExact_projection C E N hN).symm

/-- Actual ORIGINAL S6 comparison of the two global double-supported
quotient complexes, induced by the true sheaf cokernel isomorphism. -/
def originalDoubleQuotientCechSwap
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C F E N)) :=
  commonCechTruncationMap C
    (originalDoubleSupportedQuotientSwap C E F N hN).hom

/-- The actual common-double-quotient S6 order-change commutes with
the ORIGINAL quotient projection from N, before homology,
determinant functors, or scalar extension. -/
theorem originalDoubleQuotientCechSwap_projection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleQuotientCechSwap C E F N hN).comp
      (originalDoubleQuotientCechProjection C E F N) =
        originalDoubleQuotientCechProjection C F E N := by
  calc
    _ = commonCechTruncationMap C
      (originalDoubleSupportedQuotientProjection C E F N ≫
        (originalDoubleSupportedQuotientSwap C E F N hN).hom) :=
      (commonCechTruncationMap_comp C _ _).symm
    _ = commonCechTruncationMap C
      (originalDoubleSupportedQuotientProjection C F E N) := by
      rw [originalDoubleSupportedQuotientSwap_projection C E F N hN]
    _ = originalDoubleQuotientCechProjection C F E N := rfl

end ArithCoh.DRR.Divisor
