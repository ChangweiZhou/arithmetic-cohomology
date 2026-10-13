module

public import RequestProject.DRR.Divisor.OriginalDoubleKernelTotalS6Exact
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedS6FiniteModel
public import RequestProject.DRR.Divisor.CurveInsertionSequence
public import RequestProject.DRR.InsertionMaps.ExtensionSequence

/-!
# R24: a genuine TWO-STAGE finite projective Cartier insertion tower

The prior D2 frontier was not the source S6 3-by-3 diagram: that was
constructed in Round 23. Its remaining obstruction is a *compatible
finite projective model* of the TWO consecutive original insertions,
which retains the original nonacyclic degree-one extension data.

Instead of asserting projectivity for raw Cech cochains, choose
the repository's actual finite-projective model of the ORIGINAL
double-kernel sheaf N(-F)(-E). Apply the PREEXISTING proven
`curveInsertionMiddleModel` twice:

  M_A → M_B → M_C
  N(-F)(-E) → N(-F) → N.

The first finite extension is the actual E-insertion into N(-F);
the second finite extension is the actual F-insertion into N.
Both finite differentials carry the original connecting classes
in their upper-right blocks, and ALL degree-one terms are the
same ORIGINAL finite projective module M_A.P1.

Independently, form a DIRECT finite extension of this SAME
original kernel model by the original total quotient
Q_{E,F}(N). The latter's actual H0 projectivity, finiteness,
and H1=0 were geometrically sourced in R22–23; its Cech smart
truncation was proved exact with the original double kernel.
This direct extension has the SAME kernel model and SAME
original degree-one finite-projective term, without assuming
any raw Cech term is finitely generated over O_K.

All declared finite models are ACTUAL `FiniteProjectiveModel`
objects augmented to the original unchanged S6 complex of
their corresponding sheaves. This is a source-only candidate:
no Lean compilation, axiom audit or CI was performed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- A genuine finite projective model of the ORIGINAL double
Cartier kernel S6 complex, including its possible H1 torsion. -/
def originalTwoStageKernelFiniteModel
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C
        (twistDown E.ι (twistDown F.ι N))) :=
  commonCechFiniteModel C
    (twistDown E.ι (twistDown F.ι N))
    (locallyRankOne_twistDown E.ι (twistDown F.ι N) E.cartier
      (locallyRankOne_twistDown F.ι N F.cartier hN))

/-- First ORIGINAL compatible finite extension: genuine insertion
E into N(-F). Its original H1 extension class and degree-one
kernel model are retained. -/
def originalTwoStageIntermediateFiniteModel
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C (twistDown F.ι N)) :=
  curveInsertionMiddleModel C E (twistDown F.ι N)
    (locallyRankOne_twistDown F.ι N F.cartier hN)
    (originalTwoStageKernelFiniteModel C E F N hN)

/-- Second ORIGINAL compatible finite extension, applying the
actual F-insertion to the FIRST constructed finite model.
Its augmentation goes to the original unchanged S6 complex of N. -/
def originalTwoStageAmbientFiniteModel
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    FiniteProjectiveModel (𝓞 K) (commonCechTruncation C N) :=
  curveInsertionMiddleModel C F N hN
    (originalTwoStageIntermediateFiniteModel C E F N hN)

/-- The SAME original double-kernel model can be extended directly
by the original global supported total quotient Q_EF(N).
The middle model is finite projective by the PREEXISTING
extension producer; no line-sheaf or raw-affine finiteness
assumption is imposed on Q_EF. -/
def originalTotalDirectAmbientFiniteModel
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    FiniteProjectiveModel (𝓞 K) (commonCechTruncation C N) := by
  haveI := originalDoubleSupportedS6H0_projective C E F N hN
  haveI := originalDoubleSupportedS6H0_finite C E F N hN
  haveI := originalDoubleSupportedS6H1_subsingleton C E F N hN
  exact ExtensionModel.middleModel
    (originalDoubleKernelTotalS6Exact C E F N hN)
    (originalTwoStageKernelFiniteModel C E F N hN)

/-- No degree-one replacement is made in the first compatible
extension: the finite model degree-one carrier stays M_A.P1. -/
theorem originalTwoStageIntermediate_degreeOne
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoStageIntermediateFiniteModel C E F N hN).P1 =
      (originalTwoStageKernelFiniteModel C E F N hN).P1 := rfl

/-- The SECOND compatible extension keeps the SAME original
degree-one module, hence its full possible H1 torsion. -/
theorem originalTwoStageAmbient_degreeOne
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoStageAmbientFiniteModel C E F N hN).P1 =
      (originalTwoStageKernelFiniteModel C E F N hN).P1 := rfl

/-- The DIRECT total-supported extension keeps exactly the same
degree-one kernel model as the two successive insertions. -/
theorem originalTotalDirectAmbient_degreeOne
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTotalDirectAmbientFiniteModel C E F N hN).P1 =
      (originalTwoStageKernelFiniteModel C E F N hN).P1 := rfl

end ArithCoh.DRR.Divisor
