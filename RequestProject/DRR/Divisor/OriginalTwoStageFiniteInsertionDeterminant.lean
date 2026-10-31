module

public import RequestProject.DRR.Divisor.OriginalTwoOrderFiniteTowerComparison
public import RequestProject.DRR.Divisor.CurveInsertionKernelCoherence
public import RequestProject.DRR.PairingMaps.InsertionCoherence

/-!
# Actual nonacyclic integral insertion determinants of the finite two-stage tower

The original finite-projective extension tower was built from
M_A = actual original S6 model of N(-F)(-E),
M_B = compatible actual E-insertion extension model of N(-F),
M_C = compatible actual F-insertion extension model of N.

The complete original S6 augmentations of its two insertion
maps have been proved. Here we attach the REPOSITORY'S ORIGINAL
`curveInsertionToModel` integral determinant maps to exactly
those three finite models. The existing geometric insertion
producer includes:
* the same true Cartier kernel/quotient sheaf maps,
* the entire original degree-one extension-block determinant,
* the normalized cone correction/Koszul sign,
* the original finite-flat divisor quotient determinant lattice.

We do NOT construct arbitrary new determinant isomorphisms.
The compatible two-stage determinant is literally the
`PairingMaps.composeInsertion` of these two original
`curveInsertionToModel` instances, with the correct geometric
quotient tensor order.

Most importantly, the original first-stage comparison with
the independently chosen published finite model of N(-F)
is exactly the PREEXISTING
`curveInsertionToModel_targetChange`.
The second-stage comparison under changing the original
intermediate kernel model is the ACTUAL
`curveInsertionToModel_sourceChange`. These facts ensure the
finely staged construction retains the published model
normalization instead of a new scalar.

This is a CONCRETE finite-projective two-insertion determinant
producer. The full E/F vs F/E comparison via the original
double-kernel source swap, the supported-H0 quotient exchange,
the remaining graded quotient permutation and its Koszul
sign remains OPEN. No Lean compilation or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The ORIGINAL E-insertion determinant on the ACTUAL
compatible first finite extension model of N(-F).
No auxiliary line/map not already present in the project. -/
def originalTwoStageFirstFiniteInsertion
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  curveInsertionToModel C E (twistDown F.ι N)
    (locallyRankOne_twistDown F.ι N F.cartier hN)
    (originalTwoStageKernelFiniteModel C E F N hN)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageKernelFiniteModel C E F N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageKernelFiniteModel C E F N hN).P1)
    (originalTwoStageIntermediateFiniteModel C E F N hN)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageIntermediateFiniteModel C E F N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageIntermediateFiniteModel C E F N hN).P1)

/-- The ORIGINAL F-insertion determinant on the ACTUAL
compatible second finite extension model of N. Its source
is exactly the target finite model of the first insertion. -/
def originalTwoStageSecondFiniteInsertion
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  curveInsertionToModel C F N hN
    (originalTwoStageIntermediateFiniteModel C E F N hN)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageIntermediateFiniteModel C E F N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageIntermediateFiniteModel C E F N hN).P1)
    (originalTwoStageAmbientFiniteModel C E F N hN)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageAmbientFiniteModel C E F N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageAmbientFiniteModel C E F N hN).P1)

/-- The ACTUAL compatible two-stage integral insertion, composing
the two exact published geometric `curveInsertionToModel`
maps, with the source nonacyclic H1, original finite-flat
quotients and every normalized Koszul factor still present. -/
def originalTwoStageFiniteInsertion
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  PairingMaps.composeInsertion
    (originalTwoStageFirstFiniteInsertion C E F N hN)
    (originalTwoStageSecondFiniteInsertion C E F N hN)

/-- The staged first insertion is normalized against the
INDEPENDENT originally published N(-F) finite-projective model,
by the preexisting ORIGINAL actual-target model-change theorem. -/
theorem originalTwoStageFirstFiniteInsertion_targetChange
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (T : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C (twistDown F.ι N)))
    (t0 : IntegralDeterminantData (𝓞 K) K T.P0)
    (t1 : IntegralDeterminantData (𝓞 K) K T.P1) :
    (originalTwoStageFirstFiniteInsertion C E F N hN).trans
      (modelDeterminantComparison
        (originalTwoStageIntermediateFiniteModel C E F N hN) T
        (integralDeterminantData (𝓞 K) K
          (originalTwoStageIntermediateFiniteModel C E F N hN).P0)
        (integralDeterminantData (𝓞 K) K
          (originalTwoStageIntermediateFiniteModel C E F N hN).P1)
        t0 t1) =
      curveInsertionToModel C E (twistDown F.ι N)
        (locallyRankOne_twistDown F.ι N F.cartier hN)
        (originalTwoStageKernelFiniteModel C E F N hN)
        (integralDeterminantData (𝓞 K) K
          (originalTwoStageKernelFiniteModel C E F N hN).P0)
        (integralDeterminantData (𝓞 K) K
          (originalTwoStageKernelFiniteModel C E F N hN).P1)
        T t0 t1 := by
  exact curveInsertionToModel_targetChange
    C E (twistDown F.ι N)
    (locallyRankOne_twistDown F.ι N F.cartier hN)
    (originalTwoStageKernelFiniteModel C E F N hN)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageKernelFiniteModel C E F N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageKernelFiniteModel C E F N hN).P1)
    (originalTwoStageIntermediateFiniteModel C E F N hN) T
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageIntermediateFiniteModel C E F N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageIntermediateFiniteModel C E F N hN).P1)
    t0 t1

/-- The staged second insertion is normalized under changing
its SOURCE finite model N(-F) to ANY other original model,
via the existing geometric `curveInsertionToModel_sourceChange`.
The first-stage target and second-stage source normalizations
are therefore linked by the SAME original model comparison. -/
theorem originalTwoStageSecondFiniteInsertion_sourceChange
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (P : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C (twistDown F.ι N)))
    (p0 : IntegralDeterminantData (𝓞 K) K P.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K P.P1) :
    originalTwoStageSecondFiniteInsertion C E F N hN =
      (TensorProduct.congr
        (modelDeterminantComparison
          (originalTwoStageIntermediateFiniteModel C E F N hN) P
          (integralDeterminantData (𝓞 K) K
            (originalTwoStageIntermediateFiniteModel C E F N hN).P0)
          (integralDeterminantData (𝓞 K) K
            (originalTwoStageIntermediateFiniteModel C E F N hN).P1)
          p0 p1)
        (LinearEquiv.refl (𝓞 K)
          (curveAcyclicQuotientData C F N (hN := hN)).lattice)).trans
        (curveInsertionToModel C F N hN
          P p0 p1
          (originalTwoStageAmbientFiniteModel C E F N hN)
          (integralDeterminantData (𝓞 K) K
            (originalTwoStageAmbientFiniteModel C E F N hN).P0)
          (integralDeterminantData (𝓞 K) K
            (originalTwoStageAmbientFiniteModel C E F N hN).P1)) := by
  exact curveInsertionToModel_sourceChange C F N hN
    (originalTwoStageIntermediateFiniteModel C E F N hN) P
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageIntermediateFiniteModel C E F N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageIntermediateFiniteModel C E F N hN).P1)
    p0 p1
    (originalTwoStageAmbientFiniteModel C E F N hN)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageAmbientFiniteModel C E F N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageAmbientFiniteModel C E F N hN).P1)

end ArithCoh.DRR.Divisor
