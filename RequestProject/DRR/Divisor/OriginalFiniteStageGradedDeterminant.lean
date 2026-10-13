module

public import RequestProject.DRR.Divisor.OriginalFiniteStageGradedFiltration
public import RequestProject.DRR.Divisor.CurveInsertionMaps
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedS6Determinant
public import RequestProject.DRR.AcyclicModel

/-!
# ACTUAL E/F finite projective original S6 graded determinant filtration coherence

The preceding original `OriginalFiniteStageGradedFiltration` constructs
the FOUR real finite exact two-term sequences for the ACTUAL E-then-F
Cartier insertion tower (source M_A, middle M_B, ambient M_D,
supported quotient Q_E, outer Q_F, total Q_EF).

Their TWO original `FiltrationSquare` proofs are literal
degree-zero/degree-one module-map identities, with NO desired
determinant identity supplied as a premise.

All six complex terms are NOW finite projective over O_K:
  - original M_A, M_B, M_D from the TRUE
    `ExtensionModel.middleModel` construction;
  - the original finite-flat supported S6 H0 terms
    from `curveInsertionQuotientH0_projective`;
  - the original total supported S6 H0 from
    `originalDoubleSupportedS6H0_projective`;
  - the genuine zero degree-one quotient PUnit.
The original intermediate/ambient degree-one term remains
the real nonacyclic source model P1.

We apply the ALREADY PROVED
`InsertionMaps.canonicalInsertionMap_filtration`
to these EXACT geometric finite-projective rows. Thus the
two compositions of the genuine FULL TWO-TERM integral
insertion determinant maps agree through the actual
three-by-three filtration, including the inverse degree-one
determinant and the exact graded Koszul sign. No separate
scalar equality or cohomology vanishing of N is assumed.

The total geometric H0 splitting is integral but CHOSEN;
the pre-existing `rowDeterminantMap_section_independent`
ensures independence of the induced row determinant.

This result is currently **ONE ORDER ONLY**. It does not
assert that the chosen split total finite quotient projection
agrees up to homotopy with the separately constructed
R25 original geometric total finite projection, nor does it
equate E/F and F/E PUBLISHED two-stage insertion maps.
The remaining quotient-factor graded permutation across
the TWO original ordered towers stays an open D2 producer.

No Lean compilation, kernel audit or CI was run.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The full actual E/F finite-projective original S6 graded
determinant 3×3 filtration identity, with no sign equality
assumed: the existing theorem computes all degree-zero
determinant factors, degree-one inverse factors and Koszul
signs from the TWO original source filtration squares. -/
theorem originalFiniteStageCanonicalGradedFiltration
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let R := (𝓞 K)
    let A := originalTwoStageKernelFiniteModel C E F N hN
    let B := originalTwoStageIntermediateFiniteModel C E F N hN
    let D := originalTwoStageAmbientFiniteModel C E F N hN
    let a0 := integralDeterminantData R K A.P0
    let a1 := integralDeterminantData R K A.P1
    let b0 := integralDeterminantData R K B.P0
    let b1 := integralDeterminantData R K B.P1
    let c0 := curveInsertionQuotientData C E (twistDown F.ι N)
      (locallyRankOne_twistDown F.ι N F.cartier hN)
    let c1 := AcyclicModel.zeroDeterminantData (R := R) (K := K)
    let d0 := integralDeterminantData R K D.P0
    let d1 := integralDeterminantData R K D.P1
    let e0 := curveInsertionQuotientData C F N hN
    let e1 := AcyclicModel.zeroDeterminantData (R := R) (K := K)
    let f0 := originalDoubleSupportedS6H0DetData C E F N hN
    let f1 := AcyclicModel.zeroDeterminantData (R := R) (K := K)
    let P := originalFiniteStageFirstExact C E F N hN
    let Q := originalFiniteStageSecondExact C E F N hN
    let U := originalFiniteStageSupportedExact C E F N hN
    let V := originalFiniteStageTotalExact C E F N hN
    ((canonicalInsertionMap a0 a1 b0 b1 c0 c1 P).rTensor
        (LambdaLine e0.lattice e1.lattice)).trans
      (canonicalInsertionMap b0 b1 d0 d1 e0 e1 Q) =
    (TensorProduct.assoc R
      (LambdaLine a0.lattice a1.lattice)
      (LambdaLine c0.lattice c1.lattice)
      (LambdaLine e0.lattice e1.lattice)).trans
      (((canonicalInsertionMap c0 c1 f0 f1 e0 e1 U).lTensor
          (LambdaLine a0.lattice a1.lattice)).trans
        (canonicalInsertionMap a0 a1 d0 d1 f0 f1 V)) := by
  have hNF := locallyRankOne_twistDown F.ι N F.cartier hN
  haveI := curveInsertionQuotientH0_projective C E (twistDown F.ι N) hNF
  haveI := curveInsertionQuotientH0_projective C F N hN
  haveI := originalDoubleSupportedS6H0_projective C E F N hN
  exact canonicalInsertionMap_filtration
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageKernelFiniteModel C E F N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageKernelFiniteModel C E F N hN).P1)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageIntermediateFiniteModel C E F N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageIntermediateFiniteModel C E F N hN).P1)
    (curveInsertionQuotientData C E (twistDown F.ι N) hNF)
    (AcyclicModel.zeroDeterminantData (R := 𝓞 K) (K := K))
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageAmbientFiniteModel C E F N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageAmbientFiniteModel C E F N hN).P1)
    (curveInsertionQuotientData C F N hN)
    (AcyclicModel.zeroDeterminantData (R := 𝓞 K) (K := K))
    (originalDoubleSupportedS6H0DetData C E F N hN)
    (AcyclicModel.zeroDeterminantData (R := 𝓞 K) (K := K))
    (originalFiniteStageFirstExact C E F N hN)
    (originalFiniteStageSecondExact C E F N hN)
    (originalFiniteStageSupportedExact C E F N hN)
    (originalFiniteStageTotalExact C E F N hN)
    (originalFiniteStageFiltrationSquare0 C E F N hN)
    (originalFiniteStageFiltrationSquare1 C E F N hN)

end ArithCoh.DRR.Divisor
