import RequestProject.DRR.Divisor.CurveInsertionSequence
import RequestProject.DRR.InsertionMaps.ExtensionDeterminant
import RequestProject.DRR.InsertionMaps.DeterminantDataPullback
import RequestProject.SerreLambda.ArithmeticLambdaLineData
import RequestProject.DRR.Divisor.CurveInsertionQuotientData

/-!
# Actual nonacyclic geometric insertion on the original S6 determinant lines

The curve and divisor supply the actual ambient exact sequence, quotient
projectivity, finiteness and quotient H¹ vanishing. The kernel's chosen finite
model produces a compatible finite middle extension, retaining the entire
integral kernel/middle H¹. The genuine normalized comparison transports its
actual insertion map to an independently chosen middle model, including the
original arithmetic S6 line. No kernel H¹-acyclic hypothesis is imposed.

This constructs geometric insertion at a fixed embedding and fixes the actual
ambient maps. Source-model/embedding/iterated-divisor coherence and global
Mumford normalization remain separate obligations.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open scoped TensorProduct
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

#eval IO.eprintln "HORIZONTAL_ROW before curveInsertionQuotientData"

/-- Quotient coordinates are pulled back along the actual geometric H⁰
comparison; their integral determinant lattice is literally the divisor's. -/
def curveInsertionQuotientData : IntegralDeterminantData (𝓞 K) K
    (TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))) :=
  (curveAcyclicQuotientData C E N (hN := hN)).pullback (curveInsertionQuotientH0 C E N)

#eval IO.eprintln "HORIZONTAL_ROW before curveInsertionQuotientData_lattice"

@[simp] theorem curveInsertionQuotientData_lattice :
    (curveInsertionQuotientData C E N hN).lattice =
      (curveAcyclicQuotientData C E N (hN := hN)).lattice := rfl

#eval IO.eprintln "HORIZONTAL_ROW before curveInsertionToModel"

/-- Actual integral insertion to any independently chosen middle finite model,
with all ambient sequence and quotient-model hypotheses proved geometrically. -/
def curveInsertionToModel
    (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C (twistDown E.ι N)))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (T : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C N))
    (t0 : IntegralDeterminantData (𝓞 K) K T.P0)
    (t1 : IntegralDeterminantData (𝓞 K) K T.P1) :
    (LambdaLine p0.lattice p1.lattice ⊗[𝓞 K]
      (curveAcyclicQuotientData C E N (hN := hN)).lattice) ≃ₗ[𝓞 K]
        LambdaLine t0.lattice t1.lattice := by
  haveI := curveInsertionQuotientH0_projective C E N hN
  haveI := curveInsertionQuotientH0_finite C E N hN
  haveI := curveInsertionQuotientH1_subsingleton C E N hN
  exact ExtensionModel.insertionToModel (curveInsertionExact C E N hN) M p0 p1
    (integralDeterminantData (𝓞 K) K
      (M.P0 × TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))))
    (curveInsertionQuotientData C E N hN) T t0 t1

#eval IO.eprintln "HORIZONTAL_ROW before curveInsertionToModel_targetChange"

/-- Independently chosen middle models compare through a commuting integral
triangle of the actual insertion maps and normalized cone comparisons. -/
theorem curveInsertionToModel_targetChange
    (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C (twistDown E.ι N)))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (T U : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C N))
    (t0 : IntegralDeterminantData (𝓞 K) K T.P0)
    (t1 : IntegralDeterminantData (𝓞 K) K T.P1)
    (u0 : IntegralDeterminantData (𝓞 K) K U.P0)
    (u1 : IntegralDeterminantData (𝓞 K) K U.P1) :
    (curveInsertionToModel C E N hN M p0 p1 T t0 t1).trans
      (modelDeterminantComparison T U t0 t1 u0 u1) =
        curveInsertionToModel C E N hN M p0 p1 U u0 u1 := by
  haveI := curveInsertionQuotientH0_projective C E N hN
  haveI := curveInsertionQuotientH0_finite C E N hN
  haveI := curveInsertionQuotientH1_subsingleton C E N hN
  exact ExtensionModel.insertionToModel_targetChange (curveInsertionExact C E N hN) M p0 p1
    (integralDeterminantData (𝓞 K) K
      (M.P0 × TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))))
    (curveInsertionQuotientData C E N hN) T t0 t1 U u0 u1

end ArithCoh.DRR.Divisor

namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

#eval IO.eprintln "HORIZONTAL_ROW before arithmeticInsertion"

/-- Actual geometric divisor insertion on exactly the original independently
defined arithmetic S6 lines, retaining full integral H¹ and torsion. -/
def arithmeticInsertion :
    (arithmeticLambdaLine C (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN) ⊗[𝓞 K]
        (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)
      ≃ₗ[𝓞 K] arithmeticLambdaLine C N hN :=
  curveInsertionToModel C.toProjectiveFlatRelativeCurve E N hN
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN))
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN)).P0)
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN)).P1)
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve N hN)
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve N hN).P1)

end ArithCoh.DRR.Divisor


#eval IO.eprintln "HORIZONTAL_ROW module complete RequestProject.DRR.Divisor.CurveInsertionMaps"
#print axioms ArithCoh.DRR.Divisor.curveInsertionQuotientData
#print axioms ArithCoh.DRR.Divisor.curveInsertionQuotientData_lattice
#print axioms ArithCoh.DRR.Divisor.curveInsertionToModel
#print axioms ArithCoh.DRR.Divisor.curveInsertionToModel_targetChange
#print axioms ArithCoh.DRR.Divisor.arithmeticInsertion
