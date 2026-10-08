module

public import RequestProject.DRR.AcyclicModel
public import RequestProject.DRR.Divisor.CurveAcyclicInsertionMaps
public import RequestProject.SerreLambda.ArithmeticSerreDeterminant

/-!
# Actual S6 model realization of acyclic geometric insertion

The actual ambient Čech model and its checked kernel/cokernel comparisons
derive a projective H⁰ module and a normalized integral comparison with the
geometric H⁰ determinant. Conjugating the genuine geometric insertion by
these proved model comparisons constructs an insertion on actual S6 lines.
All H¹ vanishing is explicit or derived from the geometric insertion LES.
No Quillen, global Mumford or arbitrary nonacyclic comparison is asserted.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped TensorProduct
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda AcyclicModel

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

variable [Subsingleton (HR (baseHom C.f) L 1)]

include hL in
/-- Projectivity of actual geometric H⁰ follows from the genuine finite
model, its full cokernel comparison and the integral kernel direct summand. -/
theorem curveAcyclicH0_projective : Module.Projective (𝓞 K) (HR (baseHom C.f) L 0) := by
  let M := commonCechFiniteModel C L hL
  haveI : Subsingleton (TwoTermH1 M.d) :=
    (M.H1_equiv.trans (commonCechTruncationH1 C L hL)).toEquiv.subsingleton
  haveI : Module.Projective (𝓞 K) (TwoTermH0 M.d) :=
    kernel_projective M.d (surjective_of_H1_subsingleton M.d)
  exact Module.Projective.of_equiv (M.H0_equiv.trans (commonCechTruncationH0 C L))

/-- The actual normalized finite-model determinant comparison to genuine
geometric H⁰. Neither projectivity nor a determinant comparison is assumed. -/
def curveModelToH0 (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1) :
    LambdaLine p0.lattice p1.lattice ≃ₗ[𝓞 K]
      (curveAcyclicMiddleData C L (hN := hL)).lattice := by
  haveI := curve_HR_finite C L hL 0
  haveI := curveAcyclicH0_projective C L hL
  haveI : Subsingleton (TwoTermH1 (commonCechTruncation C L)) :=
    (commonCechTruncationH1 C L hL).toEquiv.subsingleton
  exact modelToH0 M (commonCechTruncationH0 C L).symm p0 p1
    (curveAcyclicMiddleData C L (hN := hL))

/-- Changing the actual finite model commutes with the geometric H⁰
comparison as an equality of integral line maps with normalized signs. -/
theorem curveModelToH0_modelChange
    (M N : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1) :
    (modelDeterminantComparison M N p0 p1 q0 q1).trans
      (curveModelToH0 C L hL N q0 q1) = curveModelToH0 C L hL M p0 p1 := by
  haveI := curve_HR_finite C L hL 0
  haveI := curveAcyclicH0_projective C L hL
  haveI : Subsingleton (TwoTermH1 (commonCechTruncation C L)) :=
    (commonCechTruncationH1 C L hL).toEquiv.subsingleton
  exact modelToH0_modelChange M (commonCechTruncationH0 C L).symm p0 p1
    (curveAcyclicMiddleData C L (hN := hL)) N q0 q1

end ArithCoh.DRR.Divisor

namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda AcyclicModel

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  [Subsingleton (HR (baseHom C.f) L 1)]

/-- A comparison from exactly the independently defined chosen S6 line,
using its original chosen model and determinant frames. -/
def arithmeticLambdaToH0 : arithmeticLambdaLine C L hL ≃ₗ[𝓞 K]
    (curveAcyclicMiddleData C.toProjectiveFlatRelativeCurve L (hN := hL)).lattice :=
  curveModelToH0 C.toProjectiveFlatRelativeCurve L hL
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL)
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0)
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1)

end ArithCoh.DRR.Divisor

namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda AcyclicModel

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  [Subsingleton (HR (baseHom C.f) (twistDown E.ι N) 1)]

/-- The actual geometric divisor insertion realized on the independently
defined S6 finite-model determinant lines. H¹(N) vanishing is derived. -/
def arithmeticAcyclicInsertion :
    (arithmeticLambdaLine C (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN) ⊗[𝓞 K]
      (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)
      ≃ₗ[𝓞 K] arithmeticLambdaLine C N hN := by
  haveI := acyclicInsertionH1_subsingleton E N hN
  exact (TensorProduct.congr
    (arithmeticLambdaToH0 C (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN))
    (LinearEquiv.refl (𝓞 K)
      ↥((curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N
        (hN := hN)).lattice : Submodule (𝓞 K) K))).trans
      ((curveAcyclicInsertionDeterminant C.toProjectiveFlatRelativeCurve E N hN).trans
        (arithmeticLambdaToH0 C N hN).symm)

/-- The constructed S6 insertion has the actual geometric restriction
determinant as its H⁰ realization, with no supplied equality of line maps. -/
theorem arithmeticAcyclicInsertion_square
    (x : arithmeticLambdaLine C (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN))
    (z : ↥((curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N
      (hN := hN)).lattice : Submodule (𝓞 K) K)) :
    letI := acyclicInsertionH1_subsingleton E N hN
    arithmeticLambdaToH0 C N hN (arithmeticAcyclicInsertion C E N hN (x ⊗ₜ[𝓞 K] z)) =
      curveAcyclicInsertionDeterminant C.toProjectiveFlatRelativeCurve E N hN
        (arithmeticLambdaToH0 C (twistDown E.ι N)
          (locallyRankOne_twistDown E.ι N E.cartier hN) x ⊗ₜ[𝓞 K] z) := by
  simp only [arithmeticAcyclicInsertion, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply]
  rfl

end ArithCoh.DRR.Divisor
