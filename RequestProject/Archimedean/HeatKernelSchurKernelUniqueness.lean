module

public import RequestProject.Archimedean.HeatKernelSchurBasisSquareSum
public import RequestProject.Archimedean.HeatKernelSchurAlgebra
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Injectivity of the genuine Schur integral operator on jointly L2
kernels. Parseval gives almost-everywhere uniqueness; continuity and
positivity on nonempty open sets give equality at every pair of points.
No diagonal equality or Mercer theorem is assumed. -/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace ArithCoh.Archimedean
namespace L2SchurKernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

theorem kernel_ae_eq_of_operator_eq (S T : L2SchurKernel μ μ)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (hS : MemLp (Function.uncurry S.kernel) 2 (μ.prod μ))
    (hT : MemLp (Function.uncurry T.kernel) 2 (μ.prod μ))
    (hOp : S.operator = T.operator) :
    Function.uncurry S.kernel =ᵐ[μ.prod μ] Function.uncurry T.kernel := by
  let D := S.difference T
  have hD : MemLp (Function.uncurry D.kernel) 2 (μ.prod μ) := hS.sub hT
  have hDop : D.operator = 0 := by
    change (S.difference T).operator = 0
    rw [difference_operator,hOp,sub_self]
  have hsum := D.hasSum_operator_norm_sq b hD
  have hzero : (∫ p : X × X, ‖D.kernel p.1 p.2‖^2 ∂μ.prod μ) = 0 := by
    simpa only [hDop,ContinuousLinearMap.zero_apply,norm_zero,zero_pow two_ne_zero,tsum_zero]
      using hsum.tsum_eq.symm
  have hi := (memLp_two_iff_integrable_sq_norm D.measurable.aestronglyMeasurable).1 hD
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun p : X × X => sq_nonneg ‖D.kernel p.1 p.2‖) hi).1 hzero
  filter_upwards [hae] with p hp
  change ‖D.kernel p.1 p.2‖^2 = 0 at hp
  have hz : D.kernel p.1 p.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
  change S.kernel p.1 p.2 - T.kernel p.1 p.2 = 0 at hz
  exact sub_eq_zero.mp hz

/-- Full-support continuity upgrades joint almost-everywhere equality to
equality of the literal kernels, so diagonal values are included. -/
theorem kernel_eq_of_operator_eq_of_continuous
    [TopologicalSpace X] [Measure.IsOpenPosMeasure μ]
    (S T : L2SchurKernel μ μ)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (hS : MemLp (Function.uncurry S.kernel) 2 (μ.prod μ))
    (hT : MemLp (Function.uncurry T.kernel) 2 (μ.prod μ))
    (hOp : S.operator = T.operator)
    (hcS : Continuous (Function.uncurry S.kernel))
    (hcT : Continuous (Function.uncurry T.kernel)) : S.kernel = T.kernel := by
  have h : Function.uncurry S.kernel = Function.uncurry T.kernel :=
    Measure.eq_of_ae_eq (μ := μ.prod μ) (S.kernel_ae_eq_of_operator_eq T b hS hT hOp) hcS hcT
  funext x y
  exact congrFun h (x,y)

end L2SchurKernel
end ArithCoh.Archimedean
