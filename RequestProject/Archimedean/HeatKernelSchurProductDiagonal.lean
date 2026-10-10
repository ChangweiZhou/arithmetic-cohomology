module

public import RequestProject.Archimedean.HeatKernelSchurAdjoint
public import RequestProject.Archimedean.HeatKernelSchurKernelInnerProduct

/-! The basis diagonal of a genuine product of square-integrable Schur
operators equals the integral of the literal spatial product diagonal.
The adjoint is constructed from the conjugate-transpose kernel. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean
namespace L2SchurKernel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

def spatialProductKernel (S : L2SchurKernel μ ν) (T : L2SchurKernel ν μ)
    (x z : X) : ℂ :=
  ∫ y, S.kernel x y * T.kernel y z ∂ν

theorem adjointKernel_spatialAdjointProductKernel
    (S : L2SchurKernel μ ν) (T : L2SchurKernel ν μ) (x z : X) :
    S.adjointKernel.spatialAdjointProductKernel T x z = S.spatialProductKernel T x z := by
  unfold spatialAdjointProductKernel spatialProductKernel
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change T.kernel y z * star (star (S.kernel x y)) = S.kernel x y * T.kernel y z
    rw [star_star,mul_comm]

theorem product_diagonal_spatial_integral
    (S : L2SchurKernel μ ν) (T : L2SchurKernel ν μ)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (hS : MemLp (Function.uncurry S.kernel) 2 (μ.prod ν))
    (hT : MemLp (Function.uncurry T.kernel) 2 (ν.prod μ)) :
    Integrable (fun x => S.spatialProductKernel T x x) μ ∧
      Summable (fun i => ‖inner ℂ (b i) ((S.operator.comp T.operator) (b i))‖) ∧
      HasSum (fun i => inner ℂ (b i) ((S.operator.comp T.operator) (b i)))
        (∫ x, S.spatialProductKernel T x x ∂μ) := by
  have h := S.adjointKernel.adjoint_product_diagonal_spatial_integral T b
    (S.adjointKernel_memLp_two hS) hT
  have hop : S.adjointKernel.operator.adjoint = S.operator := by
    rw [S.adjointKernel_operator,ContinuousLinearMap.adjoint_adjoint]
  simpa only [hop,adjointKernel_spatialAdjointProductKernel] using h

end L2SchurKernel
end ArithCoh.Archimedean
