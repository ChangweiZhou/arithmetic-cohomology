module

public import RequestProject.Jorgenson.Degeneration.FayScalarKernelConversion
public import RequestProject.Jorgenson.Degeneration.PlumbingExteriorChains

/-! # Classical scalar kernel periods imply actual sewing normalization

Scalar evaluation commutes with the actual joined-chart period integral.
Thus zero normalized scalar A-periods on the fixed surface imply zero Banach
kernel periods, and the constructed global plumbing forms preserve them exactly.
-/

@[expose] public noncomputable section

open Set Topology
open scoped BoundedContinuousFunction

namespace ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData

open ArithCoh.Jorgenson.Surface Differentials Plumbing Conformal

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}

def scalarKernelAt (D : FixedScalarKernelData B S e₁ e₂) (j : Fin 2) (w : PoleCircle D.radius) :
    Differential (openAtlas S B.exterior B.exterior_nonempty) ℂ := by
  refine ⟨fun i z => D.kernelScalar j i z w, ?_, ?_⟩
  · intro i
    exact D.kernel_scalar_holomorphic j i w w.property
  · intro i i' z hz
    exact D.kernel_covector j i i' z hz w w.property

theorem kernel_chain_eval (D : FixedScalarKernelData B S e₁ e₂) (j : Fin 2)
    {n : ℕ} (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n) (t : ℝ) :
    C.integral (D.kernel j) t = C.integral (D.scalarKernelAt j (poleAngle D.radius D.radius_pos t)) := by
  let L : AngularFunctions →L[ℂ] ℂ := BoundedContinuousFunction.evalCLM ℂ t
  change L (C.integral (D.kernel j)) = _
  rw [← C.integral_map L (D.kernel j)]
  unfold ChartChain.integral
  apply Finset.sum_congr rfl
  intro k hk
  unfold period
  apply intervalIntegral.integral_congr
  intro s hs
  change deriv (C.curve k) s * coefficient (D.kernel j) (C.index k) (C.curve k s) t =
    deriv (C.curve k) s * D.kernelScalar j (C.index k) (C.curve k s) (circleMap 0 D.radius t)
  rw [D.kernel_apply j (C.index k) (C.mem k hs)]

theorem kernel_chain_zero (D : FixedScalarKernelData B S e₁ e₂) (j : Fin 2)
    {n : ℕ} (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n)
    (hzero : ∀ w : PoleCircle D.radius, C.integral (D.scalarKernelAt j w) = 0) :
    C.integral (D.kernel j) = 0 := by
  apply BoundedContinuousFunction.ext
  intro t
  change C.integral (D.kernel j) t = 0
  rw [D.kernel_chain_eval j C t, hzero]

variable [ChartedSpace ℂ X]

/-- Normalization on a fixed actual A-cycle transfers to every global
plumbing differential from the scalar fixed-kernel A-period facts alone. -/
theorem global_chain_normalization (D : FixedScalarKernelData B S e₁ e₂)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (τ : Parameter) (hτ : ‖τ.value‖ < D.radius)
    (ha : D.toFixedKernelData.columns.admissible τ.value)
    {n : ℕ} (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n)
    (hzero : ∀ j (w : PoleCircle D.radius), C.integral (D.scalarKernelAt j w) = 0) :
    (exteriorChartChain τ hcharts hfirst hsecond C).integral
      (D.toFixedKernelData.differential D.first_chart D.second_chart hcharts hfirst hsecond τ hτ ha) =
        C.integral D.seed :=
  D.toFixedKernelData.exterior_chain_normalization D.first_chart D.second_chart hcharts hfirst hsecond
    τ hτ ha C (fun j => D.kernel_chain_zero j C (hzero j))

end ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData
