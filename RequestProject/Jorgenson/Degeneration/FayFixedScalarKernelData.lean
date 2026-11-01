module

public import RequestProject.Jorgenson.Degeneration.FayScalarKernelDifferential
public import RequestProject.Jorgenson.Degeneration.FayLocalizedScalarKernel
public import RequestProject.Jorgenson.Degeneration.FayFixedSeedCoefficients
public import RequestProject.Jorgenson.Degeneration.FayFixedKernelData

/-! # Scalar classical fixed-normalization kernel facts

These data concern only the fixed normalization: scalar first/third-kind
coordinate coefficients, their scalar holomorphy and joint pole continuity,
and their local regular/principal expansions. No Banach-valued holomorphy,
bounded coefficient sequence, uniform kernel constant, sewing operator,
varying family or degeneration conclusion is a field.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Complex
open scoped BoundedContinuousFunction

namespace ArithCoh.Jorgenson.Degeneration.Fay

open ArithCoh.Jorgenson.Surface Differentials Plumbing Conformal

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]

structure FixedScalarKernelData (B : BaseCharts X) (S : FiniteHolAtlas X) (e₁ e₂ : S.ι) where
  first_chart : S.chart e₁ = B.first
  second_chart : S.chart e₂ = B.second
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt_quarter : radius < 1 / 4
  regularOpen : Fin 2 → Fin 2 → Opens ℂ
  closedDisk : ∀ i j, Metric.closedBall (0 : ℂ) 1 ⊆ regularOpen i j
  regularScalar : Fin 2 → Fin 2 → ℂ → ℂ → ℂ
  regular_joint : ∀ i j, ContinuousOn (Function.uncurry (regularScalar i j))
    ((regularOpen i j : Set ℂ) ×ˢ Metric.sphere 0 radius)
  regular_scalar_holomorphic : ∀ i j w, w ∈ Metric.sphere (0 : ℂ) radius →
    DifferentiableOn ℂ (fun z => regularScalar i j z w) (regularOpen i j)
  kernelScalar : Fin 2 → S.ι → ℂ → ℂ → ℂ
  kernel_joint : ∀ j i, ContinuousOn (Function.uncurry (kernelScalar j i))
    (((openAtlas S B.exterior B.exterior_nonempty).chart i).target ×ˢ Metric.sphere 0 radius)
  kernel_scalar_holomorphic : ∀ j i w, w ∈ Metric.sphere (0 : ℂ) radius →
    DifferentiableOn ℂ (fun z => kernelScalar j i z w)
      ((openAtlas S B.exterior B.exterior_nonempty).chart i).target
  kernel_covector : ∀ j i i' z, z ∈
    (transition (openAtlas S B.exterior B.exterior_nonempty).chart i i').source →
    ∀ w ∈ Metric.sphere (0 : ℂ) radius, kernelScalar j i z w =
      deriv (transition (openAtlas S B.exterior B.exterior_nonempty).chart i i') z *
        kernelScalar j i' (transition (openAtlas S B.exterior B.exterior_nonempty).chart i i' z) w
  seedRegular : Fin 2 → ℂ → ℂ
  seedRegular_holomorphic : ∀ i, DifferentiableOn ℂ (seedRegular i) (Metric.closedBall 0 1)
  seed : Differential (openAtlas S B.exterior B.exterior_nonempty) ℂ
  residue : ℂ
  seed_first : ∀ x : B.exterior, (x : X) ∈ B.first.source → ‖B.first x‖ < 1 →
    coefficient seed e₁ (B.first x) = residue / B.first x + seedRegular 0 (B.first x)
  seed_second : ∀ x : B.exterior, (x : X) ∈ B.second.source → ‖B.second x‖ < 1 →
    coefficient seed e₂ (B.second x) = -residue / B.second x + seedRegular 1 (B.second x)
  kernel_first_regular : ∀ x : B.exterior, (x : X) ∈ B.first.source → ‖B.first x‖ < 1 →
    ∀ w ∈ Metric.sphere (0 : ℂ) radius, kernelScalar 0 e₁ (B.first x) w = regularScalar 0 0 (B.first x) w
  kernel_second_regular : ∀ x : B.exterior, (x : X) ∈ B.second.source → ‖B.second x‖ < 1 →
    ∀ w ∈ Metric.sphere (0 : ℂ) radius, kernelScalar 1 e₂ (B.second x) w = regularScalar 1 1 (B.second x) w
  kernel_first_principal : ∀ x : B.exterior, (x : X) ∈ B.first.source → ‖B.first x‖ < 1 →
    ∀ w ∈ Metric.sphere (0 : ℂ) radius, (B.first x - w)⁻¹ - (B.first x)⁻¹ =
      regularScalar 0 1 (B.first x) w - kernelScalar 1 e₁ (B.first x) w
  kernel_second_principal : ∀ x : B.exterior, (x : X) ∈ B.second.source → ‖B.second x‖ < 1 →
    ∀ w ∈ Metric.sphere (0 : ℂ) radius, (B.second x - w)⁻¹ - (B.second x)⁻¹ =
      regularScalar 1 0 (B.second x) w - kernelScalar 0 e₂ (B.second x) w

namespace FixedScalarKernelData

variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}

def totalRegular (D : FixedScalarKernelData B S e₁ e₂) (i j : Fin 2) : ℂ → ℂ → ℂ :=
  localizedScalarKernel (D.regularOpen i j) (D.regularScalar i j)

def regular (D : FixedScalarKernelData B S e₁ e₂) (i j : Fin 2) : ℂ → AngularFunctions :=
  angularKernelFamily (D.totalRegular i j) D.radius D.radius_pos

def kernel (D : FixedScalarKernelData B S e₁ e₂) (j : Fin 2) :
    Differential (openAtlas S B.exterior B.exterior_nonempty) AngularFunctions :=
  scalarKernelDifferential (openAtlas S B.exterior B.exterior_nonempty) D.radius D.radius_pos (D.kernelScalar j)
    (D.kernel_joint j) (D.kernel_scalar_holomorphic j) (D.kernel_covector j)

theorem regular_realization (D : FixedScalarKernelData B S e₁ e₂) (i j : Fin 2) (z : ℂ) (t : ℝ) :
    D.regular i j z t = D.totalRegular i j z (circleMap 0 D.radius t) :=
  angularKernelFamily_apply_of_continuousOn _ D.radius D.radius_pos z
    (localizedScalarKernel_sectionContinuous _ _ _ (D.regular_joint i j) z) t

theorem regular_apply (D : FixedScalarKernelData B S e₁ e₂) (i j : Fin 2) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (t : ℝ) : D.regular i j z t = D.regularScalar i j z (circleMap 0 D.radius t) := by
  rw [D.regular_realization]
  exact localizedScalarKernel_of_mem _ _
    (D.closedDisk i j (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)) _

theorem kernel_apply (D : FixedScalarKernelData B S e₁ e₂) (j : Fin 2) (i : S.ι) {z : ℂ}
    (hz : z ∈ ((openAtlas S B.exterior B.exterior_nonempty).chart i).target) (t : ℝ) :
    coefficient (D.kernel j) i z t = D.kernelScalar j i z (circleMap 0 D.radius t) :=
  scalarKernelDifferential_coefficient (openAtlas S B.exterior B.exterior_nonempty) D.radius D.radius_pos (D.kernelScalar j)
    (D.kernel_joint j) (D.kernel_scalar_holomorphic j) (D.kernel_covector j) i hz t

theorem marked_point_target (e : S.ι)
    (c : OpenPartialHomeomorph X ℂ) (he : S.chart e = c) (x : B.exterior) (hx : (x : X) ∈ c.source) :
    c x ∈ ((openAtlas S B.exterior B.exterior_nonempty).chart e).target := by
  have hm : x ∈ ((openAtlas S B.exterior B.exterior_nonempty).chart e).source := by
    change x ∈ ((S.chart e).subtypeRestr B.exterior_nonempty).source
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    change (x : X) ∈ (S.chart e).source
    rwa [he]
  have ht := ((openAtlas S B.exterior B.exterior_nonempty).chart e).map_source hm
  change S.chart e (x : X) ∈ ((openAtlas S B.exterior B.exterior_nonempty).chart e).target at ht
  rwa [he] at ht

end FixedScalarKernelData
end ArithCoh.Jorgenson.Degeneration.Fay
