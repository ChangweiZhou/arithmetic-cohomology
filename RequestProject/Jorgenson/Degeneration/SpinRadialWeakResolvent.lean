module

public import RequestProject.Jorgenson.Degeneration.SpinRadialHilbertGraph
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # The genuine weak resolvent for the closed radial spin energy

The complete graph and its inclusion J construct, by the actual Hilbert
adjoint, a unique weak solution and resolvent J J*. Positivity, symmetry,
injectivity and norm bounds are proved; compactness is not asserted on the
noncompact real line.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Distributions ContDiff Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)

local notation "G" => factorHilbertGraph ℓ k hℓ
local notation "J" => graphInput ℓ k hℓ
local notation "D" => graphDerivative ℓ k hℓ

def weakSolution : RadialL2 →L[ℂ] G := (J).adjoint

def weakResolvent : RadialL2 →L[ℂ] RadialL2 := (J).comp (weakSolution ℓ k hℓ)

def WeakEquation (f : RadialL2) (u : G) : Prop :=
  ∀ v : G, ⟪J u, J v⟫_ℂ + ⟪D u, D v⟫_ℂ = ⟪f, J v⟫_ℂ

theorem weakSolution_variational (f : RadialL2) :
    WeakEquation ℓ k hℓ f (weakSolution ℓ k hℓ f) := by
  intro v
  rw [← graph_inner]
  exact (J).adjoint_inner_left v f

theorem weakSolution_unique (f : RadialL2) (u : G) (hu : WeakEquation ℓ k hℓ f u) :
    u = weakSolution ℓ k hℓ f := by
  apply ext_inner_right ℂ
  intro v
  rw [graph_inner, graph_inner]
  exact (hu v).trans (weakSolution_variational ℓ k hℓ f v).symm

theorem weakSolution_existsUnique (f : RadialL2) : ∃! u : G, WeakEquation ℓ k hℓ f u :=
  ⟨weakSolution ℓ k hℓ f, weakSolution_variational ℓ k hℓ f,
    fun u hu => weakSolution_unique ℓ k hℓ f u hu⟩

theorem weakResolvent_isSelfAdjoint : IsSelfAdjoint (weakResolvent ℓ k hℓ) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  simp only [weakResolvent, weakSolution, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

theorem weakResolvent_isPositive : (weakResolvent ℓ k hℓ).IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint J

theorem weakSolution_injective : Function.Injective (weakSolution ℓ k hℓ) := by
  intro f g hfg
  apply ext_inner_right ℂ
  have he : (fun v : RadialL2 => ⟪f, v⟫_ℂ) = fun v : RadialL2 => ⟪g, v⟫_ℂ := by
    apply (graphInput_denseRange ℓ k hℓ).equalizer
      (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    funext v
    change ⟪f, J v⟫_ℂ = ⟪g, J v⟫_ℂ
    have hf := weakSolution_variational ℓ k hℓ f v
    have hg := weakSolution_variational ℓ k hℓ g v
    rw [hfg] at hf
    exact hf.symm.trans hg
  exact congrFun he

theorem weakResolvent_injective : Function.Injective (weakResolvent ℓ k hℓ) :=
  (graphInput_injective ℓ k hℓ).comp (weakSolution_injective ℓ k hℓ)

theorem graphInput_norm_le (u : G) : ‖J u‖ ≤ ‖u‖ := by
  have hs := graph_norm_sq ℓ k hℓ u
  nlinarith [norm_nonneg u, norm_nonneg (J u), sq_nonneg ‖D u‖]

theorem graphInput_opNorm_le : ‖J‖ ≤ 1 := by
  apply (J).opNorm_le_bound zero_le_one
  intro u
  simpa only [one_mul] using graphInput_norm_le ℓ k hℓ u

theorem weakSolution_opNorm_le : ‖weakSolution ℓ k hℓ‖ ≤ 1 := by
  change ‖(J).adjoint‖ ≤ 1
  rw [LinearIsometryEquiv.norm_map]
  exact graphInput_opNorm_le ℓ k hℓ

theorem weakResolvent_norm_le (f : RadialL2) : ‖weakResolvent ℓ k hℓ f‖ ≤ ‖f‖ := by
  calc
    _ ≤ ‖weakSolution ℓ k hℓ f‖ := graphInput_norm_le ℓ k hℓ _
    _ ≤ ‖weakSolution ℓ k hℓ‖ * ‖f‖ := (weakSolution ℓ k hℓ).le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (weakSolution_opNorm_le ℓ k hℓ) (norm_nonneg f)
    _ = ‖f‖ := one_mul _

theorem weakResolvent_energy (f : RadialL2) :
    (⟪f, weakResolvent ℓ k hℓ f⟫_ℂ).re =
      ‖weakResolvent ℓ k hℓ f‖ ^ 2 + ‖D (weakSolution ℓ k hℓ f)‖ ^ 2 := by
  have he : ⟪f, weakResolvent ℓ k hℓ f⟫_ℂ =
      ⟪weakSolution ℓ k hℓ f, weakSolution ℓ k hℓ f⟫_ℂ :=
    ((J).adjoint_inner_left ((J).adjoint f) f).symm
  rw [he]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (weakSolution ℓ k hℓ f)).trans
    (graph_norm_sq ℓ k hℓ _)

end ArithCoh.Jorgenson.Degeneration.Spin
