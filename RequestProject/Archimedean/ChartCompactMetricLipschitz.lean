module

public import RequestProject.Archimedean.ChartCompactTargetCutoff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded

/-! A genuine compact-cutoff extension gives a Lipschitz bound for the
actual metric on any compact chart subset, without a convexity assumption
on that subset or a supplied derivative bound. -/

@[expose] public noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

theorem chartCutoffMetric_contDiff {Ω : Opens ℂ} (ψ : 𝓓(Ω, ℝ))
    {A : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω) :
    ContDiff ℝ ∞ (fun z => ψ z * A z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport ψ
  · exact ψ.contDiff.contDiffAt.mul
      (hA.contDiffAt (Ω.isOpen.mem_nhds (ψ.tsupport_subset hz)))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    exact (notMem_tsupport_iff_eventuallyEq.mp hz).mono (fun w hw => by
      change ψ w = 0 at hw
      simp only [hw, zero_mul])

theorem exists_chartCompactMetric_lipschitz {Ω : Opens ℂ} {A : ℂ → ℝ}
    (hA : ContDiffOn ℝ ∞ A Ω) {S : Set ℂ} (hS : IsCompact S) (hsub : S ⊆ Ω) :
    ∃ M > 0, ∀ x ∈ S, ∀ y ∈ S, ‖A x - A y‖ ≤ M * ‖x - y‖ := by
  let ψ := chartCompactTargetCutoff Ω S hS hsub
  let F : ℂ → ℝ := fun z => ψ z * A z
  have hFd : ContDiff ℝ ∞ F := chartCutoffMetric_contDiff ψ hA
  have hFc : HasCompactSupport F := ψ.hasCompactSupport.mul_right
  have hDc : HasCompactSupport (fderiv ℝ F) :=
    hFc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_subset ℝ)
  obtain ⟨B, hB⟩ := hDc.exists_bound_of_continuous (hFd.continuous_fderiv (by simp))
  have hM : 0 < max B 1 := zero_lt_one.trans_le (le_max_right B 1)
  refine ⟨max B 1, hM, ?_⟩
  intro x hx y hy
  have hmean : ‖F x - F y‖ ≤ max B 1 * ‖x - y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ (univ : Set ℂ)) => hFd.differentiable (by simp) z)
      (fun z _ => (hB z).trans (le_max_left B 1))
      (convex_univ : Convex ℝ (univ : Set ℂ)) (mem_univ y) (mem_univ x)
  have hFx : F x = A x := by
    change chartCompactTargetCutoff Ω S hS hsub x * A x = A x
    rw [chartCompactTargetCutoff_eq_one Ω S hS hsub hx, one_mul]
  have hFy : F y = A y := by
    change chartCompactTargetCutoff Ω S hS hsub y * A y = A y
    rw [chartCompactTargetCutoff_eq_one Ω S hS hsub hy, one_mul]
  simpa only [hFx, hFy] using hmean

end ArithCoh.Archimedean
