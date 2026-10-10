module

public import RequestProject.Archimedean.ChartCompactMetricLipschitz

/-! A smooth positive bounded metric on the whole coordinate plane, agreeing
with the original metric on any prescribed compact chart subset. -/

@[expose] public noncomputable section

open Set TopologicalSpace Filter
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

theorem exists_chartCompactPositiveMetricExtension {Ω : Opens ℂ} {A : ℂ → ℝ}
    (hA : ContDiffOn ℝ ∞ A Ω) (hpos : ∀ x ∈ Ω, 0 < A x)
    {S : Set ℂ} (hS : IsCompact S) (hsub : S ⊆ Ω) :
    ∃ F : ℂ → ℝ, ContDiff ℝ ∞ F ∧
      (∀ x ∈ S, F x = A x) ∧ (∀ᶠ x in 𝓝ˢ S, F x = A x) ∧
        ∃ α > 0, ∃ β, ∀ x, α ≤ F x ∧ F x ≤ β := by
  let ψ := chartCompactTargetCutoff Ω S hS hsub
  have hK := ψ.hasCompactSupport
  have hAc : ContinuousOn A (tsupport ψ) := hA.continuousOn.mono ψ.tsupport_subset
  have hlower : ∃ α > 0, ∀ x ∈ tsupport ψ, α ≤ A x := by
    rcases (tsupport ψ).eq_empty_or_nonempty with he | hn
    · exact ⟨1, zero_lt_one, by simp [he]⟩
    · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hn hAc
      exact ⟨A x, hpos x (ψ.tsupport_subset hx), hmin⟩
  obtain ⟨α, hα, hlo⟩ := hlower
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hAc
  let β := max α B
  let F : ℂ → ℝ := fun x => ψ x * A x + (1 - ψ x) * α
  have hd : ContDiff ℝ ∞ F :=
    (chartCutoffMetric_contDiff ψ hA).add
      ((contDiff_const.sub ψ.contDiff).mul contDiff_const)
  refine ⟨F, hd, ?_, ?_, α, hα, β, ?_⟩
  · intro x hx
    have hψ : ψ x = 1 := chartCompactTargetCutoff_eq_one Ω S hS hsub hx
    simp [F, hψ]
  · exact (chartCompactTargetCutoff_eq_one_nhds Ω S hS hsub).mono (fun x hx => by
      change ψ x = 1 at hx
      simp [F, hx])
  · intro x
    by_cases hx : x ∈ tsupport ψ
    · have hψ := chartCompactTargetCutoff_mem_Icc Ω S hS hsub x
      change 0 ≤ ψ x ∧ ψ x ≤ 1 at hψ
      have hl := hlo x hx
      have hu : A x ≤ β :=
        (Real.le_norm_self (A x)).trans ((hB x hx).trans (le_max_right α B))
      have hαβ : α ≤ β := le_max_left α B
      dsimp only [F]
      constructor
      · nlinarith [mul_nonneg hψ.1 (sub_nonneg.mpr hl)]
      · nlinarith [mul_nonneg hψ.1 (sub_nonneg.mpr hu),
          mul_nonneg (sub_nonneg.mpr hψ.2) (sub_nonneg.mpr hαβ)]
    · have hψ : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [F, hψ, zero_mul, sub_zero, one_mul, zero_add, le_refl, true_and]
      exact le_max_left α B

end ArithCoh.Archimedean
