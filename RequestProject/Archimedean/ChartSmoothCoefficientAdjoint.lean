module

public import RequestProject.Archimedean.ChartWeightedAdjointEnergy
public import RequestProject.Archimedean.ChartCompactTargetCutoff

/-!
# Genuine compact-test integration by parts against a chart-smooth coefficient

An actual compact cutoff extends the coefficient without changing its germ
on the test support. The existing compact-test formal adjoint identity then
proves integration by parts for an arbitrary smooth coefficient on the chart.
This is a local prerequisite for the smooth global adjoint-domain converse.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

/-- A genuine compact smooth extension preserves the full coefficient germ
at each point of the prescribed compact subset. -/
theorem exists_chartCompactSmoothExtension {Ω : Opens ℂ} {S : Set ℂ}
    (hS : IsCompact S) (hsub : S ⊆ Ω) {c : ℂ → ℂ} (hc : ContDiffOn ℝ ∞ c Ω) :
    ∃ m : ℂ → ℂ, ContDiff ℝ ∞ m ∧ HasCompactSupport m ∧
      ∀ z ∈ S, m =ᶠ[𝓝 z] c := by
  let ψ := chartCompactTargetCutoff Ω S hS hsub
  let m : ℂ → ℂ := fun z => (ψ z : ℂ) * c z
  have hm : ContDiff ℝ ∞ m := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport ψ
    · exact (Complex.ofRealCLM.contDiff.comp ψ.contDiff).contDiffAt.mul
        (hc.contDiffAt (Ω.isOpen.mem_nhds (ψ.tsupport_subset hz)))
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      exact (notMem_tsupport_iff_eventuallyEq.mp hz).mono (fun w hw => by
        change ψ w = 0 at hw
        simp only [m, hw, Complex.ofReal_zero, zero_mul])
  have hmc : HasCompactSupport m :=
    (ψ.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)).mul_right
  refine ⟨m, hm, hmc, ?_⟩
  intro z hz
  exact ((chartCompactTargetCutoff_eq_one_nhds Ω S hS hsub).filter_mono
    (nhds_le_nhdsSet hz)).mono (fun w hw => by
      change ψ w = 1 at hw
      simp only [m, hw, Complex.ofReal_one, one_mul])

/-- No compact support of the coefficient is required. The test is the genuine
chart test and the derivatives retain their literal Wirtinger factors. -/
theorem chartSmoothCoefficient_dbar_formalAdjoint {Ω : Opens ℂ}
    (f : 𝓓(Ω, ℂ)) {c : ℂ → ℂ} (hc : ContDiffOn ℝ ∞ c Ω) :
    (∫ z, star (localDbar f z) * c z) =
      ∫ z, star (f z) * (-localDpartial c z) := by
  obtain ⟨m, hm, hmc, hme⟩ :=
    exists_chartCompactSmoothExtension f.hasCompactSupport f.tsupport_subset hc
  let ft : 𝓓((⊤ : Opens ℂ), ℂ) :=
    ⟨f, f.contDiff, f.hasCompactSupport, subset_univ _⟩
  let mt : 𝓓((⊤ : Opens ℂ), ℂ) := ⟨m, hm, hmc, subset_univ _⟩
  have h := chartDbar_formalAdjoint ft mt
  change (∫ z, star (localDbar f z) * m z) =
    ∫ z, star (f z) * (-localDpartial m z) at h
  calc
    _ = ∫ z, star (localDbar f z) * m z := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only
        by_cases hz : z ∈ tsupport (f : ℂ → ℂ)
        · rw [(hme z hz).eq_of_nhds]
        · have hd : localDbar f z = 0 :=
            image_eq_zero_of_notMem_tsupport (fun ht => hz (chartDbar_support Ω f ht))
          rw [hd, star_zero, zero_mul, zero_mul]
    _ = ∫ z, star (f z) * (-localDpartial m z) := h
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only
        by_cases hz : z ∈ tsupport (f : ℂ → ℂ)
        · unfold localDpartial
          rw [(hme z hz).fderiv_eq]
        · rw [image_eq_zero_of_notMem_tsupport hz, star_zero, zero_mul, zero_mul]

end ArithCoh.Archimedean
