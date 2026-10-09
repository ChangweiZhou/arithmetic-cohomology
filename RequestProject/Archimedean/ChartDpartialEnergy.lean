module

public import RequestProject.Archimedean.ChartDbarAdjoint
public import RequestProject.Archimedean.ChartRellich

/-!
# The complementary chart derivative has the same compact-support energy

Conjugation identifies the actual complementary Wirtinger derivative with the
already constructed dbar. Its compact-support energy and Rellich estimate are
therefore inherited without a new ellipticity assumption. These are chart
test-function statements; the global weighted adjoint domain is separate.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set
open scoped Distributions ContDiff Topology

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

theorem chartDpartial_eq_conj_dbar_conj (f : 𝓓(Ω, ℂ)) :
    chartDpartial Ω f = chartConj Ω (chartDbar Ω (chartConj Ω f)) := by
  apply TestFunction.ext
  intro z
  simp only [chartDpartial_apply, chartConj_apply, chartDbar_apply,
    localDbar, dbarCoefficient_apply, chartConj_fderiv]
  simp [Complex.star_def, map_mul, map_add, map_inv₀, sub_eq_add_neg]

theorem norm_chartDpartial_eq_norm_dbar_conj (f : 𝓓(Ω, ℂ)) (z : ℂ) :
    ‖chartDpartial Ω f z‖ = ‖localDbar (chartConj Ω f) z‖ := by
  rw [chartDpartial_eq_conj_dbar_conj, chartConj_apply, norm_star, chartDbar_apply]

theorem test_chartDpartial_energy (f : 𝓓(Ω, ℂ)) :
    (∫ z, ‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z Complex.I‖ ^ 2) =
      4 * ∫ z, ‖chartDpartial Ω f z‖ ^ 2 := by
  have h := test_localDbar_energy (chartConj Ω f)
  simp only [chartConj_fderiv, norm_star] at h
  simpa only [norm_chartDpartial_eq_norm_dbar_conj] using h

/-- The exact flat dbar and formal-adjoint energies coincide on the original tests. -/
theorem test_localDbar_energy_eq_dpartial (f : 𝓓(Ω, ℂ)) :
    (∫ z, ‖localDbar f z‖ ^ 2) = ∫ z, ‖chartDpartial Ω f z‖ ^ 2 := by
  have h1 := test_localDbar_energy f
  have h2 := test_chartDpartial_energy f
  linarith

/-- The accepted local Rellich theorem applies to the complementary derivative
through the proved exact energy equality. -/
theorem isCompact_closure_chartTestL2_of_dpartial (S : Set (𝓓(Ω, ℂ)))
    {R M B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ f ∈ S, ‖chartTestL2 f‖ ≤ M)
    (hsupp : ∀ f ∈ S, tsupport f ⊆ Metric.closedBall (0 : ℂ) R)
    (henergy : ∀ f ∈ S, (∫ z, ‖chartDpartial Ω f z‖ ^ 2) ≤ B ^ 2) :
    IsCompact (closure (chartTestL2 '' S)) := by
  apply isCompact_closure_chartTestL2 S hB hbdd hsupp
  intro f hf
  rw [test_localDbar_energy_eq_dpartial]
  exact henergy f hf

end ArithCoh.Archimedean
