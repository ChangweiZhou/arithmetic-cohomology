module

public import RequestProject.Jorgenson.Degeneration.SurfaceDifferentials
public import Mathlib.Analysis.Normed.Group.Bounded

/-! # Quantitative periods on fixed exterior curves

Holomorphic covectors and smooth chart curves give integrable pullbacks.
Uniform coefficient errors therefore give actual period errors, with a fixed
speed bound obtained from compactness of the parameter interval.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Differentials

open ArithCoh.Jorgenson.Surface

universe u
variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

theorem period_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ω : Differential S E) (i : S.ι) (γ : ℝ → ℂ)
    (hγ : ContDiff ℝ 1 γ) (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target) :
    IntervalIntegrable (fun t => deriv γ t • coefficient ω i (γ t)) MeasureTheory.volume 0 1 :=
  (hγ.continuous_deriv_one.continuousOn.smul
    ((coefficient_holomorphic ω i).continuousOn.comp hγ.continuous.continuousOn hmem)).intervalIntegrable

theorem curve_speed_bound (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ t ∈ uIcc (0 : ℝ) 1, ‖deriv γ t‖ ≤ V := by
  obtain ⟨V, hV⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hγ.continuous_deriv_one.continuousOn
  exact ⟨|V|, abs_nonneg V, fun t ht => (hV t ht).trans (le_abs_self V)⟩

theorem period_difference_bound (ω η : Differential S ℂ) (i : S.ι) (γ : ℝ → ℂ)
    (hγ : ContDiff ℝ 1 γ) (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target)
    {V C : ℝ} (hV : 0 ≤ V)
    (hspeed : ∀ t ∈ uIcc (0 : ℝ) 1, ‖deriv γ t‖ ≤ V)
    (hcoeff : ∀ t ∈ uIcc (0 : ℝ) 1, ‖coefficient ω i (γ t) - coefficient η i (γ t)‖ ≤ C) :
    ‖period ω i γ - period η i γ‖ ≤ V * C := by
  unfold period
  rw [← intervalIntegral.integral_sub (period_integrable ω i γ hγ hmem)
    (period_integrable η i γ hγ hmem)]
  simp_rw [← smul_sub]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := V * C)
    (f := fun t => deriv γ t • (coefficient ω i (γ t) - coefficient η i (γ t))) (by
      intro t ht
      have ht' := uIoc_subset_uIcc ht
      rw [norm_smul]
      exact mul_le_mul (hspeed t ht') (hcoeff t ht') (norm_nonneg _) hV)
  simpa using h

theorem pair_coefficient_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (κ : Fin 2 → Differential S E) (i : S.ι) (γ : ℝ → ℂ)
    (hγ : Continuous γ) (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ uIcc (0 : ℝ) 1,
      ‖coefficient (κ 0) i (γ t)‖ + ‖coefficient (κ 1) i (γ t)‖ ≤ B := by
  have hc (j : Fin 2) : ContinuousOn (fun t => coefficient (κ j) i (γ t)) (uIcc (0 : ℝ) 1) :=
    (coefficient_holomorphic (κ j) i).continuousOn.comp hγ.continuousOn hmem
  obtain ⟨B₀, h₀⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (hc 0)
  obtain ⟨B₁, h₁⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (hc 1)
  refine ⟨|B₀| + |B₁|, by positivity, ?_⟩
  intro t ht
  exact add_le_add ((h₀ t ht).trans (le_abs_self B₀)) ((h₁ t ht).trans (le_abs_self B₁))

end ArithCoh.Jorgenson.Degeneration.Differentials
