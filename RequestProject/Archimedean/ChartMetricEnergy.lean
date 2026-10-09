module

public import RequestProject.Archimedean.ChartCutoffEnergy
public import Mathlib.Topology.Order.Compact

/-!
# Weighted chart energies for the original compactly supported coefficients

The weight need only be continuous on the actual open chart. Vanishing away
from the test function's support makes the weighted integrand continuous on
the whole plane. Positivity on a compact patch gives proved comparison
constants, and hence transfers the actual dbar Rellich theorem to weighted
coefficient energies.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set
open scoped Distributions Topology

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

def chartWeightedNormSq (w : ℂ → ℝ) (f : 𝓓(Ω, ℂ)) : ℝ :=
  ∫ z, w z * ‖f z‖ ^ 2

theorem continuous_weighted_test_norm_sq {w : ℂ → ℝ} (hw : ContinuousOn w Ω)
    (f : 𝓓(Ω, ℂ)) : Continuous (fun z => w z * ‖f z‖ ^ 2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ tsupport f
  · exact (hw.continuousAt (Ω.isOpen.mem_nhds (f.tsupport_subset hz))).mul
      (f.contDiff.continuous.norm.pow 2).continuousAt
  · have hzero : (f : ℂ → ℂ) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    exact hzero.mono (fun y hy => by
      change f y = 0 at hy
      simp only [hy, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero])

theorem integrable_weighted_test_norm_sq {w : ℂ → ℝ} (hw : ContinuousOn w Ω)
    (f : 𝓓(Ω, ℂ)) : Integrable (fun z => w z * ‖f z‖ ^ 2) := by
  have hc : HasCompactSupport (fun z => ‖f z‖ ^ 2) :=
    f.hasCompactSupport.comp_left (g := fun a : ℂ => ‖a‖ ^ 2) (by simp)
  exact (continuous_weighted_test_norm_sq hw f).integrable_of_hasCompactSupport hc.mul_left

theorem chartWeightedNormSq_bounds {w : ℂ → ℝ} (hw : ContinuousOn w Ω)
    (f : 𝓓(Ω, ℂ)) {c C : ℝ}
    (hb : ∀ z ∈ tsupport f, c ≤ w z ∧ w z ≤ C) :
    c * ‖chartTestL2 f‖ ^ 2 ≤ chartWeightedNormSq w f ∧
      chartWeightedNormSq w f ≤ C * ‖chartTestL2 f‖ ^ 2 := by
  have hp : ∀ z, c * ‖f z‖ ^ 2 ≤ w z * ‖f z‖ ^ 2 ∧
      w z * ‖f z‖ ^ 2 ≤ C * ‖f z‖ ^ 2 := by
    intro z
    by_cases hz : z ∈ tsupport f
    · exact ⟨mul_le_mul_of_nonneg_right (hb z hz).1 (sq_nonneg _),
        mul_le_mul_of_nonneg_right (hb z hz).2 (sq_nonneg _)⟩
    · simp only [image_eq_zero_of_notMem_tsupport hz, norm_zero,
        zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl, and_self]
  have hi := integrable_test_norm_sq f
  have hwf := integrable_weighted_test_norm_sq hw f
  have hlo := integral_mono (hi.const_mul c) hwf (fun z => (hp z).1)
  have hhi := integral_mono hwf (hi.const_mul C) (fun z => (hp z).2)
  rw [integral_const_mul, ← chartTestL2_norm_sq] at hlo hhi
  exact ⟨hlo, hhi⟩

theorem exists_positive_chart_weight_bounds {w : ℂ → ℝ}
    (hw : ContinuousOn w Ω) (hpos : ∀ z ∈ Ω, 0 < w z)
    {T : Set ℂ} (hT : IsCompact T) (hsub : T ⊆ Ω) :
    ∃ c > 0, ∃ C, c ≤ C ∧ ∀ z ∈ T, c ≤ w z ∧ w z ≤ C := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, 1, le_refl _, by simp⟩
  · obtain ⟨a, ha, hmin⟩ := hT.exists_isMinOn hne (hw.mono hsub)
    obtain ⟨b, hb, hmax⟩ := hT.exists_isMaxOn hne (hw.mono hsub)
    exact ⟨w a, hpos a (hsub ha), w b, hmax ha,
      fun z hz => ⟨hmin hz, hmax hz⟩⟩

theorem exists_chartWeightedGraph_bounds {w : ℂ → ℝ}
    (hw : ContinuousOn w Ω) (hpos : ∀ z ∈ Ω, 0 < w z)
    {T : Set ℂ} (hT : IsCompact T) (hsub : T ⊆ Ω) :
    ∃ c > 0, ∃ C, c ≤ C ∧ ∀ f : 𝓓(Ω, ℂ), tsupport f ⊆ T →
      (c * ‖chartTestL2 f‖ ^ 2 ≤ chartWeightedNormSq w f ∧
        chartWeightedNormSq w f ≤ C * ‖chartTestL2 f‖ ^ 2) ∧
      (c * ‖chartTestL2 (chartDbar Ω f)‖ ^ 2 ≤
          chartWeightedNormSq w (chartDbar Ω f) ∧
        chartWeightedNormSq w (chartDbar Ω f) ≤
          C * ‖chartTestL2 (chartDbar Ω f)‖ ^ 2) := by
  obtain ⟨c, hc, C, hcC, hb⟩ := exists_positive_chart_weight_bounds hw hpos hT hsub
  refine ⟨c, hc, C, hcC, ?_⟩
  intro f hf
  exact ⟨chartWeightedNormSq_bounds hw f (fun z hz => hb z (hf hz)),
    chartWeightedNormSq_bounds hw (chartDbar Ω f)
      (fun z hz => hb z (hf (chartDbar_support Ω f hz)))⟩

/-- Weighted energy bounds yield compactness in the original chart L2 space.
The constants are obtained from positivity on the compact patch. -/
theorem isCompact_closure_chartTestL2_of_weighted {w : ℂ → ℝ}
    (hw : ContinuousOn w Ω) (hpos : ∀ z ∈ Ω, 0 < w z)
    {T : Set ℂ} (hT : IsCompact T) (hsub : T ⊆ Ω)
    (S : Set (𝓓(Ω, ℂ))) {M B : ℝ}
    (hsupport : ∀ f ∈ S, tsupport f ⊆ T)
    (hnorm : ∀ f ∈ S, chartWeightedNormSq w f ≤ M)
    (henergy : ∀ f ∈ S, chartWeightedNormSq w (chartDbar Ω f) ≤ B) :
    IsCompact (closure (chartTestL2 '' S)) := by
  obtain ⟨c, hc, C, _, hcmp⟩ := exists_chartWeightedGraph_bounds hw hpos hT hsub
  obtain ⟨R, hR⟩ := hT.isBounded.subset_closedBall (0 : ℂ)
  let A : ℝ := max (M / c) 0 + 1
  let D : ℝ := max (B / c) 0 + 1
  have hA : 1 ≤ A := by dsimp [A]; linarith [le_max_right (M / c) 0]
  have hD : 1 ≤ D := by dsimp [D]; linarith [le_max_right (B / c) 0]
  apply isCompact_closure_chartTestL2 S (R := R) (M := A) (B := D) (by linarith)
  · intro f hf
    have hsq : ‖chartTestL2 f‖ ^ 2 ≤ M / c :=
      (le_div_iff₀ hc).mpr (by
        simpa only [mul_comm] using ((hcmp f (hsupport f hf)).1.1.trans (hnorm f hf)))
    have hMA : M / c ≤ A := by dsimp [A]; linarith [le_max_left (M / c) 0]
    nlinarith only [hsq, hMA, hA, sq_nonneg (‖chartTestL2 f‖ - 1)]
  · intro f hf
    exact (hsupport f hf).trans hR
  · intro f hf
    have hsq : ‖chartTestL2 (chartDbar Ω f)‖ ^ 2 ≤ B / c :=
      (le_div_iff₀ hc).mpr (by
        simpa only [mul_comm] using ((hcmp f (hsupport f hf)).2.1.trans (henergy f hf)))
    have hBD : B / c ≤ D := by dsimp [D]; linarith [le_max_left (B / c) 0]
    change (∫ z, ‖chartDbar Ω f z‖ ^ 2) ≤ D ^ 2
    rw [← chartTestL2_norm_sq (chartDbar Ω f)]
    nlinarith only [hsq, hBD, hD, sq_nonneg (D - 1)]

end ArithCoh.Archimedean
