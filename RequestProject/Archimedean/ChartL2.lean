module

public import RequestProject.Archimedean.ChartDbarTranslation
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The actual chart test functions in L2

The Hilbert classes below are made from the original smooth compactly supported
functions, with complex-plane volume. Their norm and translation modulus are
derived from the actual integrals, rather than supplied as operator hypotheses.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory
open scoped Distributions ContDiff

namespace ArithCoh.Archimedean

abbrev ChartL2 := Lp ℂ 2 (volume : Measure ℂ)

variable {Ω : Opens ℂ}

theorem test_memLp_two (f : 𝓓(Ω, ℂ)) : MemLp f 2 (volume : Measure ℂ) :=
  f.contDiff.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

/-- The L2 equivalence class of the original chart test function. -/
def chartTestL2 (f : 𝓓(Ω, ℂ)) : ChartL2 := (test_memLp_two f).toLp f

theorem coeFn_chartTestL2 (f : 𝓓(Ω, ℂ)) :
    (chartTestL2 f : ℂ → ℂ) =ᵐ[volume] f :=
  (test_memLp_two f).coeFn_toLp

theorem chartL2_norm_sq (g : ChartL2) : ‖g‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem chartTestL2_norm_sq (f : 𝓓(Ω, ℂ)) :
    ‖chartTestL2 f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 := by
  rw [chartL2_norm_sq]
  exact integral_congr_ae ((coeFn_chartTestL2 f).mono fun _ h =>
    congrArg (fun a : ℂ => ‖a‖ ^ 2) h)

/-- Actual translation on the complex-plane L2 space. -/
def chartL2Translate (v : ℂ) : ChartL2 →ₗᵢ[ℂ] ChartL2 :=
  Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) (· + v) (measurePreserving_add_right volume v)

theorem coeFn_chartL2Translate (v : ℂ) (g : ChartL2) :
    (chartL2Translate v g : ℂ → ℂ) =ᵐ[volume] fun z => g (z + v) :=
  Lp.coeFn_compMeasurePreserving _ _

theorem chartTestL2_translation_norm_sq (f : 𝓓(Ω, ℂ)) (v : ℂ) :
    ‖chartL2Translate v (chartTestL2 f) - chartTestL2 f‖ ^ 2 =
      ∫ z, ‖f (z + v) - f z‖ ^ 2 := by
  rw [chartL2_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (chartL2Translate v (chartTestL2 f)) (chartTestL2 f),
    coeFn_chartL2Translate v (chartTestL2 f), coeFn_chartTestL2 f,
    (measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp
      (coeFn_chartTestL2 f)] with z hsub htrans hf hshift
  simp only [hsub, Pi.sub_apply, htrans, hf, Function.comp_apply] at hshift ⊢
  rw [hshift]

/-- A bound on the original dbar energy gives the Hilbert translation modulus. -/
theorem chartTestL2_translation_le (f : 𝓓(Ω, ℂ)) {B : ℝ} (hB : 0 ≤ B)
    (henergy : (∫ z, ‖localDbar f z‖ ^ 2) ≤ B ^ 2) (v : ℂ) :
    ‖chartL2Translate v (chartTestL2 f) - chartTestL2 f‖ ≤ (2 * B) * ‖v‖ := by
  have hsq := (test_translation_le_dbar_energy f v).trans
    (mul_le_mul_of_nonneg_left henergy (by positivity : 0 ≤ 4 * ‖v‖ ^ 2))
  rw [← chartTestL2_translation_norm_sq] at hsq
  have hbound : 0 ≤ (2 * B) * ‖v‖ := by positivity
  nlinarith [norm_nonneg (chartL2Translate v (chartTestL2 f) - chartTestL2 f)]

end ArithCoh.Archimedean
