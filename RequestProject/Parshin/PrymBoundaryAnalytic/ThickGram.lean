module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open scoped BigOperators
namespace ArithCoh.Parshin.PrymBoundaryAnalytic

/-- Actual coefficient Gram integrals on a fixed finite-measure patch.
The convention is conjugate-linear in the first basis index. -/
def patchGram {Z : Type*} [MeasurableSpace Z] {d : ℕ}
    (μ : Measure Z) (f : Fin d → Z → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => ∫ z, star (f i z)*f j z ∂μ

/-- Thick-patch Gram convergence is proved from convergence and domination
of the actual functions. No Gram-matrix convergence is assumed. -/
theorem patchGram_tendsto {X Z : Type*} [MeasurableSpace Z] {d : ℕ}
    {l : Filter X} [l.IsCountablyGenerated] (μ : Measure Z) [IsFiniteMeasure μ]
    (f : X → Fin d → Z → ℂ) (f₀ : Fin d → Z → ℂ) (M : ℝ)
    (hmeas : ∀ᶠ x in l, ∀ i, AEStronglyMeasurable (f x i) μ)
    (hbound : ∀ᶠ x in l, ∀ i, ∀ᵐ z ∂μ, ‖f x i z‖ ≤ M)
    (hpoint : ∀ i, ∀ᵐ z ∂μ, Tendsto (fun x => f x i z) l (𝓝 (f₀ i z))) :
    Tendsto (fun x => patchGram μ (f x)) l (𝓝 (patchGram μ f₀)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M^2)
  · filter_upwards [hmeas] with x hx
    exact (hx i).star.mul (hx j)
  · filter_upwards [hbound] with x hx
    filter_upwards [hx i,hx j] with z hi hj
    rw [norm_mul,norm_star]
    simpa only [pow_two] using
      (mul_le_mul hi hj (norm_nonneg (f x j z)) ((norm_nonneg (f x i z)).trans hi))
  · exact integrable_const _
  · filter_upwards [hpoint i,hpoint j] with z hi hj
    exact hi.star.mul hj

/-- A finite atlas of fixed patches preserves the derived convergence.
This does not construct a geometric atlas or its transition maps. -/
def finitePatchGram {Z : Type*} [MeasurableSpace Z] {d k : ℕ}
    (μ : Fin k → Measure Z) (f : Fin k → Fin d → Z → ℂ) :
    Matrix (Fin d) (Fin d) ℂ := ∑ a, patchGram (μ a) (f a)

theorem finitePatchGram_tendsto {X Z : Type*} [MeasurableSpace Z] {d k : ℕ}
    {l : Filter X} [l.IsCountablyGenerated]
    (μ : Fin k → Measure Z) (hfinite : ∀ a, IsFiniteMeasure (μ a))
    (f : X → Fin k → Fin d → Z → ℂ) (f₀ : Fin k → Fin d → Z → ℂ) (M : Fin k → ℝ)
    (hmeas : ∀ a, ∀ᶠ x in l, ∀ i, AEStronglyMeasurable (f x a i) (μ a))
    (hbound : ∀ a, ∀ᶠ x in l, ∀ i, ∀ᵐ z ∂μ a, ‖f x a i z‖ ≤ M a)
    (hpoint : ∀ a i, ∀ᵐ z ∂μ a, Tendsto (fun x => f x a i z) l (𝓝 (f₀ a i z))) :
    Tendsto (fun x => finitePatchGram μ (f x)) l (𝓝 (finitePatchGram μ f₀)) := by
  apply tendsto_finset_sum
  intro a ha
  letI := hfinite a
  exact patchGram_tendsto (μ a) (fun x => f x a) (f₀ a) (M a)
    (hmeas a) (hbound a) (hpoint a)

end ArithCoh.Parshin.PrymBoundaryAnalytic
