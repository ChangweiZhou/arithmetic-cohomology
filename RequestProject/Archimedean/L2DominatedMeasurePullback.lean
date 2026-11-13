module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Direct scalar L2 pullback under a dominated pushforward measure

An almost-everywhere measurable map whose pushforward is bounded by the target
measure induces a complex-linear contraction on actual L2 classes. This uses
the literal function composition and does not require global measurability of
an arbitrarily extended inverse chart.
-/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace ArithCoh.Archimedean

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (ν : Measure X) (μ : Measure Y) (φ : X → Y)
  (hφ : AEMeasurable φ ν) (hdom : Measure.map φ ν ≤ μ)

include hφ hdom

theorem l2DominatedPullback_memLp (f : Lp ℂ 2 μ) : MemLp (f ∘ φ) 2 ν :=
  ((Lp.memLp f).mono_measure hdom).comp_of_map hφ

/-- The literal composition class, with its integrability supplied by the
proved pushforward inequality. -/
def l2DominatedPullback (f : Lp ℂ 2 μ) : Lp ℂ 2 ν :=
  (l2DominatedPullback_memLp ν μ φ hφ hdom f).toLp (f ∘ φ)

theorem l2DominatedPullback_ae (f : Lp ℂ 2 μ) :
    l2DominatedPullback ν μ φ hφ hdom f =ᵐ[ν] f ∘ φ :=
  (l2DominatedPullback_memLp ν μ φ hφ hdom f).coeFn_toLp

theorem l2DominatedPullback_add (f g : Lp ℂ 2 μ) :
    l2DominatedPullback ν μ φ hφ hdom (f + g) =
      l2DominatedPullback ν μ φ hφ hdom f + l2DominatedPullback ν μ φ hφ hdom g := by
  apply Lp.ext
  filter_upwards [l2DominatedPullback_ae ν μ φ hφ hdom (f + g),
    l2DominatedPullback_ae ν μ φ hφ hdom f,
    l2DominatedPullback_ae ν μ φ hφ hdom g,
    Lp.coeFn_add (l2DominatedPullback ν μ φ hφ hdom f)
      (l2DominatedPullback ν μ φ hφ hdom g),
    ae_of_ae_map hφ (ae_mono hdom (Lp.coeFn_add f g))] with x hsum hf hg hout hin
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply] at hsum hf hg hout hin
  change l2DominatedPullback ν μ φ hφ hdom (f + g) x = _
  rw [hsum, hout, hf, hg]
  exact hin

theorem l2DominatedPullback_smul (a : ℂ) (f : Lp ℂ 2 μ) :
    l2DominatedPullback ν μ φ hφ hdom (a • f) =
      a • l2DominatedPullback ν μ φ hφ hdom f := by
  apply Lp.ext
  filter_upwards [l2DominatedPullback_ae ν μ φ hφ hdom (a • f),
    l2DominatedPullback_ae ν μ φ hφ hdom f,
    Lp.coeFn_smul a (l2DominatedPullback ν μ φ hφ hdom f),
    ae_of_ae_map hφ (ae_mono hdom (Lp.coeFn_smul a f))] with x hsmul hf hout hin
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply] at hsmul hf hout hin
  rw [hsmul, hout, hf]
  exact hin

def l2DominatedPullbackLinear : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν where
  toFun := l2DominatedPullback ν μ φ hφ hdom
  map_add' := l2DominatedPullback_add ν μ φ hφ hdom
  map_smul' := l2DominatedPullback_smul ν μ φ hφ hdom

/-- Domination gives operator norm at most one. -/
theorem l2DominatedPullback_norm_le (f : Lp ℂ 2 μ) :
    ‖l2DominatedPullback ν μ φ hφ hdom f‖ ≤ ‖f‖ := by
  rw [l2DominatedPullback, Lp.norm_toLp, Lp.norm_def,
    ← eLpNorm_map_measure ((Lp.memLp f).mono_measure hdom).aestronglyMeasurable hφ]
  exact ENNReal.toReal_mono (Lp.memLp f).2.ne (eLpNorm_mono_measure f hdom)

/-- The actual complex-linear contraction between the two scalar L2 spaces. -/
def l2DominatedPullbackCLM : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν :=
  (l2DominatedPullbackLinear ν μ φ hφ hdom).mkContinuous 1 (by
    intro f
    simpa only [one_mul] using l2DominatedPullback_norm_le ν μ φ hφ hdom f)

theorem l2DominatedPullbackCLM_ae (f : Lp ℂ 2 μ) :
    l2DominatedPullbackCLM ν μ φ hφ hdom f =ᵐ[ν] f ∘ φ :=
  l2DominatedPullback_ae ν μ φ hφ hdom f

theorem l2DominatedPullbackCLM_norm_le (f : Lp ℂ 2 μ) :
    ‖l2DominatedPullbackCLM ν μ φ hφ hdom f‖ ≤ ‖f‖ :=
  l2DominatedPullback_norm_le ν μ φ hφ hdom f

end ArithCoh.Archimedean
