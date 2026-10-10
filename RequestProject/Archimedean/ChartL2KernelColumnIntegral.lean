module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Tactic

/-! Fresh reconstruction of the plane-L2 column identification. Bounded
inner products and absolute Fubini identify the Bochner integral; no point
evaluation on an L2 class is assumed continuous. The explicit Lp carrier is
definitionally the published chart-L2 carrier. -/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace ArithCoh.Archimedean

theorem chartL2_integral_columns_eq
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    (F : Y → Lp ℂ 2 (volume : Measure ℂ)) (k : Y → ℂ → ℂ)
    (g : Lp ℂ 2 (volume : Measure ℂ))
    (hF : Integrable F μ)
    (hcol : ∀ᵐ y ∂μ, (F y : ℂ → ℂ) =ᵐ[volume] k y)
    (hrow : ∀ᵐ x ∂volume, Integrable (fun y => k y x) μ)
    (hg : (g : ℂ → ℂ) =ᵐ[volume] fun x => ∫ y, k y x ∂μ)
    (hprod : ∀ v : Lp ℂ 2 (volume : Measure ℂ),
      Integrable (fun p : Y × ℂ => inner ℂ (v p.2) (k p.1 p.2)) (μ.prod volume)) :
    (∫ y, F y ∂μ) = g := by
  apply ext_inner_left ℂ
  intro v
  calc
    inner ℂ v (∫ y, F y ∂μ) = ∫ y, inner ℂ v (F y) ∂μ := (integral_inner hF v).symm
    _ = ∫ y, ∫ x : ℂ, inner ℂ (v x) (k y x) ∂(volume : Measure ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hcol] with y hy
      rw [L2.inner_def]
      apply integral_congr_ae
      exact hy.mono (fun x hx => by
        change inner ℂ (v x) (F y x) = inner ℂ (v x) (k y x)
        rw [hx])
    _ = ∫ x : ℂ, ∫ y, inner ℂ (v x) (k y x) ∂μ := integral_integral_swap (hprod v)
    _ = inner ℂ v g := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hrow, hg] with x hxi hxg
      rw [hxg]
      exact integral_inner hxi (v x)

end ArithCoh.Archimedean
