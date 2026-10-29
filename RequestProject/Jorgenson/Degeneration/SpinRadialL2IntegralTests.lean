module
public import RequestProject.Jorgenson.Degeneration.SpinRadialTestSpace
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Actual radial Bochner integral identification using original compact tests

This is the radial, compact-test version of the existing plane column-integral
argument. Test density removes the finite receiving-support requirement.
-/
@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialL2_integral_columns_eq_of_test
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    (F : Y → RadialL2) (k : Y → ℝ → ℂ) (g : RadialL2)
    (hF : Integrable F μ)
    (hcol : ∀ᵐ y ∂μ, (F y : ℝ → ℂ) =ᵐ[volume] k y)
    (hrow : ∀ᵐ x ∂volume, Integrable (fun y => k y x) μ)
    (hg : (g : ℝ → ℂ) =ᵐ[volume] fun x => ∫ y, k y x ∂μ)
    (hprod : ∀ v : RadialTest, Integrable
      (fun p : Y × ℝ => inner ℂ (v p.2) (k p.1 p.2)) (μ.prod volume)) :
    (∫ y, F y ∂μ) = g := by
  have hp (v : RadialTest) : ⟪testL2 v, ∫ y, F y ∂μ⟫_ℂ = ⟪testL2 v, g⟫_ℂ := by
    calc
      _ = ∫ y, ⟪testL2 v, F y⟫_ℂ ∂μ := (integral_inner hF (testL2 v)).symm
      _ = ∫ y, ∫ x : ℝ, inner ℂ (v x) (k y x) ∂volume ∂μ := by
        apply integral_congr_ae
        filter_upwards [hcol] with y hy
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [coeFn_testL2 v, hy] with x hx hk
        change inner ℂ (testL2 v x) (F y x) = _
        rw [hx, hk]
      _ = ∫ x : ℝ, ∫ y, inner ℂ (v x) (k y x) ∂μ := integral_integral_swap (hprod v)
      _ = _ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hrow, hg, coeFn_testL2 v] with x hxi hxg hxv
        change (∫ y, inner ℂ (v x) (k y x) ∂μ) = inner ℂ (testL2 v x) (g x)
        rw [hxv, hxg]
        exact integral_inner hxi (v x)
  have he : (fun v : RadialL2 => ⟪v, ∫ y, F y ∂μ⟫_ℂ) = (fun v => ⟪v, g⟫_ℂ) :=
    denseRange_testL2.equalizer (by fun_prop) (by fun_prop) (funext hp)
  exact ext_inner_left ℂ (fun v => congrFun he v)

end ArithCoh.Jorgenson.Degeneration.Spin
