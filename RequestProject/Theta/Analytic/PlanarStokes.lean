module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Stokes in the plane for compactly supported functions (T5 sub-plan, the planar core of H2)

For `f g : ℂ → ℝ` that are `C²`, with `g` compactly supported,
`∫ (∂ₓf ∂ᵧg − ∂ᵧf ∂ₓg) = 0` (`integral_dx_dy_sub_dy_dx_eq_zero`), i.e. `∫ df ∧ dg = 0`. This is
the local identity behind `⟨df, ⋆dg⟩ = 0`, the orthogonality `E ⊥ E*` of H2. The proof is two
integrations by parts and the symmetry of second derivatives.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Theta

/-- The directional derivative `∂ᵥ f`. -/
def dirDeriv (f : ℂ → ℝ) (v : ℂ) (x : ℂ) : ℝ := fderiv ℝ f x v

theorem continuous_dirDeriv {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (v : ℂ) :
    Continuous (dirDeriv f v) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem hasCompactSupport_dirDeriv {f : ℂ → ℝ} (hf : HasCompactSupport f) (v : ℂ) :
    HasCompactSupport (dirDeriv f v) :=
  hf.fderiv_apply (𝕜 := ℝ) v

/-- Mixed partial derivatives commute for `C²` functions. -/
theorem dirDeriv_comm {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (v w : ℂ) (x : ℂ) :
    dirDeriv (dirDeriv f v) w x = dirDeriv (dirDeriv f w) v x := by
  have hd : ∀ u w y, dirDeriv (dirDeriv f u) w y = fderiv ℝ (fderiv ℝ f) y w u := by
    intro u w y
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y
    change fderiv ℝ (fun y => fderiv ℝ f y u) y w = _
    rw [fderiv_clm_apply h1 (differentiableAt_const u)]
    simp
  have hsymm := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  rw [hd, hd]
  exact hsymm w v

/-- **Planar Stokes**: `∫ (∂ₓf ∂ᵧg − ∂ᵧf ∂ₓg) = 0` for `C²` functions, `g` compactly supported. -/
theorem integral_dx_dy_sub_dy_dx_eq_zero {f g : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    ∫ x, (dirDeriv f 1 x * dirDeriv g Complex.I x - dirDeriv f Complex.I x * dirDeriv g 1 x)
      = 0 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hfx : ContDiff ℝ 1 (dirDeriv f 1) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hfy : ContDiff ℝ 1 (dirDeriv f Complex.I) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hint : ∀ {a b : ℂ → ℝ}, Continuous a → Continuous b → HasCompactSupport b →
      Integrable (fun x => a x * b x) := fun ha hb hbc =>
    (ha.mul hb).integrable_of_hasCompactSupport hbc.mul_left
  -- `∫ ∂ₓf ∂ᵧg = -∫ ∂ᵧ∂ₓf g` and `∫ ∂ᵧf ∂ₓg = -∫ ∂ₓ∂ᵧf g`
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := dirDeriv f 1) (g := g) (v := Complex.I)
    (hint (continuous_dirDeriv hfx _) hg1.continuous hgc)
    (hint hfx.continuous (continuous_dirDeriv hg1 _) (hasCompactSupport_dirDeriv hgc _))
    (hint hfx.continuous hg1.continuous hgc) (hfx.differentiable one_ne_zero)
    (hg1.differentiable one_ne_zero)
  have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := dirDeriv f Complex.I) (g := g) (v := 1)
    (hint (continuous_dirDeriv hfy _) hg1.continuous hgc)
    (hint hfy.continuous (continuous_dirDeriv hg1 _) (hasCompactSupport_dirDeriv hgc _))
    (hint hfy.continuous hg1.continuous hgc) (hfy.differentiable one_ne_zero)
    (hg1.differentiable one_ne_zero)
  rw [integral_sub (hint hfx.continuous (continuous_dirDeriv hg1 _)
      (hasCompactSupport_dirDeriv hgc _))
    (hint hfy.continuous (continuous_dirDeriv hg1 _) (hasCompactSupport_dirDeriv hgc _))]
  have hc : ∀ x, fderiv ℝ (dirDeriv f 1) x Complex.I = fderiv ℝ (dirDeriv f Complex.I) x 1 :=
    fun x => dirDeriv_comm hf 1 Complex.I x
  simp only [dirDeriv] at h1 h2 hc ⊢
  rw [h1, h2]
  simp_rw [hc]
  ring

end ArithCoh.Theta
