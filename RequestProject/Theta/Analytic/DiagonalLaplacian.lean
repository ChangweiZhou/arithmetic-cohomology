module

public import RequestProject.Theta.Analytic.ThetaCurvature
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# D04 cut, step (2c): the Laplacian of a diagonal restriction

For `H : ℂ × ℂ → ℝ` of class `C²` at `(x, x)`:

  `Δ (z ↦ H(z, z))(x) = Δ₁H + Δ₂H + 2 (∂²H/∂x∂u + ∂²H/∂y∂v)`,

with `Δ₁, Δ₂` the Laplacians in the two variables (`diagLaplacian_eq`). The mixed term
`∂²H/∂x∂u + ∂²H/∂y∂v` is the real part of `4 ∂_z ∂̄_w H` (`arakelovMixedWirtinger` in
rr/FaltingsArakelovAdmissibleOmegaCalculus.lean). This is the calculus behind the curvature of the
Arakelov metric `‖dz‖_Ar(z) = exp(−H(z, z))` on `Ω¹`, with `H` the diagonal regularisation of
`log G`.
-/

@[expose] public noncomputable section

open Complex InnerProductSpace
open scoped Laplacian

namespace ArithCoh.Theta

/-- **Laplacian of the diagonal restriction.** -/
theorem diagLaplacian_eq {H : ℂ × ℂ → ℝ} {x : ℂ} (hH : ContDiffAt ℝ 2 H (x, x)) :
    Δ (fun z => H (z, z)) x =
      (fderiv ℝ (fderiv ℝ H) (x, x) (1, 0) (1, 0) +
        fderiv ℝ (fderiv ℝ H) (x, x) (I, 0) (I, 0)) +
      (fderiv ℝ (fderiv ℝ H) (x, x) (0, 1) (0, 1) +
        fderiv ℝ (fderiv ℝ H) (x, x) (0, I) (0, I)) +
      2 * (fderiv ℝ (fderiv ℝ H) (x, x) (1, 0) (0, 1) +
        fderiv ℝ (fderiv ℝ H) (x, x) (I, 0) (0, I)) := by
  set d : ℂ →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.id ℝ ℂ).prod (ContinuousLinearMap.id ℝ ℂ)
  have hd : ∀ z, d z = (z, z) := fun z => rfl
  have hHd : ∀ᶠ z in nhds x, ContDiffAt ℝ 2 H (d z) :=
    d.continuous.continuousAt.eventually (hH.eventually (by simp))
  have hfd : fderiv ℝ (fun z => H (z, z)) =ᶠ[nhds x] fun z => (fderiv ℝ H (d z)).comp d := by
    filter_upwards [hHd] with z hz
    exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp z d.hasFDerivAt).fderiv
  have h2 : DifferentiableAt ℝ (fderiv ℝ H) (d x) :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hD : HasFDerivAt (fun z => (fderiv ℝ H (d z)).comp d)
      (((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) ℝ).flip d).comp ((fderiv ℝ (fderiv ℝ H) (d x)).comp d))
      x :=
    ((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) ℝ).flip d).hasFDerivAt.comp x
      (h2.hasFDerivAt.comp x d.hasFDerivAt)
  have hsymm : ∀ u v : ℂ × ℂ, fderiv ℝ (fderiv ℝ H) (x, x) u v =
      fderiv ℝ (fderiv ℝ H) (x, x) v u := fun u v =>
    ContDiffAt.isSymmSndFDerivAt hH (by simp [minSmoothness]) u v
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hfd.fderiv_eq, hD.fderiv]
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, hd]
  have e1 : ((1 : ℂ), (1 : ℂ)) = ((1 : ℂ), (0 : ℂ)) + ((0 : ℂ), (1 : ℂ)) := by simp
  have e2 : (I, I) = ((I : ℂ), (0 : ℂ)) + ((0 : ℂ), (I : ℂ)) := by simp
  rw [e1, e2]
  simp only [map_add, ContinuousLinearMap.add_apply]
  rw [hsymm (0, 1) (1, 0), hsymm (0, I) (I, 0)]
  ring

end ArithCoh.Theta
