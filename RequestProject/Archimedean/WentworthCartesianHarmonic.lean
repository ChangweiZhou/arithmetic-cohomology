module

public import RequestProject.Archimedean.WentworthCollarDifferential
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

set_option autoImplicit false

/-!
# The actual Cartesian coordinate Laplacian agrees with the Euclidean complex Laplacian

The change of coordinates uses a continuous linear equivalence, not an
identification of the product norm on Plane with the Euclidean norm.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar

/-- An actual iterated directional derivative as the second Fréchet derivative. -/
theorem secondDirectional_eq_iteratedFDeriv {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (v p : Plane) :
    fderiv ℝ (fun q => fderiv ℝ u q v) p v = iteratedFDeriv ℝ 2 u p ![v, v] := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) p :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Cartesian coordinates express the original second derivative, with no metric assumptions. -/
theorem laplace_eq_iteratedFDeriv {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (p : Plane) :
    laplace u p = iteratedFDeriv ℝ 2 u p ![(1, 0), (1, 0)] +
      iteratedFDeriv ℝ 2 u p ![(0, 1), (0, 1)] := by
  exact congrArg₂ (· + ·) (secondDirectional_eq_iteratedFDeriv hu (1, 0) p)
    (secondDirectional_eq_iteratedFDeriv hu (0, 1) p)

/-- The explicit coordinate map used by the geometric disk fields. -/
def complexCoordinate : Plane →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap

@[simp] theorem complexCoordinate_x : complexCoordinate (1, 0) = 1 := by
  simp [complexCoordinate, Complex.equivRealProdCLM_symm_apply]

@[simp] theorem complexCoordinate_y : complexCoordinate (0, 1) = Complex.I := by
  simp [complexCoordinate, Complex.equivRealProdCLM_symm_apply]

/-- The actual coordinate Laplacian equals Mathlib's Euclidean Laplacian on ℂ. -/
theorem laplace_complexCoordinate {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (p : Plane) :
    laplace (f ∘ complexCoordinate) p = Laplacian.laplacian f (complexCoordinate p) := by
  rw [laplace_eq_iteratedFDeriv hf.comp_continuousLinearMap]
  rw [complexCoordinate.iteratedFDeriv_comp_right hf p (i := 2) (by simp)]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, complexCoordinate_x, complexCoordinate_y]

/-- Actual global Euclidean harmonicity produces the precise coordinate PDE. -/
theorem harmonic_complexCoordinate {f : ℂ → ℝ}
    (hf : ∀ z, InnerProductSpace.HarmonicAt f z) :
    ContDiff ℝ 2 (f ∘ complexCoordinate) ∧
      ∀ p, laplace (f ∘ complexCoordinate) p = 0 := by
  have hc : ContDiff ℝ 2 f := contDiff_iff_contDiffAt.mpr (fun z => (hf z).1)
  refine ⟨hc.comp_continuousLinearMap, fun p => ?_⟩
  rw [laplace_complexCoordinate hc]
  exact (hf (complexCoordinate p)).2.eq_of_nhds

end ArithCoh.Archimedean.WentworthCollar
end
