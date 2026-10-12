module

public import RequestProject.Archimedean.ChartWirtingerLaplacian
public import RequestProject.Archimedean.WentworthCartesianHarmonic

set_option autoImplicit false

/-! Literal comparison of the original scalar Hessian-trace Laplacian and the
actual Cartesian Laplacian used in the checked geometric disk Green identity.
The real product norm is never identified with the Euclidean complex norm. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean

/-- The original scalar Euclidean expression is Mathlib's actual Euclidean
Laplacian, by its standard complex-plane trace formula. -/
theorem localEuclideanLaplacian_eq_mathlib (f : ℂ → ℂ) (z : ℂ) :
    localEuclideanLaplacian f z = Laplacian.laplacian f z := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [localEuclideanLaplacian, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- The real part of the original scalar Hessian trace is the actual real
Cartesian Laplacian after the explicitly defined real-linear coordinate map. -/
theorem laplace_realPart_complexCoordinate {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f)
    (p : WentworthCollar.Plane) :
    WentworthCollar.laplace (fun q => (f (WentworthCollar.complexCoordinate q)).re) p =
      (localEuclideanLaplacian f (WentworthCollar.complexCoordinate p)).re := by
  have hr : ContDiff ℝ 2 (Complex.reCLM ∘ f) := Complex.reCLM.contDiff.comp hf
  change WentworthCollar.laplace ((Complex.reCLM ∘ f) ∘ WentworthCollar.complexCoordinate) p = _
  calc
    _ = Laplacian.laplacian (Complex.reCLM ∘ f) (WentworthCollar.complexCoordinate p) :=
      WentworthCollar.laplace_complexCoordinate hr p
    _ = Complex.reCLM (Laplacian.laplacian f (WentworthCollar.complexCoordinate p)) :=
      hf.contDiffAt.laplacian_CLM_comp_left (l := Complex.reCLM)
    _ = _ := congrArg Complex.re
      (localEuclideanLaplacian_eq_mathlib f (WentworthCollar.complexCoordinate p)).symm


/-- In particular a genuine zero of the original scalar Laplacian supplies
exactly the pointwise Cartesian equation used by the disk/collar Green theory. -/
theorem laplace_realPart_complexCoordinate_eq_zero {f : ℂ → ℂ}
    (hf : ContDiff ℝ 2 f) (p : WentworthCollar.Plane)
    (hzero : localEuclideanLaplacian f (WentworthCollar.complexCoordinate p) = 0) :
    WentworthCollar.laplace (fun q => (f (WentworthCollar.complexCoordinate q)).re) p = 0 := by
  rw [laplace_realPart_complexCoordinate hf, hzero, Complex.zero_re]

end ArithCoh.Archimedean
end
