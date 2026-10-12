module

public import RequestProject.Archimedean.WentworthCartesianHarmonic
public import RequestProject.Archimedean.WentworthCircleDiskModes

set_option autoImplicit false

/-! Genuine Cartesian harmonic real components of every signed complex disk mode. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle

/-- Any real-linear scalar component, in particular the real and imaginary parts. -/
def diskModePart (L : ℂ →L[ℝ] ℝ) (n : ℤ) (ε : ℝ) : Plane → ℝ :=
  (L ∘ diskMode n ε) ∘ complexCoordinate

/-- The actual disk polynomials have Cartesian C² components and satisfy the original PDE. -/
theorem diskModePart_harmonic (L : ℂ →L[ℝ] ℝ) (n : ℤ) (ε : ℝ) :
    ContDiff ℝ 2 (diskModePart L n ε) ∧ ∀ p, laplace (diskModePart L n ε) p = 0 :=
  harmonic_complexCoordinate (fun z => (diskMode_harmonic n ε z).comp_CLM L)

theorem diskModePart_contDiff (L : ℂ →L[ℝ] ℝ) (n : ℤ) (ε : ℝ) :
    ContDiff ℝ 2 (diskModePart L n ε) := (diskModePart_harmonic L n ε).1

theorem diskModePart_laplace (L : ℂ →L[ℝ] ℝ) (n : ℤ) (ε : ℝ) (p : Plane) :
    laplace (diskModePart L n ε) p = 0 := (diskModePart_harmonic L n ε).2 p

end ArithCoh.Archimedean.WentworthCollar
end
