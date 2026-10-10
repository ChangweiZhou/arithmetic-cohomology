module

public import RequestProject.Archimedean.WentworthInfiniteFourierDomain
public import Mathlib.Analysis.Complex.Trigonometric

set_option autoImplicit false

/-!
# Exact finite exterior-disk benchmark for the infinite Fourier domain

On the exterior disk the outward Dirichlet-to-Neumann matrix is
P = diag(omega), where every positive Fourier frequency omega_i is positive.
The *already merged* finite mixed-mode harmonic extension becomes
E_t = diag(exp(omega_i*t)), and its differentiated Neumann map becomes
N_t = diag(omega_i*exp(omega_i*t)).

Thus the new infinite graph-domain model is precisely the nonconstant
positive-frequency direct-limit case of the actual finite Galerkin
construction, not an unrelated invented operator. The constant mode
n=0 is handled separately by the infinite domain theorem.

The general compact-surface exterior DtN is not diagonal. No result
here asserts P_R(1) is diag(omega) for a general Riemann surface.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthFourierDomain

open ArithCoh.Archimedean.WentworthHarmonic

variable {ι : Type*} [Fintype ι]

/-- Positive diagonal exterior DtN satisfies the Green quadratic
inequality directly; no hypothetical Green positivity input is supplied. -/
theorem positive_fourier_diagonal_green
    (omega : ι → ℝ) (hω : ∀ i, 0 ≤ omega i) :
    GreenPositive (fun f => (finiteFourierDiagonal omega) f) := by
  intro f
  change 0 ≤ Finset.univ.sum (fun i : ι => f i * (omega i * f i))
  apply Finset.sum_nonneg
  intro i hi
  have hh : 0 ≤ omega i * (f i)^2 :=
    mul_nonneg (hω i) (sq_nonneg _)
  convert hh using 1 <;> ring

/-- If P=diag(omega), the *actual constructed finite Galerkin extension*
coincides with multiplication by exp(omega*t), not only up to a norm bound. -/
theorem finite_exterior_disk_extension_eq_exp
    (omega : ι → ℝ) (hω : ∀ i, omega i ≠ 0)
    (t : ℝ) (f : ι → ℝ) (i : ι) :
    (finiteHarmonicExtensionLinear omega (finiteFourierDiagonal omega) t f) i =
      Real.exp (omega i * t) * f i := by
  change Real.cosh (omega i * t) * f i +
      Real.sinh (omega i * t) * ((omega i * f i) / omega i) =
      Real.exp (omega i * t) * f i
  have hcancel : (omega i * f i) / omega i = f i := by
    field_simp [hω i]
  rw [hcancel, ← add_mul, Real.cosh_add_sinh]

/-- Its constructed radial derivative is omega times the same continuation. -/
theorem finite_exterior_disk_neumann_eq_exp
    (omega : ι → ℝ)
    (t : ℝ) (f : ι → ℝ) (i : ι) :
    (finiteHarmonicNeumannLinear omega (finiteFourierDiagonal omega) t f) i =
      omega i * Real.exp (omega i * t) * f i := by
  change omega i * Real.sinh (omega i * t) * f i +
      Real.cosh (omega i * t) * (omega i * f i) =
      omega i * Real.exp (omega i * t) * f i
  rw [← Real.cosh_add_sinh]
  ring

/-- Consequently the inner Neumann operator of the model exterior disk
is again diag(omega). This uses the *actual* inverse produced on main,
not the final identity of Proposition 3.5 as an assumption. -/
theorem finite_exterior_disk_inner_neumann_eq_diag
    (omega : ι → ℝ) (hω : ∀ i, 0 < omega i)
    (t : ℝ) (ht : 0 ≤ t) :
    finiteHarmonicInteriorNeumannLinear omega
        (fun i => (hω i).ne')
        (finiteFourierDiagonal omega)
        (positive_fourier_diagonal_green omega (fun i => (hω i).le))
        t ht =
      finiteFourierDiagonal omega := by
  let P := finiteFourierDiagonal omega
  let hωne : ∀ i, omega i ≠ 0 := fun i => (hω i).ne'
  let hGreen : GreenPositive (fun f => P f) :=
    positive_fourier_diagonal_green omega (fun i => (hω i).le)
  let E := finiteHarmonicExtensionEquiv omega hωne P hGreen t ht
  apply LinearMap.ext
  intro g
  funext i
  have hE : (finiteHarmonicExtensionLinear omega P t) (E.symm g) = g :=
    E.apply_symm_apply g
  have hN :
      (finiteHarmonicNeumannLinear omega P t (E.symm g)) i =
        omega i * (finiteHarmonicExtensionLinear omega P t (E.symm g)) i := by
    rw [finite_exterior_disk_neumann_eq_exp]
    rw [finite_exterior_disk_extension_eq_exp omega hωne]
    ring
  change (finiteHarmonicNeumannLinear omega P t (E.symm g)) i = omega i * g i
  rw [hN, congrFun hE i]

end ArithCoh.Archimedean.WentworthFourierDomain

end
