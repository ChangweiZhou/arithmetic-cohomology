module

public import RequestProject.Theta.Analytic.ThetaParseval
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The eigenbasis of the flat Laplacian on `C/⟨1, τ⟩` (roadmap row E06, milestone M20a)

Faltings p. 417: the functions
`φ_{n,m}(x + iy) = exp(2πi m (x - y·a/b) + 2πi n y/b)` (`τ = a + ib`)
are an orthonormal basis of `L²(X)`, `X = C/⟨1, τ⟩` with `dx dy/b`, and eigenfunctions of
`Δ = -(b/2π)(∂_x² + ∂_y²)` with eigenvalues `λ_{n,m} = (2π/b)|n - mτ|²`.

**AUDIT** (roadmap rev 4): p. 417 prints `2πiny` in the exponent; periodicity under `z ↦ z + τ`
(`faltingsEllipticEigenfunction_add_tau`) and the p. 418 expansion need `2πiny/b`, which is what
we use.

Main results:
* `faltingsEllipticEigenfunction_add_one`, `faltingsEllipticEigenfunction_add_tau`: `φ_{n,m}` is
  a function on `X`;
* `faltingsEllipticEigenfunction_laplacian`: `Δ φ_{n,m} = λ_{n,m} φ_{n,m}` (pointwise, with real
  partial derivatives);
* `faltingsEllipticTorusCoord`: the coordinates `x + iy ↦ (x - ya/b, y/b) ∈ (ℝ/ℤ)²`, which send
  `s + tτ` to `(s, t)` and are `⟨1, τ⟩`-periodic, and
  `faltingsEllipticEigenfunction_eq_mFourier`: `φ_{n,m} = e_{(m,n)} ∘ coordinates`;
* `faltingsEllipticEigenBasis`: the Hilbert basis of `L²((ℝ/ℤ)²)` (Haar probability measure, the
  image of `dx dy/b`) whose `(n, m)` element is `φ_{n,m}` in these coordinates
  (`faltingsEllipticEigenBasis_apply`).
  The identification of `dx dy / b` on a fundamental parallelogram with the Haar measure is
  `ModularEigenMeasure.lean`.
-/

@[expose] public noncomputable section

open Complex MeasureTheory UnitAddTorus
open scoped Real

namespace ArithCoh.Faltings.Elliptic

/-- `φ_{n,m}(x + iy) = exp(2πi m (x - y a/b) + 2πi n y/b)`, `τ = a + ib`. -/
def faltingsEllipticEigenfunction (τ : ℂ) (n m : ℤ) (z : ℂ) : ℂ :=
  cexp (2 * π * I * ((m : ℂ) * ((z.re - z.im * τ.re / τ.im : ℝ) : ℂ) +
    (n : ℂ) * ((z.im / τ.im : ℝ) : ℂ)))

/-- `λ_{n,m} = (2π/b)|n - mτ|²`. -/
def faltingsEllipticEigenvalue (τ : ℂ) (n m : ℤ) : ℝ :=
  2 * π / τ.im * ‖(n : ℂ) - (m : ℂ) * τ‖ ^ 2

/-- The coordinates `x + iy ↦ (x - ya/b, y/b)` on `X = C/⟨1, τ⟩`, valued in `(ℝ/ℤ)²`. -/
def faltingsEllipticTorusCoord (τ : ℂ) (z : ℂ) : UnitAddTorus (Fin 2) :=
  ![((z.re - z.im * τ.re / τ.im : ℝ) : UnitAddCircle), ((z.im / τ.im : ℝ) : UnitAddCircle)]

theorem faltingsEllipticTorusCoord_real_add {τ : ℂ} (hτ : τ.im ≠ 0) (s t : ℝ) :
    faltingsEllipticTorusCoord τ ((s : ℂ) + (t : ℂ) * τ) =
      ![(s : UnitAddCircle), (t : UnitAddCircle)] := by
  unfold faltingsEllipticTorusCoord
  congr 2
  · simp only [add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero, add_im, mul_im,
      zero_add]
    field_simp
    ring
  · congr 2
    simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, zero_add, add_zero]
    field_simp

theorem faltingsEllipticTorusCoord_add_one (τ z : ℂ) :
    faltingsEllipticTorusCoord τ (z + 1) = faltingsEllipticTorusCoord τ z := by
  unfold faltingsEllipticTorusCoord
  have h : ((z + 1).re - (z + 1).im * τ.re / τ.im : ℝ) = (z.re - z.im * τ.re / τ.im) + 1 := by
    simp; ring
  rw [h, show (z + 1).im = z.im by simp, AddCircle.coe_add_period]

theorem faltingsEllipticTorusCoord_add_tau {τ : ℂ} (hτ : τ.im ≠ 0) (z : ℂ) :
    faltingsEllipticTorusCoord τ (z + τ) = faltingsEllipticTorusCoord τ z := by
  unfold faltingsEllipticTorusCoord
  have h1 : ((z + τ).re - (z + τ).im * τ.re / τ.im : ℝ) = z.re - z.im * τ.re / τ.im := by
    simp only [add_re, add_im]; field_simp; ring
  have h2 : ((z + τ).im / τ.im : ℝ) = z.im / τ.im + 1 := by
    simp only [add_im]; field_simp
  rw [h1, h2, AddCircle.coe_add_period]

/-- `φ_{n,m} = e_{(m,n)} ∘ (coordinates)`. -/
theorem faltingsEllipticEigenfunction_eq_mFourier (τ : ℂ) (n m : ℤ) (z : ℂ) :
    faltingsEllipticEigenfunction τ n m z = mFourier ![m, n] (faltingsEllipticTorusCoord τ z) := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, faltingsEllipticTorusCoord,
    Matrix.cons_val_zero, Matrix.cons_val_one, fourier_coe_apply,
    faltingsEllipticEigenfunction]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem faltingsEllipticEigenfunction_add_one (τ : ℂ) (n m : ℤ) (z : ℂ) :
    faltingsEllipticEigenfunction τ n m (z + 1) = faltingsEllipticEigenfunction τ n m z := by
  rw [faltingsEllipticEigenfunction_eq_mFourier, faltingsEllipticEigenfunction_eq_mFourier,
    faltingsEllipticTorusCoord_add_one]

/-- Periodicity under `z ↦ z + τ` (this is where `y/b`, not `y`, is needed). -/
theorem faltingsEllipticEigenfunction_add_tau {τ : ℂ} (hτ : τ.im ≠ 0) (n m : ℤ) (z : ℂ) :
    faltingsEllipticEigenfunction τ n m (z + τ) = faltingsEllipticEigenfunction τ n m z := by
  rw [faltingsEllipticEigenfunction_eq_mFourier, faltingsEllipticEigenfunction_eq_mFourier,
    faltingsEllipticTorusCoord_add_tau hτ]

/-- In the coordinates `s + tτ`, `φ_{n,m}(s + tτ) = e^{2πi(ms + nt)}`. -/
theorem faltingsEllipticEigenfunction_real_add {τ : ℂ} (hτ : τ.im ≠ 0) (n m : ℤ) (s t : ℝ) :
    faltingsEllipticEigenfunction τ n m ((s : ℂ) + (t : ℂ) * τ) =
      cexp (2 * π * I * ((m : ℂ) * s + (n : ℂ) * t)) := by
  rw [faltingsEllipticEigenfunction_eq_mFourier, faltingsEllipticTorusCoord_real_add hτ]
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, fourier_coe_apply]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ### The Laplacian -/

theorem faltingsElliptic_hasDerivAt_cexp_affine (c d : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (c * t + d)) (c * cexp (c * x + d)) x := by
  have h := (((hasDerivAt_id x).ofReal_comp.const_mul c).add_const d).cexp
  simpa [mul_comm] using h

theorem faltingsElliptic_deriv2_cexp_affine (c d : ℂ) (x : ℝ) :
    deriv (fun x' : ℝ => deriv (fun t : ℝ => cexp (c * t + d)) x') x =
      c ^ 2 * cexp (c * x + d) := by
  have h1 : deriv (fun t : ℝ => cexp (c * t + d)) = fun t : ℝ => c * cexp (c * t + d) := by
    funext t; exact (faltingsElliptic_hasDerivAt_cexp_affine c d t).deriv
  rw [h1, ((faltingsElliptic_hasDerivAt_cexp_affine c d x).const_mul c).deriv]
  ring

/-- The eigenvalue equation `-(b/2π)(∂_x² + ∂_y²) φ_{n,m} = λ_{n,m} φ_{n,m}` at `x + iy`. -/
theorem faltingsEllipticEigenfunction_laplacian {τ : ℂ} (hτ : τ.im ≠ 0) (n m : ℤ) (x y : ℝ) :
    -((τ.im : ℂ) / (2 * π)) *
        (deriv (fun x' : ℝ => deriv (fun x'' : ℝ =>
            faltingsEllipticEigenfunction τ n m ((x'' : ℂ) + (y : ℂ) * I)) x') x +
          deriv (fun y' : ℝ => deriv (fun y'' : ℝ =>
            faltingsEllipticEigenfunction τ n m ((x : ℂ) + (y'' : ℂ) * I)) y') y) =
      (faltingsEllipticEigenvalue τ n m : ℂ) *
        faltingsEllipticEigenfunction τ n m ((x : ℂ) + (y : ℂ) * I) := by
  set α : ℂ := 2 * π * I * m
  set β : ℂ := 2 * π * I * ((n : ℂ) - m * τ.re) / τ.im
  have hφ : ∀ x y : ℝ, faltingsEllipticEigenfunction τ n m ((x : ℂ) + (y : ℂ) * I) =
      cexp (α * x + β * y) := by
    intro x y
    unfold faltingsEllipticEigenfunction
    congr 1
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    have hb : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hτ
    simp only [α, β]
    push_cast
    field_simp
    ring
  have hx : (fun x'' : ℝ => faltingsEllipticEigenfunction τ n m ((x'' : ℂ) + (y : ℂ) * I)) =
      fun t : ℝ => cexp (α * t + β * y) := by funext t; exact hφ t y
  have hy : (fun y'' : ℝ => faltingsEllipticEigenfunction τ n m ((x : ℂ) + (y'' : ℂ) * I)) =
      fun t : ℝ => cexp (β * t + α * x) := by funext t; rw [hφ x t, add_comm]
  rw [hx, hy, faltingsElliptic_deriv2_cexp_affine, faltingsElliptic_deriv2_cexp_affine, hφ,
    add_comm (β * y : ℂ) (α * x)]
  unfold faltingsEllipticEigenvalue
  have hn : ‖(n : ℂ) - (m : ℂ) * τ‖ ^ 2 = ((n : ℝ) - m * τ.re) ^ 2 + (m * τ.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, intCast_re, mul_re, intCast_im, zero_mul, sub_zero, sub_im, mul_im,
      zero_sub]
    ring
  rw [hn]
  have hb : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hτ
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [α, β]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### Completeness: the Hilbert basis -/

/-- The Haar probability measure on `ℝ/ℤ` (as in Mathlib's `AddCircleMulti`). -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The measure of the Hilbert basis below is the product of Haar probability measures. -/
theorem faltingsEllipticTorus_volume_eq :
    (volume : Measure (UnitAddTorus (Fin 2))) =
      Measure.pi fun _ : Fin 2 => (AddCircle.haarAddCircle : Measure UnitAddCircle) := rfl

/-- The index change `(n, m) ↦ (m, n)`, matching `φ_{n,m} = e_{(m,n)}`. -/
def faltingsEllipticEigenIndex : ℤ × ℤ ≃ (Fin 2 → ℤ) where
  toFun p := ![p.2, p.1]
  invFun k := (k 1, k 0)
  left_inv p := by simp
  right_inv k := by ext i; fin_cases i <;> simp

/-- **Completeness**: the `φ_{n,m}`, read in the coordinates `faltingsEllipticTorusCoord`, form
a Hilbert basis of `L²((ℝ/ℤ)²)`. -/
def faltingsEllipticEigenBasis :
    HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))) :=
  HilbertBasis.mk ((orthonormal_mFourier (d := Fin 2)).comp _
      faltingsEllipticEigenIndex.injective) (by
    rw [Set.range_comp, faltingsEllipticEigenIndex.range_eq_univ, Set.image_univ]
    exact (span_mFourierLp_closure_eq_top (by simp)).ge)

theorem faltingsEllipticEigenBasis_coe (n m : ℤ) :
    faltingsEllipticEigenBasis (n, m) = mFourierLp 2 ![m, n] := by
  unfold faltingsEllipticEigenBasis
  rw [HilbertBasis.coe_mk]
  rfl

theorem faltingsEllipticEigenBasis_apply (n m : ℤ) :
    (faltingsEllipticEigenBasis (n, m) : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume]
      fun x => mFourier ![m, n] x := by
  rw [faltingsEllipticEigenBasis_coe]
  exact coeFn_mFourierLp 2 _

/-- The basis element `(n, m)` is `φ_{n,m}`: at the coordinates of `z` it takes the value
`φ_{n,m}(z)`. -/
theorem faltingsEllipticEigenBasis_eq_eigenfunction (τ : ℂ) (n m : ℤ) (z : ℂ) :
    mFourier ![m, n] (faltingsEllipticTorusCoord τ z) = faltingsEllipticEigenfunction τ n m z :=
  (faltingsEllipticEigenfunction_eq_mFourier τ n m z).symm

end ArithCoh.Faltings.Elliptic
