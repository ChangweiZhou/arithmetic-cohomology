module

public import RequestProject.Jorgenson.ForwardFlatTorusFourierModes
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Actual quotient Fourier modes and their flat-coordinate equation

UNCOMPILED CANDIDATE. The functions below live on the quotient torus
`(ℝ / ℤ)²`; their pullbacks are identified with the previously differentiated
plane waves. Mathlib's complete Hilbert basis consists of these exact
functions for probability Haar measure. This is not yet an identification
of a closed geometric Laplace operator or its regularized determinant.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- Pullback of an actual quotient-torus function to its real coordinates. -/
def flatTorusPullback (f : UnitAddTorus (Fin 2) → ℂ) (x y : ℝ) : ℂ :=
  f (fun i => if i = 0 then (x : UnitAddCircle) else (y : UnitAddCircle))

/-- The genuine quotient monomials pull back to the differentiated plane waves. -/
theorem flatTorusFourier_pullback (k : Fin 2 → ℤ) (x y : ℝ) :
    flatTorusPullback (UnitAddTorus.mFourier k) x y =
      flatPlaneWave (k 0) (k 1) x y := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [flatTorusPullback, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
    Fin.prod_univ_two, h10, ↓reduceIte, fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_add]
  unfold flatPlaneWave
  congr 1
  push_cast
  ring

/-- Actual quotient Fourier functions satisfy the literal differential equation. -/
theorem flatTorusFourier_laplacian (a b : ℝ) (k : Fin 2 → ℤ) (x y : ℝ) :
    flatTorusLaplacian a b (flatTorusPullback (UnitAddTorus.mFourier k)) x y =
      (flatTorusEigenvalue a b (k 0) (k 1) : ℂ) *
        flatTorusPullback (UnitAddTorus.mFourier k) x y := by
  have h : flatTorusPullback (UnitAddTorus.mFourier k) =
      flatPlaneWave (k 0) (k 1) := funext fun x => funext fun y =>
    flatTorusFourier_pullback k x y
  rw [h]
  exact flatTorusLaplacian_planeWave a b (k 0) (k 1) x y

/-- A complete Hilbert basis of the actual quotient L² space, with the
coordinate differential equation for the continuous representative of each
basis element. The measure is probability Haar measure. -/
theorem flatTorusFourier_complete_eigenmodes (a b : ℝ) :
    ∃ e : HilbertBasis (Fin 2 → ℤ) ℂ
      (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))),
      ∀ k, e k = UnitAddTorus.mFourierLp 2 k ∧
        ∀ x y : ℝ,
          flatTorusLaplacian a b (flatTorusPullback (UnitAddTorus.mFourier k)) x y =
            (flatTorusEigenvalue a b (k 0) (k 1) : ℂ) *
              flatTorusPullback (UnitAddTorus.mFourier k) x y := by
  refine ⟨UnitAddTorus.mFourierBasis, fun k => ⟨?_, ?_⟩⟩
  · exact congrFun UnitAddTorus.coe_mFourierBasis k
  · exact flatTorusFourier_laplacian a b k

end ArithCoh.Jorgenson.ForwardFlatTorus
