module

public import RequestProject.Jorgenson.ForwardSquareSpectrumIndexCore
public import RequestProject.Jorgenson.ForwardFlatTorusFourierBasis
public import RequestProject.Jorgenson.ForwardFlatTorusTrigPolynomial
public import Mathlib.Tactic.FinCases

/-!
# Actual quotient differential values on the finite trigonometric core

UNCOMPILED CANDIDATE. The operator value is defined by real derivatives
of the quotient pullback at chosen representatives. The finite-polynomial
formula is then proved, so its value is continuous and independent of the
representative choice on this test domain. No closed spectral operator is
postulated or defined by a list of eigenvalues here.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

def flatTorusRealLift (z : UnitAddTorus (Fin 2)) (i : Fin 2) : ℝ :=
  Quotient.out (z i)

theorem flatTorusRealLift_spec (z : UnitAddTorus (Fin 2)) (i : Fin 2) :
    (flatTorusRealLift z i : UnitAddCircle) = z i :=
  Quotient.out_eq (z i)

theorem flatTorusPullback_realLift (f : UnitAddTorus (Fin 2) → ℂ)
    (z : UnitAddTorus (Fin 2)) :
    flatTorusPullback f (flatTorusRealLift z 0) (flatTorusRealLift z 1) = f z := by
  unfold flatTorusPullback
  congr 1
  funext i
  fin_cases i <;> simp [flatTorusRealLift_spec]

/-- Literal partial-derivative value, defined before its finite Fourier formula. -/
def flatTorusDifferentialValue (a b : ℝ) (f : UnitAddTorus (Fin 2) → ℂ)
    (z : UnitAddTorus (Fin 2)) : ℂ :=
  flatTorusLaplacian a b (flatTorusPullback f)
    (flatTorusRealLift z 0) (flatTorusRealLift z 1)

def flatTorusPolynomial (s : Finset FlatTorusFrequency)
    (c : FlatTorusFrequency → ℂ) : C(UnitAddTorus (Fin 2), ℂ) :=
  ∑ k ∈ s, c k • UnitAddTorus.mFourier k

theorem flatTorusPolynomial_pullback (s : Finset FlatTorusFrequency)
    (c : FlatTorusFrequency → ℂ) (x y : ℝ) :
    flatTorusPullback (flatTorusPolynomial s c) x y =
      flatPlanePolynomial s (fun k => (k 0 : ℝ)) (fun k => (k 1 : ℝ)) c x y := by
  simp only [flatTorusPullback, flatTorusPolynomial, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul, flatPlanePolynomial]
  apply Finset.sum_congr rfl
  intro k _
  change c k * flatTorusPullback (UnitAddTorus.mFourier k) x y =
    c k * flatPlaneWave (k 0) (k 1) x y
  rw [flatTorusFourier_pullback]

/-- The output of the actual quotient differential expression is the
polynomial with the computed coefficients, at every point. -/
theorem flatTorusDifferentialValue_polynomial (a b : ℝ)
    (s : Finset FlatTorusFrequency) (c : FlatTorusFrequency → ℂ)
    (z : UnitAddTorus (Fin 2)) :
    flatTorusDifferentialValue a b (flatTorusPolynomial s c) z =
      flatTorusPolynomial s (fun k =>
        c k * (flatTorusEigenvalue a b (k 0) (k 1) : ℂ)) z := by
  have h : flatTorusPullback (flatTorusPolynomial s c) =
      flatPlanePolynomial s (fun k => (k 0 : ℝ)) (fun k => (k 1 : ℝ)) c :=
    funext fun x => funext fun y => flatTorusPolynomial_pullback s c x y
  unfold flatTorusDifferentialValue
  rw [h, flatTorusLaplacian_polynomial]
  rw [← flatTorusPolynomial_pullback, flatTorusPullback_realLift]

/-- A continuous representative of the literal differentiated polynomial.
Continuity follows from the proved formula, not an assumed regularity field. -/
def flatTorusDifferentialPolynomial (a b : ℝ) (s : Finset FlatTorusFrequency)
    (c : FlatTorusFrequency → ℂ) : C(UnitAddTorus (Fin 2), ℂ) where
  toFun := flatTorusDifferentialValue a b (flatTorusPolynomial s c)
  continuous_toFun := by
    have h : flatTorusDifferentialValue a b (flatTorusPolynomial s c) =
        (flatTorusPolynomial s (fun k =>
          c k * (flatTorusEigenvalue a b (k 0) (k 1) : ℂ)) :
            UnitAddTorus (Fin 2) → ℂ) :=
      funext (flatTorusDifferentialValue_polynomial a b s c)
    rw [h]
    exact (flatTorusPolynomial s _).continuous

theorem flatTorusDifferentialPolynomial_eq (a b : ℝ) (s : Finset FlatTorusFrequency)
    (c : FlatTorusFrequency → ℂ) :
    flatTorusDifferentialPolynomial a b s c =
      flatTorusPolynomial s (fun k =>
        c k * (flatTorusEigenvalue a b (k 0) (k 1) : ℂ)) := by
  ext z
  exact flatTorusDifferentialValue_polynomial a b s c z

end ArithCoh.Jorgenson.ForwardFlatTorus
