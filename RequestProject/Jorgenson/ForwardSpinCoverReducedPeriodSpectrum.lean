module

public import RequestProject.Jorgenson.ForwardSpinCoverOriginalDirichlet
public import RequestProject.Jorgenson.ForwardEllipticRawScalarDeterminantEta
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# ORIGINAL x/y/diagonal two-sheeted cover: primitive periods and raw spectrum

This is not a choice of eta arguments made to fit a target constant.
The three spatial index-two sublattices of Z + tau Z have ORIGINAL
primitive vectors and Euclidean lengths:

  x:       (2,tau)       = 2*(1,tau/2);
  y:       (1,2*tau)     =   (1,2*tau);
  diagonal:(2,1+tau)    = 2*(1,(1+tau)/2).

Reduced complex moduli respectively tau/2, 2*tau, (1+tau)/2,
with imaginary parts b/2, 2*b, b/2.

When all periods are divided by their initial real length L, the
raw positive scalar eigenvalues multiply by 1/L^2. Consequently
the ORIGINAL cover Fourier spectrum, previously constructed
independently from the differential expression, equals

    lambda_cover(r,n) = lambda_raw(reduced_tau;r,n)/L^2,

where L^2=4,1,4 for x,y,diagonal. This source proves that equality
for EVERY original signed integer Fourier frequency (not merely
the zero mode), and confirms physical covering area = 2*b.

NO Lean/Lake compilation, tests, CI or new branch.
Uncompiled source-level original-object producer.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus

/-- Real part of the cover modulus in its ACTUAL primitive basis. -/
def originalCoverReducedA (c : SpinDoubleCoverKind) (a : ℝ) : ℝ :=
  match c with
  | .x => a / 2
  | .y => 2 * a
  | .diagonal => (a + 1) / 2

/-- Imaginary part of the cover modulus in its ACTUAL primitive basis. -/
def originalCoverReducedB (c : SpinDoubleCoverKind) (b : ℝ) : ℝ :=
  match c with
  | .x => b / 2
  | .y => 2 * b
  | .diagonal => b / 2

/-- Square of the REAL initial primitive period (2,1,2). -/
def originalCoverLengthSquare : SpinDoubleCoverKind → ℝ
  | .x => 4
  | .y => 1
  | .diagonal => 4

theorem originalCoverReducedB_pos
    (c : SpinDoubleCoverKind) (b : ℝ) (hb : 0 < b) :
    0 < originalCoverReducedB c b := by
  cases c <;> simp only [originalCoverReducedB] <;> positivity

theorem originalCoverLengthSquare_pos
    (c : SpinDoubleCoverKind) :
    0 < originalCoverLengthSquare c := by
  cases c <;> norm_num [originalCoverLengthSquare]

/-- Literal complex periods, agreeing with the OLD cover modulus
definitions built from the actual index-two sublattices. -/
theorem originalCoverReducedTau_eq_original
    (c : SpinDoubleCoverKind) (a b : ℝ) :
    originalEllipticTau (originalCoverReducedA c a)
      (originalCoverReducedB c b) =
        match c with
        | .x => xSpinCoverModulus (originalEllipticTau a b)
        | .y => ySpinCoverModulus (originalEllipticTau a b)
        | .diagonal => diagonalSpinCoverModulus (originalEllipticTau a b) := by
  cases c <;>
    simp only [originalCoverReducedA,originalCoverReducedB,
      xSpinCoverModulus,ySpinCoverModulus,diagonalSpinCoverModulus,
      originalEllipticTau]
  all_goals push_cast <;> ring

/-- Every covering has exactly twice the original Euclidean area:
the apparent reduced-modulus b/2 must be multiplied by L^2=4. -/
theorem originalCover_actualArea_eq_two
    (c : SpinDoubleCoverKind) (b : ℝ) :
    originalCoverLengthSquare c * originalCoverReducedB c b =
      2*b := by
  cases c <;> simp [originalCoverLengthSquare,
    originalCoverReducedB] <;> ring

/-- Pointwise comparison of ACTUAL original-cover Fourier eigenvalues
with those of the REAL reduced-modulus scalar operator. This is the
crucial metric factor that is absent from a modulus-only comparison. -/
theorem originalCoverEigenvalue_eq_reducedRaw_div
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (r n : ℤ) :
    spinDoubleCoverEigenvalue c a b r n =
      flatTorusEigenvalue (originalCoverReducedA c a)
        (originalCoverReducedB c b) (r : ℝ) (n : ℝ) /
          originalCoverLengthSquare c := by
  have hb0 : b ≠ 0 := hb.ne'
  cases c <;>
    simp only [spinDoubleCoverEigenvalue,
      xSpinCoverEigenvalue,ySpinCoverEigenvalue,
      diagonalSpinCoverEigenvalue,
      originalCoverReducedA,originalCoverReducedB,
      originalCoverLengthSquare,flatTorusEigenvalue]
  all_goals field_simp [hb0,Real.pi_ne_zero] <;> ring

/-- In the original zero-mode-inclusive Fourier carrier, the
old cover eigenvalue producer is exactly the reduced scalar
eigenvalue divided by its ACTUAL primitive-length square. -/
theorem originalCoverIndexEigenvalue_eq_reducedRaw_div
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : ℤ × ℤ) :
    spinDoubleCoverIndexEigenvalue c a b p =
      flatTorusEigenvalue (originalCoverReducedA c a)
        (originalCoverReducedB c b) (p.1 : ℝ) (p.2 : ℝ) /
          originalCoverLengthSquare c := by
  rcases p with ⟨r,n⟩
  exact originalCoverEigenvalue_eq_reducedRaw_div c a b hb r n

end ArithCoh.Jorgenson.ForwardElliptic
