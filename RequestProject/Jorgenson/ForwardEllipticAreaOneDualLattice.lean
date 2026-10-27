module

public import RequestProject.Jorgenson.ForwardEllipticOriginalSpectrumQuadratic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Genuine area-one elliptic period lattice is isometric to its DUAL

This is the missing geometric reason that the arbitrary-τ 2-dimensional
Epstein theta function has a self-reciprocal functional equation.

Fix τ=a+i*b, b>0. Scale the original lattice by 1/sqrt(b):
  e1 = (1/sqrt(b),0)
  e2 = (a/sqrt(b),sqrt(b)).
Its Euclidean dual has basis
  f1 = (sqrt(b), -a/sqrt(b))
  f2 = (0, 1/sqrt(b)).
Those are not arbitrarily chosen orthogonal-model data: they satisfy
e_i dot f_j = delta_ij.

For J(x,y)=(-y,x), we have J e1=f2 and J e2=-f1. Hence
the actual dual lattice is J(Λ), with a unimodular integer basis
change (m,n)->(-n,m). Since J is an isometry, the original
area-one Gaussian theta sum is equal to its Fourier-dual lattice sum.

This is the original-object geometric ingredient in the general-τ
Poisson/Mellin functional equation, not a use of the square-special
Gaussian factorization or an assumed self-duality field.

We derive actual basis, pairing and norm identities. Applying the
general 2D Poisson summation theorem to these bases is the distinct
analytic continuation producer. No Lean compilation/CI.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

def realDot (p q : ℝ × ℝ) : ℝ := p.1 * q.1 + p.2 * q.2

def rotateQuarterTurn (p : ℝ × ℝ) : ℝ × ℝ := (-p.2,p.1)

def ellipticAreaOneBasis1 (b : ℝ) : ℝ × ℝ :=
  (1 / Real.sqrt b,0)

def ellipticAreaOneBasis2 (a b : ℝ) : ℝ × ℝ :=
  (a / Real.sqrt b,Real.sqrt b)

def ellipticDualBasis1 (a b : ℝ) : ℝ × ℝ :=
  (Real.sqrt b,-a / Real.sqrt b)

def ellipticDualBasis2 (b : ℝ) : ℝ × ℝ :=
  (0,1 / Real.sqrt b)

theorem rotateQuarterTurn_norm_sq (p : ℝ × ℝ) :
    realDot (rotateQuarterTurn p) (rotateQuarterTurn p) =
      realDot p p := by
  simp [realDot, rotateQuarterTurn]
  ring

theorem ellipticAreaOneBasis_det (a b : ℝ) (hb : 0 < b) :
    (ellipticAreaOneBasis1 b).1 * (ellipticAreaOneBasis2 a b).2 -
    (ellipticAreaOneBasis1 b).2 * (ellipticAreaOneBasis2 a b).1 = 1 := by
  unfold ellipticAreaOneBasis1 ellipticAreaOneBasis2
  have hs : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  field_simp [hs]
  try ring

/-- Exact Kronecker-delta dual pairing of the original normalized
elliptic lattice and its independently constructed dual. -/
theorem ellipticDualBasis_pairings (a b : ℝ) (hb : 0 < b) :
    realDot (ellipticAreaOneBasis1 b) (ellipticDualBasis1 a b) = 1 ∧
    realDot (ellipticAreaOneBasis1 b) (ellipticDualBasis2 b) = 0 ∧
    realDot (ellipticAreaOneBasis2 a b) (ellipticDualBasis1 a b) = 0 ∧
    realDot (ellipticAreaOneBasis2 a b) (ellipticDualBasis2 b) = 1 := by
  have hs : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hsq := Real.sq_sqrt hb.le
  unfold realDot ellipticAreaOneBasis1 ellipticAreaOneBasis2
    ellipticDualBasis1 ellipticDualBasis2
  constructor
  · field_simp [hs]
    try ring
  constructor
  · ring
  constructor
  · field_simp [hs]
    try ring
  · field_simp [hs]
    try ring

theorem ellipticDualBasis2_eq_rotated (b : ℝ) :
    ellipticDualBasis2 b = rotateQuarterTurn (ellipticAreaOneBasis1 b) := by
  ext <;> simp [ellipticDualBasis2, rotateQuarterTurn, ellipticAreaOneBasis1]

theorem ellipticDualBasis1_eq_neg_rotated (a b : ℝ) :
    ellipticDualBasis1 a b =
      -(rotateQuarterTurn (ellipticAreaOneBasis2 a b)) := by
  ext <;> simp [ellipticDualBasis1, ellipticAreaOneBasis2,
    rotateQuarterTurn, neg_div]

def originalAreaOneLatticeVector (a b : ℝ) (m n : ℤ) : ℝ × ℝ :=
  ((m : ℝ) * (ellipticAreaOneBasis1 b).1 +
    (n : ℝ) * (ellipticAreaOneBasis2 a b).1,
   (m : ℝ) * (ellipticAreaOneBasis1 b).2 +
    (n : ℝ) * (ellipticAreaOneBasis2 a b).2)

def originalDualLatticeVector (a b : ℝ) (m n : ℤ) : ℝ × ℝ :=
  ((m : ℝ) * (ellipticDualBasis1 a b).1 +
    (n : ℝ) * (ellipticDualBasis2 b).1,
   (m : ℝ) * (ellipticDualBasis1 a b).2 +
    (n : ℝ) * (ellipticDualBasis2 b).2)

/-- ACTUAL dual lattice (not a free isometry) is the 90-degree
rotation of the original area-one lattice, with integer indices
(-n,m). This is the key arbitrary-τ theta self-duality. -/
theorem originalDualLattice_eq_rotated
    (a b : ℝ) (m n : ℤ) :
    originalDualLatticeVector a b m n =
      rotateQuarterTurn (originalAreaOneLatticeVector a b n (-m)) := by
  ext <;> simp [originalAreaOneLatticeVector,
    originalDualLatticeVector, ellipticAreaOneBasis1,
    ellipticAreaOneBasis2, ellipticDualBasis1,
    ellipticDualBasis2, rotateQuarterTurn]
  <;> ring

/-- The original Euclidean norms agree at the corresponding integer
frequencies, so their Gaussian summands are literally identical. -/
theorem originalDualGaussianQuadratic_eq_original
    (a b : ℝ) (m n : ℤ) :
    realDot (originalDualLatticeVector a b m n)
      (originalDualLatticeVector a b m n) =
      realDot (originalAreaOneLatticeVector a b n (-m))
        (originalAreaOneLatticeVector a b n (-m)) := by
  rw [originalDualLattice_eq_rotated]
  exact rotateQuarterTurn_norm_sq _

end ArithCoh.Jorgenson.ForwardFlatTorus
