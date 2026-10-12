module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.Omega
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Original round S² scalar mode spectrum for the P¹ base evaluation

The scalar spherical Laplacian on the ROUND UNIT sphere has:
  eigenvalue λ_l = l(l+1), multiplicity 2l+1, l=0,1,2,...

The multiplicity is the actual count of degree-l harmonic homogeneous
polynomials: dim P_l(R³)-dim P_(l-2)(R³)
  = choose(l+2,2)-choose(l,2)=2l+1.

We construct the literal positive-eigenvalue Dirichlet series
  ζ_S²(s) = ∑_(l>=1) (2l+1)/[l(l+1)]^s
and show it converges for real s>1, with the EXACT zero mode excluded.
This is not a free "sphere determinant" field or a guessed a(0)
constant. The analytic continuation and its derivative at zero
are treated in the accompanying spectral-zeta derivation.

Geometric identification of harmonic polynomials with the original
P¹ Laplace eigenspaces, the Arakelov metric scaling and the spin/
Quillen comparison are distinct original-object tasks.
No Lean compilation, branch creation or CI.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardSphere

def homogeneousPolynomialDimension (l : ℕ) : ℕ :=
  Nat.choose (l + 2) 2

def harmonicPolynomialDimension (l : ℕ) : ℕ :=
  homogeneousPolynomialDimension l -
    Nat.choose l 2

/-- Exact dimension accounting for spherical harmonics, valid even
at the exceptional degrees l=0 and l=1. -/
theorem harmonicPolynomialDimension_eq (l : ℕ) :
    harmonicPolynomialDimension l = 2 * l + 1 := by
  unfold harmonicPolynomialDimension homogeneousPolynomialDimension
  rw [Nat.choose_two_right, Nat.choose_two_right]
  omega

def originalSphereScalarEigenvalue (l : ℕ) : ℝ :=
  (l : ℝ) * (l + 1 : ℝ)

def originalSphereScalarMultiplicity (l : ℕ) : ℕ :=
  2 * l + 1

theorem originalSphereScalarMultiplicity_eq_harmonic (l : ℕ) :
    originalSphereScalarMultiplicity l =
      harmonicPolynomialDimension l := by
  rw [harmonicPolynomialDimension_eq]
  rfl

theorem originalSphereScalarEigenvalue_zero :
    originalSphereScalarEigenvalue 0 = 0 := by
  norm_num [originalSphereScalarEigenvalue]

theorem originalSphereScalarEigenvalue_pos (l : ℕ) (hl : 0 < l) :
    0 < originalSphereScalarEigenvalue l := by
  unfold originalSphereScalarEigenvalue
  positivity

/-- The exact zero mode l=0 has multiplicity one. -/
theorem originalSphereScalarZeroMultiplicity :
    originalSphereScalarMultiplicity 0 = 1 := by
  norm_num [originalSphereScalarMultiplicity]

def originalSphereScalarPositiveTerm (s : ℝ) (n : ℕ) : ℝ :=
  (originalSphereScalarMultiplicity (n+1) : ℝ) /
    (originalSphereScalarEigenvalue (n+1)) ^ s

def originalSphereScalarPositiveZeta (s : ℝ) : ℝ :=
  ∑' n : ℕ, originalSphereScalarPositiveTerm s n

/-- The true l(l+1) mode is quadratically increasing and its
multiplicity at most 3*l for l>=1. -/
theorem originalSphereScalarPositiveTerm_bound
    (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    originalSphereScalarPositiveTerm s n ≤
      3 / ((n : ℝ) + 1) ^ (2 * s - 1) := by
  let l : ℝ := (n : ℝ) + 1
  have hl : 1 ≤ l := by dsimp [l]; positivity
  have hlpos : 0 < l := lt_of_lt_of_le zero_lt_one hl
  have hmult : (2 * (n + 1) + 1 : ℕ) ≤
      3 * (n + 1) := by omega
  have hmultR : (2 * (n + 1) + 1 : ℝ) ≤ 3 * l := by
    exact_mod_cast hmult
  have hquad : l ^ 2 ≤ l * (l + 1) := by nlinarith
  have hpow : (l ^ 2) ^ s ≤ (l * (l + 1)) ^ s :=
    Real.rpow_le_rpow (sq_nonneg l) hquad hs
  have hden : 0 < (l ^ 2) ^ s :=
    Real.rpow_pos_of_pos (sq_pos_of_pos hlpos) _
  have hpoweq : l ^ (2 * s) = (l ^ 2) ^ s := by
    rw [← Real.rpow_natCast l 2, Real.rpow_mul hlpos.le]
  unfold originalSphereScalarPositiveTerm
    originalSphereScalarMultiplicity originalSphereScalarEigenvalue
  dsimp [l] at *
  rw [← hpoweq] at hden hpow
  have hsum : (2 * (n + 1) + 1 : ℝ) /
        ((n + 1 : ℝ) * ((n + 1 : ℝ) + 1)) ^ s ≤
      3 * l / l ^ (2 * s) := by
    exact (div_le_div_of_nonneg_right hmultR
      (Real.rpow_nonneg (by positivity) _)).trans
      (div_le_div_of_nonneg_left (by positivity)
        hden hpow)
  calc
    _ ≤ 3 * l / l ^ (2 * s) := hsum
    _ = 3 / l ^ (2 * s - 1) := by
      rw [show 2 * s = (2 * s - 1) + 1 by ring,
        Real.rpow_add hlpos]
      rw [Real.rpow_one]
      field_simp [hlpos.ne']
    _ = _ := by rfl

theorem originalSphereScalarPositiveZeta_summable
    (s : ℝ) (hs : 1 < s) :
    Summable (originalSphereScalarPositiveTerm s) := by
  have hexp : 1 < 2 * s - 1 := by linarith
  have hP : Summable (fun n : ℕ =>
      3 / ((n : ℝ) + 1) ^ (2 * s - 1)) := by
    exact ((Real.summable_one_div_nat_add_rpow 1 (2*s-1)).mpr
      hexp).mul_left 3 |>.congr (by
        intro n
        simp [div_eq_mul_inv])
  apply Summable.of_nonneg_of_le
    (fun n => by unfold originalSphereScalarPositiveTerm; positivity)
    (fun n => originalSphereScalarPositiveTerm_bound s hs.le n) hP

end ArithCoh.Jorgenson.ForwardSphere
