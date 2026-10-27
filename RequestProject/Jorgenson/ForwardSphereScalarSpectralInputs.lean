module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.PSeries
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
  have h1 : Nat.choose (l + 2) 2 = Nat.choose (l + 1) 1 + Nat.choose (l + 1) 2 :=
    Nat.choose_succ_succ (l + 1) 1
  have h2 : Nat.choose (l + 1) 2 = Nat.choose l 1 + Nat.choose l 2 :=
    Nat.choose_succ_succ l 1
  rw [h1, h2, Nat.choose_one_right, Nat.choose_one_right]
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
  unfold originalSphereScalarPositiveTerm
    originalSphereScalarMultiplicity originalSphereScalarEigenvalue
  push_cast
  have hlpos : 0 < (n : ℝ) + 1 := by positivity
  have hl : 1 ≤ (n : ℝ) + 1 := by
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  generalize (n : ℝ) + 1 = l at hlpos hl ⊢
  have hA : 0 < (l ^ 2) ^ s := Real.rpow_pos_of_pos (by positivity) _
  have hB : (l ^ 2) ^ s ≤ (l * (l + 1)) ^ s :=
    Real.rpow_le_rpow (sq_nonneg l) (by nlinarith) hs
  have hq : (l ^ 2) ^ s = l ^ (2 * s) := by
    rw [← Real.rpow_natCast l 2, ← Real.rpow_mul hlpos.le]
    norm_num
  calc
    (2 * l + 1) / (l * (l + 1)) ^ s ≤ 3 * l / (l * (l + 1)) ^ s :=
      div_le_div_of_nonneg_right (by linarith)
        (Real.rpow_nonneg (by positivity) _)
    _ ≤ 3 * l / (l ^ 2) ^ s :=
      div_le_div_of_nonneg_left (by positivity) hA hB
    _ = 3 / l ^ (2 * s - 1) := by
      rw [hq, Real.rpow_sub_one hlpos.ne']
      field_simp

theorem originalSphereScalarPositiveZeta_summable
    (s : ℝ) (hs : 1 < s) :
    Summable (originalSphereScalarPositiveTerm s) := by
  have hexp : 1 < 2 * s - 1 := by linarith
  have hP : Summable (fun n : ℕ =>
      3 / ((n : ℝ) + 1) ^ (2 * s - 1)) := by
    exact ((Real.summable_one_div_nat_add_rpow 1 (2*s-1)).mpr
      hexp).mul_left 3 |>.congr (by
        intro n
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
        ring)
  apply Summable.of_nonneg_of_le
    (fun n => by
      unfold originalSphereScalarPositiveTerm originalSphereScalarEigenvalue
      exact div_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
    (fun n => originalSphereScalarPositiveTerm_bound s (by linarith) n) hP

end ArithCoh.Jorgenson.ForwardSphere
