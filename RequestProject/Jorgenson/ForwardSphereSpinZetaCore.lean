module

public import RequestProject.Jorgenson.ForwardSphereZetaContinuationCore

/-!
# Round-sphere spin (Dirac) zeta and its derivative at zero

On the round unit sphere the Dirac operator D has eigenvalues ±(k+1),
k ≥ 0, each with multiplicity k+1 per sign on each of the two chiral
halves; equivalently D² has eigenvalue (k+1)² with multiplicity
4(k+1) = 2·dim(spin-(k+1/2) representation). There is no kernel.

The squared-Dirac spectral zeta

  ζ_{D²}(s) = Σ_{k≥0} 4(k+1) ((k+1)²)^{-s}

converges for Re s > 1 and equals 4ζ(2s-1) there. Hence it continues
holomorphically to s ≠ 1 with

  ζ_{D²}(0) = -1/3,   ζ_{D²}'(0) = 8ζ'(-1),

so log det D² = -8ζ'(-1). As for the scalar spectrum, the identification
of these multiplicities with actual spinor harmonics on P¹ and the
Arakelov metric rescaling are separate tasks.
-/

@[expose] public noncomputable section

open Complex

namespace ArithCoh.Jorgenson.ForwardSphere

/-- D² eigenvalue (k+1)² for k : ℕ. -/
def sphereDiracSqEigenvalue (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2

/-- Multiplicity 4(k+1) of the D² eigenvalue (k+1)². -/
def sphereDiracSqMultiplicity (k : ℕ) : ℕ := 4 * (k + 1)

theorem sphereDiracSqEigenvalue_pos (k : ℕ) : 0 < sphereDiracSqEigenvalue k := by
  unfold sphereDiracSqEigenvalue; positivity

/-- The squared-Dirac mode 4(k+1) ((k+1)²)^{-s}, with the real
positive base written through its logarithm. -/
def sphereDiracModeTerm (s : ℂ) (k : ℕ) : ℂ :=
  (sphereDiracSqMultiplicity k : ℂ) *
    Complex.exp (-s * (Real.log (sphereDiracSqEigenvalue k) : ℂ))

/-- The squared-Dirac spectral zeta on its convergence half-plane. -/
def sphereDiracSpectralZeta (s : ℂ) : ℂ := ∑' k : ℕ, sphereDiracModeTerm s k

/-- Continued squared-Dirac zeta. -/
def sphereDiracZetaContinued (s : ℂ) : ℂ := 4 * riemannZeta (2 * s - 1)

theorem sphereDiracModeTerm_eq (s : ℂ) (k : ℕ) :
    sphereDiracModeTerm s k = 4 * (1 / ((k : ℂ) + 1) ^ (2 * s - 1)) := by
  unfold sphereDiracModeTerm sphereDiracSqMultiplicity sphereDiracSqEigenvalue
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.log_pow, show -s * (((2 : ℕ) : ℝ) * Real.log ((k : ℝ) + 1) : ℝ) =
      -(2 * s) * (Real.log ((k : ℝ) + 1) : ℂ) by push_cast; ring,
    sphere_exp_neg_mul_log_nat]
  rw [← sphere_linear_weight]
  push_cast
  ring

/-- MAIN Dirichlet identity on Re s > 1. -/
theorem sphereDirac_hasSum (s : ℂ) (hs : 1 < s.re) :
    HasSum (sphereDiracModeTerm s) (sphereDiracZetaContinued s) := by
  have hw : 1 < (2 * s - 1).re := by simp; linarith
  have h := (sphere_hasSum_zeta (2 * s - 1) hw).mul_left 4
  convert h using 1
  funext k
  exact sphereDiracModeTerm_eq s k

theorem sphereDiracSpectralZeta_eq_continued (s : ℂ) (hs : 1 < s.re) :
    sphereDiracSpectralZeta s = sphereDiracZetaContinued s :=
  (sphereDirac_hasSum s hs).tsum_eq

theorem sphereDiracZetaContinued_differentiableOn :
    DifferentiableOn ℂ sphereDiracZetaContinued {s : ℂ | s ≠ 1} := by
  intro s hs
  have hne : 2 * s - 1 ≠ 1 := by
    intro h
    apply hs
    linear_combination h / 2
  exact (((differentiableAt_riemannZeta hne).comp s (by fun_prop)).const_mul
    4).differentiableWithinAt

/-- ζ_{D²}(0) = -1/3. -/
theorem sphereDiracZetaContinued_zero : sphereDiracZetaContinued 0 = -1 / 3 := by
  have h := riemannZeta_neg_nat_eq_bernoulli 1
  rw [bernoulli_two] at h
  push_cast at h
  unfold sphereDiracZetaContinued
  rw [show (2 * (0 : ℂ) - 1) = -1 by ring, h]
  norm_num

/-- MAIN: ζ_{D²}'(0) = 8ζ'(-1). -/
theorem sphereDiracZetaContinued_hasDerivAt_zero :
    HasDerivAt sphereDiracZetaContinued (8 * deriv riemannZeta (-1)) 0 := by
  have hne : (2 * (0 : ℂ) - 1) ≠ 1 := by norm_num
  have hζ := (differentiableAt_riemannZeta hne).hasDerivAt
  have hlin : HasDerivAt (fun s : ℂ => 2 * s - 1) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul 2).sub_const 1
  have h := (hζ.comp (0 : ℂ) hlin).const_mul 4
  unfold sphereDiracZetaContinued
  convert h using 1
  simp only [mul_zero, zero_sub]
  ring

/-- PACKAGED genus-zero spin endpoint. -/
theorem originalSphereDiracZeta_package :
    (∀ s : ℂ, 1 < s.re → HasSum (sphereDiracModeTerm s) (sphereDiracZetaContinued s)) ∧
    DifferentiableOn ℂ sphereDiracZetaContinued {s : ℂ | s ≠ 1} ∧
    sphereDiracZetaContinued 0 = -1 / 3 ∧
    HasDerivAt sphereDiracZetaContinued (8 * deriv riemannZeta (-1)) 0 :=
  ⟨sphereDirac_hasSum, sphereDiracZetaContinued_differentiableOn,
    sphereDiracZetaContinued_zero, sphereDiracZetaContinued_hasDerivAt_zero⟩

end ArithCoh.Jorgenson.ForwardSphere
