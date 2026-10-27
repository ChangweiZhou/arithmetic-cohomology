module

public import RequestProject.Jorgenson.ForwardSphereZetaRemainder
public import RequestProject.Jorgenson.ForwardSphereScalarSpectralInputs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.Analysis.PSeriesComplex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# Analytic continuation of the round-sphere zeta and ζ'_S²(0)

The original positive spectrum of the round unit sphere is l(l+1),
l ≥ 1, with multiplicity 2l+1 (ForwardSphereScalarSpectralInputs).
Its spectral zeta ζ_S²(s) = ∑ (2l+1)(l(l+1))^{-s} converges for Re s > 1.

With the absolutely convergent remainder G of
ForwardSphereZetaRemainder we prove, for Re s > 1, the exact identity

  ζ_S²(s) = 2ζ(2s-1) - 1/2 - (s²/2)(2ζ(2s+1) - 1/2) + G(s),

where ζ is Mathlib's Riemann zeta function. The right-hand side,
after removing the pole of ζ(2s+1) at s=0 through Mathlib's regular
part ζ(w) - 1/((w-1)Γℝ(w)), is holomorphic on {Re s > -1/2, s ≠ 1}.
Its value and derivative at zero are

  ζ_S²(0) = -2/3,    ζ_S²'(0) = 4ζ'(-1) - 1/2.

Hence log det' Δ_S² = -ζ_S²'(0) = 1/2 - 4ζ'(-1) for the round unit
sphere. No sphere determinant, Glaisher constant or zeta value is
assumed: ζ'(-1) is Mathlib's `deriv riemannZeta (-1)`.
-/

@[expose] public noncomputable section

open Complex Filter Topology

namespace ArithCoh.Jorgenson.ForwardSphere

/-! ### Exponential form of the Dirichlet powers -/

theorem sphere_exp_neg_mul_log_nat (w : ℂ) (m : ℕ) :
    Complex.exp (-w * (Real.log ((m : ℝ) + 1) : ℂ)) = 1 / ((m : ℂ) + 1) ^ w := by
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hne : ((m : ℂ) + 1) ≠ 0 := by
    have : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [Complex.cpow_def_of_ne_zero hne, one_div, ← Complex.exp_neg]
  congr 1
  rw [Complex.ofReal_log hpos.le]
  push_cast
  ring

theorem sphereNeighbourAverage_eq_cpow (s : ℂ) (n : ℕ) :
    sphereNeighbourAverage s n =
      (1 / ((n : ℂ) + 1) ^ (2 * s) + 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ (2 * s)) / 2 := by
  unfold sphereNeighbourAverage sphereLogLower sphereLogUpper
  have h1 := sphere_exp_neg_mul_log_nat (2 * s) n
  have h2 := sphere_exp_neg_mul_log_nat (2 * s) (n + 1)
  push_cast at h2
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at h2
  rw [show -2 * s * (Real.log ((n : ℝ) + 1) : ℂ) =
      -(2 * s) * (Real.log ((n : ℝ) + 1) : ℂ) by ring,
    show -2 * s * (Real.log ((n : ℝ) + 2) : ℂ) =
      -(2 * s) * (Real.log ((n : ℝ) + 2) : ℂ) by ring, h1, h2]
  push_cast
  ring

/-! ### Riemann zeta Dirichlet series with shifted indices -/

theorem sphere_hasSum_zeta (w : ℂ) (hw : 1 < w.re) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ w) (riemannZeta w) := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ w) := by
    have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hw)
    refine h.congr (fun n => ?_)
    push_cast
    ring_nf
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
  exact hs.hasSum

theorem sphere_hasSum_zeta_shift (w : ℂ) (hw : 1 < w.re) :
    HasSum (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ w) (riemannZeta w - 1) := by
  have h := sphere_hasSum_zeta w hw
  rw [← hasSum_nat_add_iff' 1] at h
  simpa [Finset.sum_range_one] using h

/-- (m+1)·(m+1)^{-2s} = (m+1)^{-(2s-1)}. -/
theorem sphere_linear_weight (s : ℂ) (m : ℕ) :
    ((m : ℂ) + 1) * (1 / ((m : ℂ) + 1) ^ (2 * s)) =
      1 / ((m : ℂ) + 1) ^ (2 * s - 1) := by
  have hne : ((m : ℂ) + 1) ≠ 0 := by
    have : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.cpow_sub _ _ hne, Complex.cpow_one]
  field_simp

/-- Exact Dirichlet sum of the weighted neighbour averages:
  ∑ (2l+1)(l^{-2s}+(l+1)^{-2s})/2 = 2ζ(2s-1) - 1/2. -/
theorem sphere_hasSum_weighted_average (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (2 * (n : ℂ) + 3) * sphereNeighbourAverage s n)
      (2 * riemannZeta (2 * s - 1) - 1 / 2) := by
  have hw1 : 1 < (2 * s - 1).re := by simp; linarith
  have hw2 : 1 < (2 * s).re := by simp; linarith
  have A1 := sphere_hasSum_zeta (2 * s - 1) hw1
  have A2 := sphere_hasSum_zeta (2 * s) hw2
  have B1 := sphere_hasSum_zeta_shift (2 * s - 1) hw1
  have B2 := sphere_hasSum_zeta_shift (2 * s) hw2
  have htot := (((A1.mul_left 2).add A2).add ((B1.mul_left 2).sub B2)).div_const 2
  convert htot using 1
  · funext n
    rw [sphereNeighbourAverage_eq_cpow]
    have e1 := sphere_linear_weight s n
    have e2 := sphere_linear_weight s (n + 1)
    have hcast : (((n + 1 : ℕ) : ℂ)) = (n : ℂ) + 1 := by push_cast; ring
    rw [hcast] at e2 ⊢
    have hw : (2 * (n : ℂ) + 3) * ((1 / ((n : ℂ) + 1) ^ (2 * s) +
        1 / ((n : ℂ) + 1 + 1) ^ (2 * s)) / 2) =
        (2 * (((n : ℂ) + 1) * (1 / ((n : ℂ) + 1) ^ (2 * s))) +
            1 / ((n : ℂ) + 1) ^ (2 * s) +
          (2 * (((n : ℂ) + 1 + 1) * (1 / ((n : ℂ) + 1 + 1) ^ (2 * s))) -
            1 / ((n : ℂ) + 1 + 1) ^ (2 * s))) / 2 := by ring
    rw [hw, e1, e2]
  · ring

/-! ### The spectral zeta on its convergence half-plane -/

/-- The original sphere spectral zeta (complex variable). -/
def sphereSpectralZeta (s : ℂ) : ℂ := ∑' n : ℕ, sphereModeTerm s n

/-- Algebraic decomposition of each mode. -/
theorem sphereModeTerm_decomposition (s : ℂ) (n : ℕ) :
    sphereModeTerm s n =
      (2 * (n : ℂ) + 3) * sphereNeighbourAverage s n -
        s ^ 2 / 2 * ((2 * (n : ℂ) + 3) * sphereNeighbourAverage (s + 1) n) +
          sphereRemainderTerm s n := by
  unfold sphereModeTerm sphereRemainderTerm
  ring

theorem sphereRemainderTerm_summable (s : ℂ) (hs : -1 / 2 ≤ s.re) :
    Summable (sphereRemainderTerm s) := by
  refine Summable.of_norm_bounded
    (sphere_inverse_square_summable.mul_left
      (6 * ‖s‖ ^ 2 * sphereRemainderConstant ‖s‖)) (fun n => ?_)
  calc ‖sphereRemainderTerm s n‖
      ≤ 6 * ‖s‖ ^ 2 * sphereRemainderConstant ‖s‖ / ((n : ℝ) + 1) ^ 2 :=
        sphereRemainderTerm_norm_le s hs n
    _ = 6 * ‖s‖ ^ 2 * sphereRemainderConstant ‖s‖ * (1 / ((n : ℝ) + 1) ^ 2) := by ring

/-- MAIN Dirichlet identity on Re s > 1. -/
theorem sphere_hasSum_modes (s : ℂ) (hs : 1 < s.re) :
    HasSum (sphereModeTerm s)
      ((2 * riemannZeta (2 * s - 1) - 1 / 2) -
        s ^ 2 / 2 * (2 * riemannZeta (2 * (s + 1) - 1) - 1 / 2) +
          sphereRemainder s) := by
  have h1 := sphere_hasSum_weighted_average s hs
  have h2 := sphere_hasSum_weighted_average (s + 1) (by simp; linarith)
  have h3 := (sphereRemainderTerm_summable s (by linarith)).hasSum
  have htot := (h1.sub (h2.mul_left (s ^ 2 / 2))).add h3
  convert htot using 1
  funext n
  exact sphereModeTerm_decomposition s n

/-! ### Removing the pole of ζ(2s+1) at s = 0 -/

/-- Mathlib's entire regular part of ζ at 1. -/
def sphereZetaRegularPart (w : ℂ) : ℂ :=
  riemannZeta w - 1 / (w - 1) / Gammaℝ w

theorem sphereZetaRegularPart_differentiable :
    Differentiable ℂ sphereZetaRegularPart := by
  intro w
  by_cases hw : w = 1
  · subst hw
    have h := HurwitzZeta.differentiableAt_hurwitzZeta_sub_one_div 0
    rw [HurwitzZeta.hurwitzZeta_zero] at h
    exact h
  · have hz := differentiableAt_riemannZeta hw
    have hinv := differentiable_Gammaℝ_inv w
    have hsub : DifferentiableAt ℂ (fun w : ℂ => 1 / (w - 1)) w := by
      apply DifferentiableAt.div (differentiableAt_const _)
        ((differentiableAt_id).sub (differentiableAt_const _))
      exact sub_ne_zero.mpr hw
    have : (fun w => 1 / (w - 1) / Gammaℝ w) =
        (fun w => 1 / (w - 1) * (Gammaℝ w)⁻¹) := by
      funext w; rw [div_eq_mul_inv]
    unfold sphereZetaRegularPart
    rw [show (fun w => riemannZeta w - 1 / (w - 1) / Gammaℝ w) =
      (fun w => riemannZeta w - 1 / (w - 1) * (Gammaℝ w)⁻¹) by
        funext w; rw [div_eq_mul_inv]]
    exact hz.sub (hsub.mul hinv)

/-- s²ζ(2s+1), with its pole cleared, as an entire function. -/
def sphereClearedPole (s : ℂ) : ℂ :=
  s * (Gammaℝ (2 * s + 1))⁻¹ / 2 + s ^ 2 * sphereZetaRegularPart (2 * s + 1)

theorem sphereClearedPole_eq (s : ℂ) :
    s ^ 2 * riemannZeta (2 * s + 1) = sphereClearedPole s := by
  unfold sphereClearedPole sphereZetaRegularPart
  by_cases h0 : s = 0
  · subst h0; simp
  · have h2 : (2 * s + 1 - 1) = 2 * s := by ring
    rw [h2]
    field_simp
    ring

theorem sphereClearedPole_differentiable : Differentiable ℂ sphereClearedPole := by
  intro s
  unfold sphereClearedPole
  have hG : DifferentiableAt ℂ (fun s : ℂ => (Gammaℝ (2 * s + 1))⁻¹) s :=
    DifferentiableAt.comp (g := fun w : ℂ => (Gammaℝ w)⁻¹) (f := fun s : ℂ => 2 * s + 1) s
      (differentiable_Gammaℝ_inv (2 * s + 1)) (by fun_prop)
  have hQ : DifferentiableAt ℂ (fun s : ℂ => sphereZetaRegularPart (2 * s + 1)) s :=
    DifferentiableAt.comp (g := sphereZetaRegularPart) (f := fun s : ℂ => 2 * s + 1) s
      (sphereZetaRegularPart_differentiable (2 * s + 1)) (by fun_prop)
  exact ((differentiableAt_id.mul hG).div_const 2).add
    ((differentiableAt_id.pow 2).mul hQ)

theorem sphereClearedPole_hasDerivAt_zero :
    HasDerivAt sphereClearedPole (1 / 2) 0 := by
  have hG : HasDerivAt (fun s : ℂ => (Gammaℝ (2 * s + 1))⁻¹)
      (deriv (fun s : ℂ => (Gammaℝ (2 * s + 1))⁻¹) 0) 0 :=
    (DifferentiableAt.comp (g := fun w : ℂ => (Gammaℝ w)⁻¹) (f := fun s : ℂ => 2 * s + 1) (0 : ℂ)
      (differentiable_Gammaℝ_inv (2 * 0 + 1)) (by fun_prop)).hasDerivAt
  have hQ : HasDerivAt (fun s : ℂ => sphereZetaRegularPart (2 * s + 1))
      (deriv (fun s : ℂ => sphereZetaRegularPart (2 * s + 1)) 0) 0 :=
    (DifferentiableAt.comp (g := sphereZetaRegularPart) (f := fun s : ℂ => 2 * s + 1) (0 : ℂ)
      (sphereZetaRegularPart_differentiable (2 * 0 + 1)) (by fun_prop)).hasDerivAt
  have h1 := ((hasDerivAt_id (0 : ℂ)).mul hG).div_const 2
  have h2 := ((hasDerivAt_id (0 : ℂ)).pow 2).mul hQ
  have h := h1.add h2
  convert h using 1
  simp [Gammaℝ_one]

/-! ### The continued sphere zeta -/

/-- The analytically continued original sphere zeta. -/
def sphereZetaContinued (s : ℂ) : ℂ :=
  2 * riemannZeta (2 * s - 1) - 1 / 2 - sphereClearedPole s + s ^ 2 / 4 +
    sphereRemainder s

/-- On Re s > 1 the continued function is the original Dirichlet series. -/
theorem sphereSpectralZeta_eq_continued (s : ℂ) (hs : 1 < s.re) :
    sphereSpectralZeta s = sphereZetaContinued s := by
  rw [sphereSpectralZeta, (sphere_hasSum_modes s hs).tsum_eq, sphereZetaContinued,
    ← sphereClearedPole_eq]
  ring_nf

theorem sphere_hasSum_modes_continued (s : ℂ) (hs : 1 < s.re) :
    HasSum (sphereModeTerm s) (sphereZetaContinued s) := by
  have h := sphere_hasSum_modes s hs
  rw [← sphereSpectralZeta_eq_continued s hs, sphereSpectralZeta, h.tsum_eq]
  exact h

/-- Holomorphy on the punctured half-plane Re s > -1/2, s ≠ 1. -/
theorem sphereZetaContinued_differentiableOn :
    DifferentiableOn ℂ sphereZetaContinued {s : ℂ | -1 / 2 < s.re ∧ s ≠ 1} := by
  intro s hs
  have hz : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (2 * s - 1)) s := by
    have hne : 2 * s - 1 ≠ 1 := by
      intro h
      apply hs.2
      linear_combination h / 2
    exact (differentiableAt_riemannZeta hne).comp s (by fun_prop)
  have hG : DifferentiableAt ℂ sphereRemainder s := by
    have hopen : IsOpen {s : ℂ | -1 / 2 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    exact (sphereRemainder_differentiableOn s hs.1).differentiableAt
      (hopen.mem_nhds hs.1)
  have hP := sphereClearedPole_differentiable s
  unfold sphereZetaContinued
  exact ((((hz.const_mul 2).sub_const _).sub hP).add
    ((differentiableAt_id.pow 2).div_const 4)).add hG |>.differentiableWithinAt

/-- ζ_S²(0) = -2/3. -/
theorem sphereZetaContinued_zero : sphereZetaContinued 0 = -2 / 3 := by
  have hz : riemannZeta (-1) = -1 / 12 := by
    have h := riemannZeta_neg_nat_eq_bernoulli 1
    rw [bernoulli_two] at h
    push_cast at h
    rw [h]
    norm_num
  unfold sphereZetaContinued sphereClearedPole
  rw [sphereRemainder_zero]
  simp only [mul_zero, zero_sub, zero_mul, zero_div, zero_add, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_zero]
  rw [hz]
  norm_num

/-- MAIN: ζ_S²'(0) = 4ζ'(-1) - 1/2. -/
theorem sphereZetaContinued_hasDerivAt_zero :
    HasDerivAt sphereZetaContinued (4 * deriv riemannZeta (-1) - 1 / 2) 0 := by
  have hz : HasDerivAt (fun s : ℂ => riemannZeta (2 * s - 1))
      (deriv riemannZeta (-1) * 2) 0 := by
    have hne : (2 * (0 : ℂ) - 1) ≠ 1 := by norm_num
    have hζ := (differentiableAt_riemannZeta hne).hasDerivAt
    have hlin : HasDerivAt (fun s : ℂ => 2 * s - 1) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul 2).sub_const 1
    have := hζ.comp (0 : ℂ) hlin
    simpa [Function.comp_def] using this
  have hsq : HasDerivAt (fun s : ℂ => s ^ 2 / 4) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).pow 2).div_const 4
  have h := ((((hz.const_mul 2).sub_const (1 / 2)).sub
    sphereClearedPole_hasDerivAt_zero).add hsq).add sphereRemainder_hasDerivAt_zero
  unfold sphereZetaContinued
  convert h using 1
  ring

/-- The continued zeta is the analytic continuation of the ORIGINAL
real positive-spectrum Dirichlet series of
ForwardSphereScalarSpectralInputs. -/
theorem originalSphereScalarPositiveZeta_eq_continued (σ : ℝ) (hσ : 1 < σ) :
    (originalSphereScalarPositiveZeta σ : ℂ) = sphereZetaContinued σ := by
  rw [← sphereSpectralZeta_eq_continued (σ : ℂ) (by simpa using hσ)]
  unfold originalSphereScalarPositiveZeta sphereSpectralZeta
  rw [Complex.ofReal_tsum]
  congr 1
  funext n
  unfold originalSphereScalarPositiveTerm originalSphereScalarMultiplicity
    originalSphereScalarEigenvalue sphereModeTerm sphereLogLower sphereLogUpper
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hprod : (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) =
      ((n : ℝ) + 1) * ((n : ℝ) + 2) := by push_cast; ring
  rw [hprod, Real.rpow_def_of_pos (mul_pos h1 h2), Real.log_mul h1.ne' h2.ne',
    div_eq_mul_inv, ← Real.exp_neg]
  push_cast
  ring_nf

/-- PACKAGED genus-zero spectral endpoint. -/
theorem originalSphereZeta_continuation_package :
    (∀ σ : ℝ, 1 < σ → (originalSphereScalarPositiveZeta σ : ℂ) = sphereZetaContinued σ) ∧
    (∀ s : ℂ, 1 < s.re → HasSum (sphereModeTerm s) (sphereZetaContinued s)) ∧
    DifferentiableOn ℂ sphereZetaContinued {s : ℂ | -1 / 2 < s.re ∧ s ≠ 1} ∧
    sphereZetaContinued 0 = -2 / 3 ∧
    HasDerivAt sphereZetaContinued (4 * deriv riemannZeta (-1) - 1 / 2) 0 :=
  ⟨originalSphereScalarPositiveZeta_eq_continued, sphere_hasSum_modes_continued,
    sphereZetaContinued_differentiableOn, sphereZetaContinued_zero,
    sphereZetaContinued_hasDerivAt_zero⟩

end ArithCoh.Jorgenson.ForwardSphere
