module

public import RequestProject.Archimedean.WentworthHarmonicQScalar
public import RequestProject.Archimedean.WentworthFourierLpBridge

set_option autoImplicit false

/-!
# Actual bounded harmonic radial correction on the true infinite ℓ² space

From the preceding scalar calculation, the Fourier multiplier

  T_t(g)_n = k_t(n) * g_n,
  k_t(n) = (1 - exp(-2*n*t))/(2*n)  for n>0,  k_t(0)=0

is an **actual continuous linear endomorphism** of Mathlib lp², with
uniform norm ≤1/2 for every inward t≥0. The proof uses the exact
square-summability predicate and lp² norm-sum identity already checked
on main. No boundedness of T_t is assumed.

For an ARBITRARY bounded exterior boundary perturbation Q (which may
mix infinitely many Fourier modes), define the harmonic normalized
perturbation K_t = T_t ∘ Q. Then prove

  ‖K_t‖ ≤ (1/2)‖Q‖,

and derive ‖K_t‖<1 from the independently quantified ‖Q‖<2.

This converts an explicit boundary perturbation Q into the Neumann
smallness condition that the earlier abstract graph inverse required.
The actual harmonic modewise identification comes next.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthHarmonicQ

open ArithCoh.Archimedean.WentworthFourierDomain
open ArithCoh.Archimedean.WentworthHilbert

def radialDiagonalRaw (t : ℝ) (g : ℕ → ℝ) : ℕ → ℝ :=
  fun n => normalizedWeight t n * g n

/-- Pointwise sharp half-bound of the radial multiplier on squares. -/
theorem radialDiagonalRaw_sq_le_half (t : ℝ) (ht : 0 ≤ t)
    (g : ℕ → ℝ) (n : ℕ) :
    (radialDiagonalRaw t g n)^2 ≤ ((1 / 2 : ℝ) * g n)^2 := by
  have ha0 := normalizedWeight_nonneg t ht n
  have ha1 := normalizedWeight_le_half t ht n
  have hs : (normalizedWeight t n)^2 ≤ (1 / 2 : ℝ)^2 := by
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
  change (normalizedWeight t n * g n)^2 ≤ ((1 / 2 : ℝ) * g n)^2
  simp only [mul_pow]
  exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

/-- In particular every normalized corrected output is square-summable. -/
theorem radialDiagonalRaw_squareSummable (t : ℝ) (ht : 0 ≤ t)
    (g : H) :
    SquareSummable (radialDiagonalRaw t (fun n => g n)) := by
  have hg := hilbert_squareSummable g
  have hhalf : Summable (fun n : ℕ => ((1 / 2 : ℝ) * g n)^2) := by
    have hs := hg.mul_left ((1 / 2 : ℝ)^2)
    simpa only [mul_pow] using hs
  exact Summable.of_nonneg_of_le (fun n => sq_nonneg _)
    (radialDiagonalRaw_sq_le_half t ht _) hhalf

def radialDiagonalHilbert (t : ℝ) (ht : 0 ≤ t) (g : H) : H :=
  ⟨radialDiagonalRaw t (fun n => g n),
    (memℓp_two_iff_squareSummable _).2
      (radialDiagonalRaw_squareSummable t ht g)⟩

@[simp] theorem radialDiagonalHilbert_apply (t : ℝ) (ht : 0 ≤ t)
    (g : H) (n : ℕ) :
    radialDiagonalHilbert t ht g n =
      normalizedWeight t n * g n := rfl

/-- Actual uniform Hilbert norm bound derived from the infinite ℓ²
square sums, not an axiom about diagonal Fourier multipliers. -/
theorem radialDiagonalHilbert_norm_le (t : ℝ) (ht : 0 ≤ t)
    (g : H) :
    ‖radialDiagonalHilbert t ht g‖ ≤ (1 / 2 : ℝ) * ‖g‖ := by
  have hsum : (∑' n : ℕ,
        (radialDiagonalRaw t (fun n => g n) n)^2) ≤
      ∑' n : ℕ, ((1 / 2 : ℝ) * g n)^2 := by
    have hg := hilbert_squareSummable g
    have hhalf : Summable (fun n : ℕ => ((1 / 2 : ℝ) * g n)^2) := by
      have hs := hg.mul_left ((1 / 2 : ℝ)^2)
      simpa only [mul_pow] using hs
    exact (radialDiagonalRaw_squareSummable t ht g).tsum_le_tsum
      (radialDiagonalRaw_sq_le_half t ht _) hhalf
  have hscale : (∑' n : ℕ, ((1 / 2 : ℝ) * g n)^2) =
      (1 / 2 : ℝ)^2 * (∑' n : ℕ, (g n)^2) := by
    simp_rw [mul_pow]
    rw [tsum_mul_left]
  have hh : ‖radialDiagonalHilbert t ht g‖^2 ≤
      ((1 / 2 : ℝ) * ‖g‖)^2 := by
    rw [norm_sq_eq_energy (radialDiagonalHilbert t ht g),
      mul_pow, norm_sq_eq_energy g]
    simpa only [radialDiagonalHilbert_apply] using
      hsum.trans_eq hscale
  nlinarith [norm_nonneg (radialDiagonalHilbert t ht g), norm_nonneg g]

/-- Actual real-linear diagonal multiplier on infinite lp². -/
def radialDiagonalLinear (t : ℝ) (ht : 0 ≤ t) : H →ₗ[ℝ] H where
  toFun := radialDiagonalHilbert t ht
  map_add' := by
    intro f g
    apply lp.ext
    funext n
    simp only [radialDiagonalHilbert_apply, lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' := by
    intro c f
    apply lp.ext
    funext n
    simp only [radialDiagonalHilbert_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The uniform diagonal correction is a *continuous* operator of norm ≤1/2. -/
def radialDiagonalCLM (t : ℝ) (ht : 0 ≤ t) : H →L[ℝ] H :=
  (radialDiagonalLinear t ht).mkContinuous (1 / 2) (by
    intro g
    simpa using radialDiagonalHilbert_norm_le t ht g)

theorem radialDiagonalCLM_norm_le_half (t : ℝ) (ht : 0 ≤ t) :
    ‖radialDiagonalCLM t ht‖ ≤ 1 / 2 := by
  apply (radialDiagonalCLM t ht).opNorm_le_bound (by norm_num)
  intro g
  simpa [radialDiagonalCLM, radialDiagonalLinear] using
    radialDiagonalHilbert_norm_le t ht g

/-- Time-dependent harmonic perturbation induced by the specified exterior Q.
This time we DERIVE K_t from Q, instead of postulating an arbitrary K_t. -/
def harmonicK (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) : H →L[ℝ] H :=
  (radialDiagonalCLM t ht).comp Q

theorem harmonicK_norm_le (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) :
    ‖harmonicK t ht Q‖ ≤ (1 / 2 : ℝ) * ‖Q‖ := by
  calc
    ‖harmonicK t ht Q‖ ≤
        ‖radialDiagonalCLM t ht‖ * ‖Q‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 / 2 : ℝ) * ‖Q‖ :=
      mul_le_mul_of_nonneg_right (radialDiagonalCLM_norm_le_half t ht)
        (norm_nonneg Q)

/-- Genuine smallness follows from an explicit bound on the exterior perturbation. -/
theorem harmonicK_norm_lt_one (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hQ : ‖Q‖ < 2) :
    ‖harmonicK t ht Q‖ < 1 := by
  have h := harmonicK_norm_le t ht Q
  linarith

@[simp] theorem harmonicK_apply (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (f : H) (n : ℕ) :
    (harmonicK t ht Q f) n =
      normalizedWeight t n * (Q f n) := rfl

theorem harmonicK_zero (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (f : H) :
    (harmonicK t ht Q f) 0 = 0 := by
  simp [harmonicK_apply, normalizedWeight_zero]

end ArithCoh.Archimedean.WentworthHarmonicQ

end
