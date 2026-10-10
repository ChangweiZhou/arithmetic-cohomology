module

public import RequestProject.Archimedean.WentworthGreenWoodbury
public import RequestProject.Archimedean.WentworthHarmonicQDiagonal
public import Mathlib.Analysis.InnerProductSpace.l2Space

set_option autoImplicit false

/-!
# Wentworth: literal infinite Fourier energy-form domain and square-root multiplier

On H = lp (fun n : ℕ => ℝ) 2, n=0 represents the constant Fourier
mode and n>=1 the actual positive Fourier frequencies in the accepted
coefficient model. The unbounded radial-frequency operator N is NOT
pretended to be a continuous linear map on all H. Instead, define its
quadratic-form domain by the genuinely weighted infinite square sum

    FormDomain(f) := Summable (fun n => n * f_n²).

Construct, for t>=0, the actual bounded diagonal
    S_t(f)_n = sqrt(k_t(n)) * f_n
with k_t(n)=(1-exp(-2nt))/(2n) for n>0, and k_t(0)=0.

The scalar estimate n*k_t(n)<=1/2 produces the original strong bound
    S_t(H) subset FormDomain,
    sum_n n |(S_t f)_n|² <= 1/2 ||f||².
Prove also S_t†=S_t and S_t²=diag(k_t), so an abstract Hilbert
Woodbury inverse will genuinely apply to the harmonic ODE producer.

No unbounded N is smuggled into a CLM, and no geometric exterior
Dirichlet-to-Neumann positivity is asserted. The Green form remains an
explicit input on this *genuine* Fourier form domain.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthFourierGreen

open ArithCoh.Archimedean.WentworthHilbert
open ArithCoh.Archimedean.WentworthFourierDomain
open ArithCoh.Archimedean.WentworthHarmonicQ
open ArithCoh.Archimedean.WentworthGreenPreconditioner
open ArithCoh.Archimedean.WentworthGreenHilbert
open InnerProductSpace ContinuousLinearMap

/-- True form domain of the unbounded positive frequency multiplier. -/
def FormDomain (f : H) : Prop :=
  Summable (fun n : ℕ => (n : ℝ) * (f n)^2)

/-- The quadratic form of N, defined only by a t-summable series and
never as an everywhere-defined unbounded continuous operator. -/
def formEnergy (f : H) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * (f n)^2

/-- Source Green positivity on the genuine weighted trace domain. -/
def GreenPositive (Q : H →L[ℝ] H) : Prop :=
  ∀ f : H, FormDomain f →
    0 ≤ formEnergy f + ⟪Q f, f⟫_ℝ

/-- Positive-mode radial sqrt weight; zero mode stays fixed in
the full harmonic continuation, while its corrective multiplier is 0. -/
def sqrtWeight (t : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (normalizedWeight t n)

theorem sqrtWeight_sq (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (sqrtWeight t n)^2 = normalizedWeight t n := by
  exact Real.sq_sqrt (normalizedWeight_nonneg t ht n)

theorem sqrtWeight_nonneg (t : ℝ) (n : ℕ) :
    0 ≤ sqrtWeight t n := Real.sqrt_nonneg _

/-- Import the sharp frequency-weight inequality proven on main,
including the separately handled constant mode. -/
theorem frequency_sqrtWeight_sq_le_half (t : ℝ)
    (ht : 0 ≤ t) (n : ℕ) :
    (n : ℝ) * (sqrtWeight t n)^2 ≤ 1 / 2 := by
  by_cases hn : n = 0
  · subst n
    norm_num
  · rw [sqrtWeight_sq t ht]
    exact frequency_mul_normalizedWeight_le_half t n hn

/-- Square-root multiplication is bounded pointwise in squared ℓ²:
the actual quadratic estimate is <=1/2, not an assumed operator norm. -/
theorem sqrtDiagonalRaw_sq_le_half (t : ℝ) (ht : 0 ≤ t)
    (f : ℕ → ℝ) (n : ℕ) :
    (sqrtWeight t n * f n)^2 ≤ (1 / 2 : ℝ) * (f n)^2 := by
  rw [mul_pow, sqrtWeight_sq t ht]
  exact mul_le_mul_of_nonneg_right
    (normalizedWeight_le_half t ht n) (sq_nonneg (f n))

/-- An actual element of Mathlib's complete real ℓ² for any input f. -/
theorem sqrtDiagonalRaw_squareSummable (t : ℝ) (ht : 0 ≤ t)
    (f : H) :
    SquareSummable (fun n : ℕ => sqrtWeight t n * f n) := by
  have hs : Summable (fun n : ℕ => (1 / 2 : ℝ) * (f n)^2) :=
    (hilbert_squareSummable f).mul_left (1 / 2 : ℝ)
  exact Summable.of_nonneg_of_le
    (fun n => sq_nonneg _) (sqrtDiagonalRaw_sq_le_half t ht _) hs

def sqrtHilbert (t : ℝ) (ht : 0 ≤ t) (f : H) : H :=
  ⟨(fun n : ℕ => sqrtWeight t n * f n),
    (memℓp_two_iff_squareSummable _).2
      (sqrtDiagonalRaw_squareSummable t ht f)⟩

@[simp] theorem sqrtHilbert_apply (t : ℝ) (ht : 0 ≤ t)
    (f : H) (n : ℕ) :
    sqrtHilbert t ht f n = sqrtWeight t n * f n := rfl

/-- The operator norm is <=1 (the sharper pointwise square bound
is 1/2). Its norm is proved on Mathlib lp², not formal finite sequences. -/
theorem sqrtHilbert_norm_le (t : ℝ) (ht : 0 ≤ t) (f : H) :
    ‖sqrtHilbert t ht f‖ ≤ ‖f‖ := by
  have hhalf : Summable (fun n : ℕ => (1 / 2 : ℝ) * (f n)^2) :=
    (hilbert_squareSummable f).mul_left (1 / 2 : ℝ)
  have hsum :
      (∑' n : ℕ, (sqrtHilbert t ht f n)^2) ≤
        (∑' n : ℕ, (1 / 2 : ℝ) * (f n)^2) :=
    (sqrtDiagonalRaw_squareSummable t ht f).tsum_le_tsum
      (sqrtDiagonalRaw_sq_le_half t ht _) hhalf
  have hsq : ‖sqrtHilbert t ht f‖^2 ≤ (1 / 2 : ℝ) * ‖f‖^2 := by
    rw [norm_sq_eq_energy (sqrtHilbert t ht f), norm_sq_eq_energy f]
    simpa only [sqrtHilbert_apply, tsum_mul_left] using hsum
  nlinarith [norm_nonneg (sqrtHilbert t ht f), norm_nonneg f,
    sq_nonneg (‖f‖)]

def sqrtLinear (t : ℝ) (ht : 0 ≤ t) : H →ₗ[ℝ] H where
  toFun := sqrtHilbert t ht
  map_add' := by
    intro f g
    apply lp.ext
    funext n
    simp only [sqrtHilbert_apply, lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' := by
    intro a f
    apply lp.ext
    funext n
    simp only [sqrtHilbert_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The constructed bounded square root of the *existing*
normalized Fourier radial correction. -/
def sqrtCLM (t : ℝ) (ht : 0 ≤ t) : H →L[ℝ] H :=
  (sqrtLinear t ht).mkContinuous 1 (by
    intro f
    simpa using sqrtHilbert_norm_le t ht f)

@[simp] theorem sqrtCLM_apply (t : ℝ) (ht : 0 ≤ t)
    (f : H) (n : ℕ) :
    (sqrtCLM t ht f) n = sqrtWeight t n * f n := rfl

theorem sqrtCLM_norm_le_one (t : ℝ) (ht : 0 ≤ t) :
    ‖sqrtCLM t ht‖ ≤ 1 := by
  apply (sqrtCLM t ht).opNorm_le_bound (by norm_num)
  intro f
  simpa [sqrtCLM, sqrtLinear] using sqrtHilbert_norm_le t ht f

/-- Verified self-adjointness on the true real lp², by the literal
infinite inner-product/tsum formula. No unproved spectral theorem. -/
theorem sqrtCLM_self_adjoint (t : ℝ) (ht : 0 ≤ t) :
    (sqrtCLM t ht).adjoint = sqrtCLM t ht := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff
    (sqrtCLM t ht) (sqrtCLM t ht)).2
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  simp only [sqrtCLM_apply, RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- The actual operator-theoretic square, not just a pointwise scalar,
is the accepted normalized harmonic diagonal T_t. -/
theorem sqrtCLM_comp_self (t : ℝ) (ht : 0 ≤ t) :
    (sqrtCLM t ht).comp (sqrtCLM t ht) =
      radialDiagonalCLM t ht := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext n
  change sqrtWeight t n * (sqrtWeight t n * f n) =
    normalizedWeight t n * f n
  calc
    sqrtWeight t n * (sqrtWeight t n * f n) =
      (sqrtWeight t n)^2 * f n := by ring
    _ = normalizedWeight t n * f n := by
      rw [sqrtWeight_sq t ht]

/-- A genuine weighted-domain majorant holds at every frequency, with
no truncation and with the n=0 mode explicitly included. -/
theorem sqrtCLM_formEnergy_term_le_half
    (t : ℝ) (ht : 0 ≤ t) (f : H) (n : ℕ) :
    (n : ℝ) * ((sqrtCLM t ht f) n)^2 ≤
      (1 / 2 : ℝ) * (f n)^2 := by
  change (n : ℝ) * (sqrtWeight t n * f n)^2 ≤
    (1 / 2 : ℝ) * (f n)^2
  calc
    (n : ℝ) * (sqrtWeight t n * f n)^2 =
      ((n : ℝ) * (sqrtWeight t n)^2) * (f n)^2 := by ring
    _ ≤ (1 / 2 : ℝ) * (f n)^2 :=
      mul_le_mul_of_nonneg_right
        (frequency_sqrtWeight_sq_le_half t ht n)
        (sq_nonneg (f n))

/-- The *literal* infinite square-root harmonic multiplier maps
all ℓ² coefficients into the unbounded frequency-form domain. -/
theorem sqrtCLM_mem_formDomain (t : ℝ) (ht : 0 ≤ t)
    (f : H) : FormDomain (sqrtCLM t ht f) := by
  have hs : Summable (fun n : ℕ => (1 / 2 : ℝ) * (f n)^2) :=
    (hilbert_squareSummable f).mul_left (1 / 2 : ℝ)
  exact Summable.of_nonneg_of_le
    (fun n => by positivity)
    (sqrtCLM_formEnergy_term_le_half t ht f) hs

/-- The uniform form-energy bound is derived from a summable majorant,
not imported as an assumption. This removes finite Galerkin cutoff. -/
theorem sqrtCLM_formEnergy_le_half (t : ℝ) (ht : 0 ≤ t)
    (f : H) :
    formEnergy (sqrtCLM t ht f) ≤
      (1 / 2 : ℝ) * ‖f‖^2 := by
  have hs : Summable (fun n : ℕ => (1 / 2 : ℝ) * (f n)^2) :=
    (hilbert_squareSummable f).mul_left (1 / 2 : ℝ)
  calc
    formEnergy (sqrtCLM t ht f) ≤
        ∑' n : ℕ, (1 / 2 : ℝ) * (f n)^2 :=
      (sqrtCLM_mem_formDomain t ht f).tsum_le_tsum
        (sqrtCLM_formEnergy_term_le_half t ht f) hs
    _ = (1 / 2 : ℝ) * ‖f‖^2 := by
      rw [tsum_mul_left, ← norm_sq_eq_energy f]

/-- Unbounded-frequency Green positivity gives 1/2-coercivity of
the literal complete Hilbert ℓ² symmetric conjugate for EVERY t>=0,
without making N into an everywhere-defined bounded operator. -/
theorem sqrtGreen_half_coercive (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) (f : H) :
    (1 / 2 : ℝ) * ‖f‖^2 ≤
      ⟪symmetricConjugate (sqrtCLM t ht) Q f, f⟫_ℝ := by
  have hPositive := hGreen (sqrtCLM t ht f)
    (sqrtCLM_mem_formDomain t ht f)
  have hBound := sqrtCLM_formEnergy_le_half t ht f
  rw [symmetricConjugate_quadratic]
  linarith

/-- Lax-Milgram gives an actual complete-Hilbert inverse for the
infinite Fourier symmetric conjugate, with Green positivity required
only on the precise unbounded frequency FORM DOMAIN. -/
noncomputable def sqrtGreenHilbertEquiv (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) :
    H ≃L[ℝ] H :=
  (hilbertForm_isCoercive
    (symmetricConjugate (sqrtCLM t ht) Q)
    (sqrtGreen_half_coercive t ht Q hGreen)).continuousLinearEquivOfBilin

theorem sqrtGreenHilbertEquiv_apply (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) (f : H) :
    sqrtGreenHilbertEquiv t ht Q hGreen f =
      symmetricConjugate (sqrtCLM t ht) Q f := by
  change InnerProductSpace.continuousLinearMapOfBilin
    (hilbertForm (symmetricConjugate (sqrtCLM t ht) Q)) f =
      symmetricConjugate (sqrtCLM t ht) Q f
  exact hilbertForm_representation _ _

end ArithCoh.Archimedean.WentworthFourierGreen

end
