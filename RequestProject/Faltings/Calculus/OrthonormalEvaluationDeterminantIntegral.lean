module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Tactic.Ring

/-!
# The actual finite-family determinant integral is r!

ISOLATED, UNCOMPILED SOURCE CANDIDATE. No project H0, theta, Green or volume
structure is imported. For an orthonormal finite family of complex L2
functions on an actual sigma-finite measure space, prove integrability of the
squared evaluation determinant and that its product-measure integral is r!.

There is no determinant-integral premise. The proof expands the determinant,
uses existing finite-product Fubini and L2 Holder integrability, and cancels
off-diagonal permutation pairs by orthonormality. This is the source p.398
normalization, before the separate global line-frame/Hermitian identification.
The zero-dimensional case is included.
-/

set_option autoImplicit false
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {r : ℕ} (f : Fin r → X → ℂ)

local notation "ν" => Measure.pi (fun _ : Fin r => μ)
local notation "Perm" => Equiv.Perm (Fin r)

/-- Rows index sections and columns index independently integrated points.
Its transpose is the usual matrix (f_j(P_k)); determinants agree. -/
def finiteEvaluationDeterminant (p : Fin r → X) : ℂ :=
  Matrix.det (fun i j : Fin r => f i (p j))

private def evaluationPermutationPair
    (σ τ : Perm) (p : Fin r → X) : ℂ :=
  (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
    ∏ i : Fin r, star (f (σ i) (p i)) * f (τ i) (p i)

/-- Finite product Fubini plus the Kronecker orthogonality of the original
one-point integrals eliminates every unequal pair of permutations. -/
private theorem integral_evaluationPermutationPair
    (hOrtho : ∀ i j : Fin r,
      (∫ x, star (f i x) * f j x ∂μ) = if i = j then 1 else 0)
    (σ τ : Perm) :
    (∫ p, evaluationPermutationPair f σ τ p ∂ν) =
      if σ = τ then 1 else 0 := by
  classical
  have hDelta : (∏ i : Fin r, if σ i = τ i then (1 : ℂ) else 0) =
      if σ = τ then 1 else 0 := by
    by_cases h : σ = τ
    · subst τ
      simp
    · rw [if_neg h]
      have hNot : ¬ ∀ i : Fin r, σ i = τ i := fun hAll => h (Equiv.ext hAll)
      obtain ⟨i, hi⟩ := not_forall.mp hNot
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  unfold evaluationPermutationPair
  rw [integral_const_mul]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin r => μ)
    (fun (i : Fin r) (x : X) => star (f (σ i) x) * f (τ i) x)]
  simp_rw [hOrtho]
  rw [hDelta]
  by_cases h : σ = τ
  · subst τ
    simp only [if_true, mul_one]
    have hsignZ : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
      simpa only [Units.val_mul, Units.val_one] using
        congrArg (fun u : ℤˣ => (u : ℤ)) (Int.units_mul_self (Equiv.Perm.sign σ))
    simpa only [Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤ => (z : ℂ)) hsignZ
  · simp only [if_neg h, mul_zero]

private theorem evaluationPermutationPair_integrable
    (hPair : ∀ i j : Fin r, Integrable (fun x => star (f i x) * f j x) μ)
    (σ τ : Perm) :
    Integrable (evaluationPermutationPair f σ τ) ν := by
  exact (Integrable.fintype_prod (fun i : Fin r => hPair (σ i) (τ i))).const_mul _

private theorem finiteEvaluationDeterminant_star_mul
    (p : Fin r → X) :
    star (finiteEvaluationDeterminant f p) * finiteEvaluationDeterminant f p =
      ∑ σ : Perm, ∑ τ : Perm, evaluationPermutationPair f σ τ p := by
  classical
  simp only [finiteEvaluationDeterminant, Matrix.det_apply', star_sum, star_mul,
    star_prod, star_intCast, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  simp only [evaluationPermutationPair, Finset.prod_mul_distrib]
  ring

/-- General mixed-integrability form. Only the one-point Gram matrix is
specified; the full r-point determinant normalization is proved. -/
theorem finiteEvaluationDeterminant_normSq_integral_of_pairings
    (hPair : ∀ i j : Fin r, Integrable (fun x => star (f i x) * f j x) μ)
    (hOrtho : ∀ i j : Fin r,
      (∫ x, star (f i x) * f j x ∂μ) = if i = j then 1 else 0) :
    Integrable (fun p => Complex.normSq (finiteEvaluationDeterminant f p)) ν ∧
      (∫ p, Complex.normSq (finiteEvaluationDeterminant f p) ∂ν) =
        (Nat.factorial r : ℝ) := by
  classical
  have hPairInt (σ τ : Perm) : Integrable (evaluationPermutationPair f σ τ) ν :=
    evaluationPermutationPair_integrable μ f hPair σ τ
  have hInnerInt (σ : Perm) :
      Integrable (fun p => ∑ τ : Perm, evaluationPermutationPair f σ τ p) ν :=
    integrable_finset_sum Finset.univ (fun τ _ => hPairInt σ τ)
  have hSumInt :
      Integrable (fun p => ∑ σ : Perm, ∑ τ : Perm,
        evaluationPermutationPair f σ τ p) ν :=
    integrable_finset_sum Finset.univ (fun σ _ => hInnerInt σ)
  have hComplexInt : Integrable (fun p =>
      star (finiteEvaluationDeterminant f p) * finiteEvaluationDeterminant f p) ν :=
    hSumInt.congr (Eventually.of_forall fun p =>
      (finiteEvaluationDeterminant_star_mul f p).symm)
  have hComplex :
      (∫ p, star (finiteEvaluationDeterminant f p) *
        finiteEvaluationDeterminant f p ∂ν) = (Nat.factorial r : ℂ) := by
    calc
      _ = ∫ p, ∑ σ : Perm, ∑ τ : Perm, evaluationPermutationPair f σ τ p ∂ν :=
        integral_congr_ae (Eventually.of_forall (finiteEvaluationDeterminant_star_mul f))
      _ = ∑ σ : Perm, ∑ τ : Perm, ∫ p, evaluationPermutationPair f σ τ p ∂ν := by
        rw [integral_finset_sum Finset.univ (fun σ _ => hInnerInt σ)]
        apply Finset.sum_congr rfl
        intro σ _
        exact integral_finset_sum Finset.univ (fun τ _ => hPairInt σ τ)
      _ = ∑ σ : Perm, ∑ τ : Perm, if σ = τ then (1 : ℂ) else 0 := by
        simp_rw [integral_evaluationPermutationPair μ f hOrtho]
      _ = (Nat.factorial r : ℂ) := by
        simp [Fintype.card_perm]
  have hRe (z : ℂ) : (star z * z).re = Complex.normSq z := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  refine ⟨?_, ?_⟩
  · have hRealInt := hComplexInt.re
    change Integrable (fun p =>
      (star (finiteEvaluationDeterminant f p) * finiteEvaluationDeterminant f p).re) ν
      at hRealInt
    simpa only [hRe] using hRealInt
  · calc
      (∫ p, Complex.normSq (finiteEvaluationDeterminant f p) ∂ν) =
          ∫ p, (star (finiteEvaluationDeterminant f p) *
            finiteEvaluationDeterminant f p).re ∂ν := by
              apply integral_congr_ae
              exact Eventually.of_forall fun p => (hRe _).symm
      _ = (∫ p, star (finiteEvaluationDeterminant f p) *
            finiteEvaluationDeterminant f p ∂ν).re := integral_re hComplexInt
      _ = (Nat.factorial r : ℝ) := by rw [hComplex]; simp

/-- The source-ready L2 version: mixed-product integrability is deduced by
Holder from the actual MemLp hypotheses, rather than separately postulated. -/
theorem finiteEvaluationDeterminant_normSq_integral
    (hf : ∀ i : Fin r, MemLp (f i) 2 μ)
    (hOrtho : ∀ i j : Fin r,
      (∫ x, star (f i x) * f j x ∂μ) = if i = j then 1 else 0) :
    Integrable (fun p => Complex.normSq (finiteEvaluationDeterminant f p)) ν ∧
      (∫ p, Complex.normSq (finiteEvaluationDeterminant f p) ∂ν) =
        (Nat.factorial r : ℝ) := by
  apply finiteEvaluationDeterminant_normSq_integral_of_pairings μ f
  · intro i j
    simpa only [Pi.mul_apply, Pi.star_apply] using (hf i).star.integrable_mul (hf j)
  · exact hOrtho

end ArithCoh.Faltings.Calculus
