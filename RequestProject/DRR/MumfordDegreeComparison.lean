module

public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma1
public import Mathlib.Tactic

/-!
# Arithmetic degree for a fixed generic section, including the norm-defect sign

For a fixed nonzero rational section transported through an actual comparison,
the finite-prime contributions are its orders and the archimedean contributions
are the logarithms of its norms. The comparison scalar has been absorbed into
the transported target norm.

These lemmas provide the arithmetic-degree algebra. They do not construct the
canonical generic Mumford comparison, its local orders, or the geometric
Quillen/Faltings metrics. In particular, the isometry and order hypotheses
in the final two results remain geometric obligations.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open ArithCoh.Archimedean

namespace ArithCoh.DRR.Isometry

variable {P A : Type*} [Fintype P] [Fintype A]

/-- Finite-support arithmetic degree of a metrized line in a fixed nonzero
rational trivialization. The local weights specialize to log norm primes. -/
def arithDegreeFromSection
    (ord : P → ℤ) (localWeight : P → ℝ)
    (arch : A → M5MetrizedLine) : ℝ :=
  (∑ p : P, (ord p : ℝ) * localWeight p) -
    (∑ σ : A, Real.log (arch σ).genNorm)

/-- The existing norm-defect convention is minus the logarithmic norm
ratio, not plus. -/
theorem archNormDefect_sign (L₁ L₂ : M5MetrizedLine) :
    Real.log L₂.genNorm - Real.log L₁.genNorm =
      -m5NormDefect L₁ L₂ 1 := by
  have h₁ : L₁.genNorm ≠ 0 := ne_of_gt L₁.genNorm_pos
  have h₂ : L₂.genNorm ≠ 0 := ne_of_gt L₂.genNorm_pos
  simp only [m5NormDefect, norm_one, one_mul, neg_neg]
  exact (Real.log_div h₂ h₁).symm

/-- Exact difference of fixed-section arithmetic degrees: finite divisor
difference MINUS the sum of the archimedean defects. -/
theorem arithDegreeFromSection_difference
    (ord₁ ord₂ : P → ℤ) (localWeight : P → ℝ)
    (arch₁ arch₂ : A → M5MetrizedLine) :
    arithDegreeFromSection ord₁ localWeight arch₁ -
        arithDegreeFromSection ord₂ localWeight arch₂ =
      (∑ p : P, ((ord₁ p - ord₂ p : ℤ) : ℝ) * localWeight p) -
        (∑ σ : A, m5NormDefect (arch₁ σ) (arch₂ σ) 1) := by
  have hfinite :
      (∑ p : P, (ord₁ p : ℝ) * localWeight p) -
        (∑ p : P, (ord₂ p : ℝ) * localWeight p) =
          (∑ p : P, ((ord₁ p - ord₂ p : ℤ) : ℝ) * localWeight p) := by
    rw [← Finset.sum_sub_distrib]
    simp only [Int.cast_sub, sub_mul]
  have harch :
      (∑ σ : A, Real.log (arch₂ σ).genNorm) -
        (∑ σ : A, Real.log (arch₁ σ).genNorm) =
          -(∑ σ : A, m5NormDefect (arch₁ σ) (arch₂ σ) 1) := by
    rw [← Finset.sum_sub_distrib]
    calc
      (∑ σ : A, Real.log (arch₂ σ).genNorm - Real.log (arch₁ σ).genNorm) =
          (∑ σ : A, -m5NormDefect (arch₁ σ) (arch₂ σ) 1) := by
        apply Finset.sum_congr rfl
        intro σ hσ
        exact archNormDefect_sign (arch₁ σ) (arch₂ σ)
      _ = -(∑ σ : A, m5NormDefect (arch₁ σ) (arch₂ σ) 1) := by
        rw [Finset.sum_neg_distrib]
  unfold arithDegreeFromSection
  calc
    (∑ p : P, (ord₁ p : ℝ) * localWeight p) -
          (∑ σ : A, Real.log (arch₁ σ).genNorm) -
          ((∑ p : P, (ord₂ p : ℝ) * localWeight p) -
           (∑ σ : A, Real.log (arch₂ σ).genNorm)) =
        ((∑ p : P, (ord₁ p : ℝ) * localWeight p) -
          (∑ p : P, (ord₂ p : ℝ) * localWeight p)) +
        ((∑ σ : A, Real.log (arch₂ σ).genNorm) -
          (∑ σ : A, Real.log (arch₁ σ).genNorm)) := by ring
    _ = (∑ p : P, ((ord₁ p - ord₂ p : ℤ) : ℝ) * localWeight p) -
          (∑ σ : A, m5NormDefect (arch₁ σ) (arch₂ σ) 1) := by
      rw [hfinite, harch]
      ring

/-- Degree comparison under the finite local-order identity for the
actual (unconstructed here) generic Mumford section. -/
theorem arithDegree_mumford_formula
    (ordLam12 ordPair delta : P → ℤ) (localWeight : P → ℝ)
    (archLam12 archPair : A → M5MetrizedLine)
    (hOrders : ∀ p, ordLam12 p = ordPair p + delta p) :
    arithDegreeFromSection ordLam12 localWeight archLam12 =
      arithDegreeFromSection ordPair localWeight archPair +
        (∑ p : P, (delta p : ℝ) * localWeight p) -
        (∑ σ : A, m5NormDefect (archLam12 σ) (archPair σ) 1) := by
  have hlocal :
      (∑ p : P, ((ordLam12 p - ordPair p : ℤ) : ℝ) * localWeight p) =
        (∑ p : P, (delta p : ℝ) * localWeight p) := by
    apply Finset.sum_congr rfl
    intro p hp
    have h : ordLam12 p - ordPair p = delta p := by
      rw [hOrders p]
      ring
    rw [h]
  have h := arithDegreeFromSection_difference
    ordLam12 ordPair localWeight archLam12 archPair
  calc
    arithDegreeFromSection ordLam12 localWeight archLam12 =
        arithDegreeFromSection ordPair localWeight archPair +
          (arithDegreeFromSection ordLam12 localWeight archLam12 -
           arithDegreeFromSection ordPair localWeight archPair) := by ring
    _ = _ := by
      rw [h, hlocal]
      ring

/-- If the *geometric* metrized comparison is an isometry at all
archimedean embeddings, the defect term vanishes. This only consumes
the isometry hypothesis; it does not construct the metrics. -/
theorem arithDegree_mumford_of_isometry
    (ordLam12 ordPair delta : P → ℤ) (localWeight : P → ℝ)
    (archLam12 archPair : A → M5MetrizedLine)
    (hOrders : ∀ p, ordLam12 p = ordPair p + delta p)
    (hIso : ∀ σ, m5NormDefect (archLam12 σ) (archPair σ) 1 = 0) :
    arithDegreeFromSection ordLam12 localWeight archLam12 =
      arithDegreeFromSection ordPair localWeight archPair +
        (∑ p : P, (delta p : ℝ) * localWeight p) := by
  calc
    arithDegreeFromSection ordLam12 localWeight archLam12 =
        arithDegreeFromSection ordPair localWeight archPair +
          (∑ p : P, (delta p : ℝ) * localWeight p) -
          (∑ σ : A, m5NormDefect (archLam12 σ) (archPair σ) 1) :=
      arithDegree_mumford_formula ordLam12 ordPair delta localWeight
        archLam12 archPair hOrders
    _ = _ := by simp [hIso]

end ArithCoh.DRR.Isometry
