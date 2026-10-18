module

public import RequestProject.Jorgenson.ForwardPlumbingParameter
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Jorgenson forward: coercivity and coefficientwise period perturbations

The real quadratic form of the imaginary part of the plumbing MODEL has
an explicit positive margin, even when its off-diagonal period is nonzero.
A small perturbation of the three matrix entries retains half the margin.
These are concrete real-algebra estimates, not a hidden period-map or
infinite theta stability axiom. The original geometric plumbing asymptotic
remains a separate obligation.

Source-level proofs; this authoring runtime has no Lean binary.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- The imaginary quadratic form of the genus-two Schur block. -/
def modelImagQuadratic (a d κ m n : ℝ) : ℝ :=
  a * (m + d * n) ^ 2 + κ * n ^ 2

/-- Elementary reverse change of coordinates. -/
theorem coordinate_norm_le_schur_coordinates (d m n : ℝ) :
    m ^ 2 + n ^ 2 ≤ 2 * (m + d * n) ^ 2 + (1 + 2 * d ^ 2) * n ^ 2 := by
  nlinarith [sq_nonneg (m + 2 * d * n)]

/-- A real coercivity lower bound, parameterized only by coefficient inequalities. -/
theorem modelImagQuadratic_lower (a d κ lam m n : ℝ)
    (hlam : 0 ≤ lam) (ha : 2 * lam ≤ a)
    (hκ : (1 + 2 * d ^ 2) * lam ≤ κ) :
    lam * (m ^ 2 + n ^ 2) ≤ modelImagQuadratic a d κ m n := by
  have hs := coordinate_norm_le_schur_coordinates d m n
  have hscaled := mul_le_mul_of_nonneg_left hs hlam
  have ha' : 0 ≤ a - 2 * lam := sub_nonneg.mpr ha
  have hκ' : 0 ≤ κ - (1 + 2 * d ^ 2) * lam := sub_nonneg.mpr hκ
  have hx := mul_nonneg ha' (sq_nonneg (m + d * n))
  have hy := mul_nonneg hκ' (sq_nonneg n)
  unfold modelImagQuadratic
  nlinarith [hscaled, hx, hy]

/-- Constructive positive spectral margin for the unperturbed Schur block. -/
def modelSpectralMargin (a d κ : ℝ) : ℝ :=
  a * κ / (2 * κ + a * (1 + 2 * d ^ 2))

theorem modelSpectralMargin_pos (a d κ : ℝ)
    (ha : 0 < a) (hκ : 0 < κ) :
    0 < modelSpectralMargin a d κ := by
  unfold modelSpectralMargin
  have hd : 0 < 1 + 2 * d ^ 2 := by positivity
  exact div_pos (mul_pos ha hκ) (add_pos (mul_pos (by norm_num) hκ) (mul_pos ha hd))

theorem modelSpectralMargin_two_le (a d κ : ℝ)
    (ha : 0 < a) (hκ : 0 < κ) :
    2 * modelSpectralMargin a d κ ≤ a := by
  let D : ℝ := 2 * κ + a * (1 + 2 * d ^ 2)
  have hD : 0 < D := by dsimp [D]; positivity
  have hn : 0 ≤ a ^ 2 * (1 + 2 * d ^ 2) := by positivity
  have h : (2 * a * κ) / D ≤ a := by
    apply (div_le_iff₀ hD).mpr
    dsimp [D]
    nlinarith [hn]
  convert h using 1 <;> unfold modelSpectralMargin D <;> ring

theorem modelSpectralMargin_transverse_le (a d κ : ℝ)
    (ha : 0 < a) (hκ : 0 < κ) :
    (1 + 2 * d ^ 2) * modelSpectralMargin a d κ ≤ κ := by
  let D : ℝ := 2 * κ + a * (1 + 2 * d ^ 2)
  have hD : 0 < D := by dsimp [D]; positivity
  have h : ((1 + 2 * d ^ 2) * a * κ) / D ≤ κ := by
    apply (div_le_iff₀ hD).mpr
    dsimp [D]
    nlinarith [sq_nonneg κ]
  convert h using 1 <;> unfold modelSpectralMargin D <;> ring

/-- The margin is computed from the ACTUAL Schur coefficients. -/
theorem modelImagQuadratic_spectral_lower (a d κ m n : ℝ)
    (ha : 0 < a) (hκ : 0 < κ) :
    modelSpectralMargin a d κ * (m ^ 2 + n ^ 2) ≤
      modelImagQuadratic a d κ m n :=
  modelImagQuadratic_lower a d κ (modelSpectralMargin a d κ) m n
    (modelSpectralMargin_pos a d κ ha hκ).le
    (modelSpectralMargin_two_le a d κ ha hκ)
    (modelSpectralMargin_transverse_le a d κ ha hκ)

/-- An entrywise imaginary part perturbation of a symmetric period matrix. -/
def imaginaryPerturbQuadratic (r s t m n : ℝ) : ℝ :=
  r * m ^ 2 + 2 * s * m * n + t * n ^ 2

/-- The off-diagonal term is controlled by the Euclidean norm squared. -/
theorem abs_two_mul_le_sq_add_sq (m n : ℝ) :
    |2 * m * n| ≤ m ^ 2 + n ^ 2 := by
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (m + n)]
  · nlinarith [sq_nonneg (m - n)]

/-- Uniform coefficientwise error implies a quadratic-form error. -/
theorem imaginaryPerturbQuadratic_abs_le (δ r s t m n : ℝ)
    (hδ : 0 ≤ δ) (hr : |r| ≤ δ) (hs : |s| ≤ δ)
    (ht : |t| ≤ δ) :
    |imaginaryPerturbQuadratic r s t m n| ≤
      2 * δ * (m ^ 2 + n ^ 2) := by
  have hr' : |r * m ^ 2| ≤ δ * m ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg m)]
    exact mul_le_mul_of_nonneg_right hr (sq_nonneg m)
  have ht' : |t * n ^ 2| ≤ δ * n ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg n)]
    exact mul_le_mul_of_nonneg_right ht (sq_nonneg n)
  have hs' : |2 * s * m * n| ≤ δ * (m ^ 2 + n ^ 2) := by
    calc
      |2 * s * m * n| = |s| * |2 * m * n| := by
        rw [show 2 * s * m * n = s * (2 * m * n) by ring, abs_mul]
      _ ≤ δ * |2 * m * n| :=
        mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ ≤ δ * (m ^ 2 + n ^ 2) :=
        mul_le_mul_of_nonneg_left (abs_two_mul_le_sq_add_sq m n) hδ
  unfold imaginaryPerturbQuadratic
  calc
    |r * m ^ 2 + 2 * s * m * n + t * n ^ 2| ≤
        (|r * m ^ 2| + |2 * s * m * n|) + |t * n ^ 2| := by
      exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ δ * m ^ 2 + δ * (m ^ 2 + n ^ 2) + δ * n ^ 2 := by
      exact add_le_add (add_le_add hr' hs') ht'
    _ = 2 * δ * (m ^ 2 + n ^ 2) := by ring

/-- Full perturbed imaginary quadratic form. -/
def perturbedImagQuadratic (a d κ r s t m n : ℝ) : ℝ :=
  modelImagQuadratic a d κ m n + imaginaryPerturbQuadratic r s t m n

/-- Perturbing all three imaginary entries by at most lam/4 retains lam/2. -/
theorem perturbedImagQuadratic_lower (a d κ lam δ r s t m n : ℝ)
    (hlam : 0 ≤ lam) (ha : 2 * lam ≤ a)
    (hκ : (1 + 2 * d ^ 2) * lam ≤ κ)
    (hδ : 0 ≤ δ) (hsmall : 4 * δ ≤ lam)
    (hr : |r| ≤ δ) (hs : |s| ≤ δ) (ht : |t| ≤ δ) :
    (lam / 2) * (m ^ 2 + n ^ 2) ≤
      perturbedImagQuadratic a d κ r s t m n := by
  have hbase := modelImagQuadratic_lower a d κ lam m n hlam ha hκ
  have herr := imaginaryPerturbQuadratic_abs_le δ r s t m n hδ hr hs ht
  have hnegative := (abs_le.mp herr).1
  have hsq : 0 ≤ m ^ 2 + n ^ 2 := add_nonneg (sq_nonneg m) (sq_nonneg n)
  have hcoef : 2 * δ ≤ lam / 2 := by linarith
  have hmon := mul_le_mul_of_nonneg_right hcoef hsq
  unfold perturbedImagQuadratic
  nlinarith [hbase, hnegative, hmon]

/-- Exact determinant of the imaginary period block after perturbing entries. -/
def perturbedImagDeterminant (a d κ r s t : ℝ) : ℝ :=
  (a + r) * (a * d ^ 2 + κ + t) - (a * d + s) ^ 2

/-- Exact effect on the determinant; essential before metric comparison. -/
theorem perturbedImagDeterminant_sub (a d κ r s t : ℝ) :
    perturbedImagDeterminant a d κ r s t - a * κ =
      a * t + (a * d ^ 2 + κ) * r - 2 * a * d * s + r * t - s ^ 2 := by
  unfold perturbedImagDeterminant
  ring

end ArithCoh.Jorgenson.ForwardThetaGaussian
