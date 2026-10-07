module
public import RequestProject.Parshin.PrymIndependent.HermitianPresentation
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology

namespace ArithCoh.Parshin.PrymOneNodeMetric

/-- Tensor-quotient Gram coordinates in `(u²,uv,v²)`, with
`uv=(u⊗v+v⊗u)/2`. The input is an actual supplied two-dimensional Gram matrix. -/
def symmetricSquareGram (H : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![H 0 0 ^ 2, H 0 0 * H 0 1, H 0 1 ^ 2;
     H 0 0 * H 1 0, (H 0 0 * H 1 1 + H 0 1 * H 1 0) / 2, H 0 1 * H 1 1;
     H 1 0 ^ 2, H 1 0 * H 1 1, H 1 1 ^ 2]

/-- Exact metric normalization, without assuming the basis orthogonal. -/
theorem symmetricSquareGram_det (H : Matrix (Fin 2) (Fin 2) ℂ) :
    (symmetricSquareGram H).det = H.det ^ 3 / 2 := by
  simp [symmetricSquareGram, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  ring

theorem symmetricSquareGram_one :
    symmetricSquareGram (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![1,1/2,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symmetricSquareGram,Matrix.diagonal]

def hodgeScale (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(r : ℂ),1]

def squareScale (r : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![((r : ℂ)^2),(r : ℂ),1]

/-- Squaring the residue direction doubles its Hodge metric weight. -/
theorem symmetricSquareGram_scale (r : ℝ) (H : Matrix (Fin 2) (Fin 2) ℂ) :
    symmetricSquareGram (hodgeScale r * H * hodgeScale r) =
      squareScale r * symmetricSquareGram H * squareScale r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmetricSquareGram,hodgeScale,squareScale,Matrix.diagonal_mul,
      Matrix.mul_diagonal] <;> ring

theorem symmetricSquareGram_diagonal (k h : ℝ) :
    symmetricSquareGram (Matrix.diagonal ![(k : ℂ),(h : ℂ)]) =
      Matrix.diagonal ![((k^2 : ℝ) : ℂ),((k*h/2 : ℝ) : ℂ),((h^2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmetricSquareGram,Matrix.diagonal]

theorem symmetricSquareGram_continuous : Continuous symmetricSquareGram := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [symmetricSquareGram] <;> fun_prop

/-- Matrix inversion is continuous at a nonsingular limit. -/
theorem matrix_inverse_tendsto {X : Type*} {l : Filter X} {n : ℕ}
    (G : X → Matrix (Fin n) (Fin n) ℂ) (G₀ : Matrix (Fin n) (Fin n) ℂ)
    (hG : Tendsto G l (𝓝 G₀)) (hunit : IsUnit G₀) :
    Tendsto (fun x => (G x)⁻¹) l (𝓝 G₀⁻¹) := by
  have hd : G₀.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hc : ContinuousAt Ring.inverse G₀.det := by
    simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ hd)
  exact (continuousAt_matrix_inv G₀ hc).tendsto.comp hG

theorem square_limit_posDef (k h : ℝ) (hk : 0 < k) (hh : 0 < h) :
    (Matrix.diagonal ![((k^2 : ℝ) : ℂ),((k*h/2 : ℝ) : ℂ),((h^2 : ℝ) : ℂ)]).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i
  · exact RCLike.pos_iff.mpr
      ⟨by simpa only [← Complex.ofReal_pow,Complex.ofReal_re] using sq_pos_of_pos hk,
       by rfl⟩
  · exact RCLike.pos_iff.mpr
      ⟨by simpa using div_pos (mul_pos hk hh) (by norm_num : (0:ℝ)<2), by simp⟩
  · exact RCLike.pos_iff.mpr
      ⟨by simpa only [← Complex.ofReal_pow,Complex.ofReal_re] using sq_pos_of_pos hh,
       by rfl⟩

/-- The input is the normalized Hodge Gram limit supplied by plumbing,
not a quotient-determinant asymptotic. Arbitrary bounded cross terms may occur. -/
theorem normalized_square_gram_limit {X : Type*} {l : Filter X}
    (H : X → Matrix (Fin 2) (Fin 2) ℂ) (r : X → ℝ) (k h : ℝ)
    (hH : Tendsto (fun x => hodgeScale (r x) * H x * hodgeScale (r x)) l
      (𝓝 (Matrix.diagonal ![(k : ℂ),(h : ℂ)]))) :
    Tendsto (fun x => squareScale (r x) * symmetricSquareGram (H x) * squareScale (r x)) l
      (𝓝 (Matrix.diagonal ![((k^2 : ℝ) : ℂ),((k*h/2 : ℝ) : ℂ),((h^2 : ℝ) : ℂ)])) := by
  simpa only [Function.comp_def,symmetricSquareGram_scale,symmetricSquareGram_diagonal] using
    symmetricSquareGram_continuous.continuousAt.tendsto.comp hH

/-- Invert the normalized symmetric-square Gram limit; the nonzero limit is
proved positive from the two positive component coefficients. -/
theorem normalized_square_inverse_limit {X : Type*} {l : Filter X}
    (H : X → Matrix (Fin 2) (Fin 2) ℂ) (r : X → ℝ) (k h : ℝ)
    (hk : 0 < k) (hh : 0 < h)
    (hH : Tendsto (fun x => hodgeScale (r x) * H x * hodgeScale (r x)) l
      (𝓝 (Matrix.diagonal ![(k : ℂ),(h : ℂ)]))) :
    Tendsto (fun x => (squareScale (r x) * symmetricSquareGram (H x) * squareScale (r x))⁻¹) l
      (𝓝 (Matrix.diagonal ![((k^2 : ℝ) : ℂ),((k*h/2 : ℝ) : ℂ),((h^2 : ℝ) : ℂ)])⁻¹) :=
  matrix_inverse_tendsto _ _ (normalized_square_gram_limit H r k h hH)
    (square_limit_posDef k h hk hh).isUnit

end ArithCoh.Parshin.PrymOneNodeMetric
