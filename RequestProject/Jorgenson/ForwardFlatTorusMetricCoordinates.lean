module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-!
# The literal complex-period coordinate map and its Euclidean pullback metric

UNCOMPILED CANDIDATE. This constructs the actual real-linear coordinate
isomorphism for the period a + i b, and computes its Euclidean norm and
inverse Gram matrix. Quotient descent and area normalization are separate.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Actual coordinate map for the complex periods 1 and a+i b. -/
def flatPeriodCoordinate (a b : ℝ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) + ((a : ℂ) + (b : ℂ) * Complex.I) * (p.2 : ℂ)

/-- Nonzero imaginary period gives a genuine continuous real-linear equivalence. -/
def flatPeriodCoordinateEquiv (a b : ℝ) (hb : b ≠ 0) : (ℝ × ℝ) ≃L[ℝ] ℂ where
  toFun := flatPeriodCoordinate a b
  invFun := fun z => (z.re - a * z.im / b, z.im / b)
  map_add' := by
    intro p q
    simp only [flatPeriodCoordinate, Prod.fst_add, Prod.snd_add, Complex.ofReal_add]
    ring
  map_smul' := by
    intro c p
    simp only [flatPeriodCoordinate, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Complex.ofReal_mul, Complex.real_smul, RingHom.id_apply]
    ring
  left_inv := by
    intro p
    apply Prod.ext <;>
      simp [flatPeriodCoordinate, Complex.mul_re, Complex.mul_im] <;>
      field_simp [hb] <;> ring
  right_inv := by
    intro z
    apply Complex.ext <;>
      simp [flatPeriodCoordinate, Complex.mul_re, Complex.mul_im] <;>
      field_simp [hb] <;> ring
  continuous_toFun := by
    unfold flatPeriodCoordinate
    fun_prop
  continuous_invFun := by fun_prop

/-- Literal Euclidean squared norm pulled back from the complex plane. -/
theorem flatPeriodCoordinate_norm_sq (a b : ℝ) (p : ℝ × ℝ) :
    ‖flatPeriodCoordinate a b p‖ ^ 2 =
      p.1 ^ 2 + 2 * a * p.1 * p.2 + (a ^ 2 + b ^ 2) * p.2 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [flatPeriodCoordinate, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- The Gram matrix obtained from that Euclidean pullback. -/
def flatPeriodGram (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, a; a, a ^ 2 + b ^ 2]

/-- Its determinant is the squared imaginary period. -/
theorem flatPeriodGram_det (a b : ℝ) :
    (flatPeriodGram a b).det = b ^ 2 := by
  simp [flatPeriodGram, Matrix.det_fin_two]
  ring

/-- The inverse coefficient matrix, proved against the actual Gram matrix. -/
theorem flatPeriodGram_mul_inverse (a b : ℝ) (hb : b ≠ 0) :
    flatPeriodGram a b *
      ((b ^ 2)⁻¹ • (!![a ^ 2 + b ^ 2, -a; -a, 1] : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flatPeriodGram, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hb] <;> ring

end ArithCoh.Jorgenson.ForwardFlatTorus
