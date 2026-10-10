module

public import RequestProject.Archimedean.L2DiagonalOperator
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! New reconstruction, 2026-10-09; requires fresh Lean validation.
The literal spectral heat multiplier of a Hilbert basis and nonnegative
eigenvalues. It is constructed on the original Hilbert carrier by conjugating
the proved bounded coordinate multiplier. -/

@[expose] public noncomputable section

open scoped NNReal

namespace ArithCoh.Archimedean

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (b : HilbertBasis ι ℂ E)

def hilbertBasisDiagonalOperator (m : ι → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ i, ‖m i‖ ≤ M) : E →L[ℂ] E :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((l2DiagonalOperator m hM hm).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem hilbertBasisDiagonalOperator_repr (m : ι → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ i, ‖m i‖ ≤ M) (f : E) (i : ι) :
    b.repr (hilbertBasisDiagonalOperator b m hM hm f) i = m i * b.repr f i := by
  change b.repr (b.repr.symm (l2DiagonalOperator m hM hm (b.repr f))) i = _
  rw [b.repr.apply_symm_apply]
  rfl

theorem hilbertBasisDiagonalOperator_norm_apply_le (m : ι → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ i, ‖m i‖ ≤ M) (f : E) :
    ‖hilbertBasisDiagonalOperator b m hM hm f‖ ≤ M * ‖f‖ := by
  change ‖b.repr.symm (l2DiagonalOperator m hM hm (b.repr f))‖ ≤ _
  rw [b.repr.symm.norm_map]
  simpa only [b.repr.norm_map] using l2DiagonalValue_norm_le m hM hm (b.repr f)

variable (eigenvalue : ι → ℝ) (hEigenvalue : ∀ i, 0 ≤ eigenvalue i)

include hEigenvalue in
theorem hilbertBasisHeatMultiplier_norm_le (t : ℝ≥0) (i : ι) :
    ‖(Real.exp (-(t : ℝ) * eigenvalue i) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.property) (hEigenvalue i))

def hilbertBasisDiagonalHeat (t : ℝ≥0) : E →L[ℂ] E :=
  hilbertBasisDiagonalOperator b (fun i => (Real.exp (-(t : ℝ) * eigenvalue i) : ℂ)) zero_le_one
    (hilbertBasisHeatMultiplier_norm_le eigenvalue hEigenvalue t)

theorem hilbertBasisDiagonalHeat_repr (t : ℝ≥0) (f : E) (i : ι) :
    b.repr (hilbertBasisDiagonalHeat b eigenvalue hEigenvalue t f) i =
      (Real.exp (-(t : ℝ) * eigenvalue i) : ℂ) * b.repr f i :=
  hilbertBasisDiagonalOperator_repr b _ zero_le_one (hilbertBasisHeatMultiplier_norm_le eigenvalue hEigenvalue t) f i

theorem hilbertBasisDiagonalHeat_norm_apply_le (t : ℝ≥0) (f : E) :
    ‖hilbertBasisDiagonalHeat b eigenvalue hEigenvalue t f‖ ≤ ‖f‖ := by
  simpa only [one_mul] using hilbertBasisDiagonalOperator_norm_apply_le b _ zero_le_one
    (hilbertBasisHeatMultiplier_norm_le eigenvalue hEigenvalue t) f

theorem hilbertBasisDiagonalHeat_norm_le (t : ℝ≥0) :
    ‖hilbertBasisDiagonalHeat b eigenvalue hEigenvalue t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using hilbertBasisDiagonalHeat_norm_apply_le b eigenvalue hEigenvalue t f

@[simp] theorem hilbertBasisDiagonalHeat_zero :
    hilbertBasisDiagonalHeat b eigenvalue hEigenvalue 0 = ContinuousLinearMap.id ℂ E := by
  apply ContinuousLinearMap.ext
  intro f
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [hilbertBasisDiagonalHeat_repr]
  simp

theorem hilbertBasisDiagonalHeat_add (s t : ℝ≥0) :
    hilbertBasisDiagonalHeat b eigenvalue hEigenvalue (s + t) =
      (hilbertBasisDiagonalHeat b eigenvalue hEigenvalue s).comp (hilbertBasisDiagonalHeat b eigenvalue hEigenvalue t) := by
  apply ContinuousLinearMap.ext
  intro f
  apply b.repr.injective
  apply lp.ext
  funext i
  change b.repr (hilbertBasisDiagonalHeat b eigenvalue hEigenvalue (s + t) f) i =
    b.repr (hilbertBasisDiagonalHeat b eigenvalue hEigenvalue s (hilbertBasisDiagonalHeat b eigenvalue hEigenvalue t f)) i
  rw [hilbertBasisDiagonalHeat_repr, hilbertBasisDiagonalHeat_repr, hilbertBasisDiagonalHeat_repr]
  have he : -((s + t : ℝ≥0) : ℝ) * eigenvalue i = -(s : ℝ) * eigenvalue i + -(t : ℝ) * eigenvalue i := by
    push_cast
    ring
  rw [he, Real.exp_add, Complex.ofReal_mul, mul_assoc]

end ArithCoh.Archimedean
