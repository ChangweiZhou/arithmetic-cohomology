import RequestProject.Parshin.PrymKernelComparison.QuotientMetric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open scoped ComplexOrder
open Matrix

namespace ArithCoh.Parshin.PrymKernelTests

/-!
This test fixes an actual split integral projection and varies its positive
Hermitian source and reference-target metrics. The kernel metric is always
the actual pullback. All logarithmic costs are computed from Gram
determinants, not from prescribed arithmetic degrees. Arbitrary metrics can
make the combined rank-balanced budget unbounded. No assertion is made that
these metrics arise from Prym Hodge bundles or arithmetic curves.
-/

section IntegralProjection
variable (R : Type*) [CommRing R] (r s : ℕ)

def splitProjection : Matrix (Fin r) (Fin r ⊕ Fin s) R :=
  Matrix.fromCols 1 0

def splitSection : Matrix (Fin r ⊕ Fin s) (Fin r) R :=
  Matrix.fromRows 1 0

def splitKernelInclusion : Matrix (Fin r ⊕ Fin s) (Fin s) R :=
  Matrix.fromRows 0 1

theorem split_projection_section :
    splitProjection R r s * splitSection R r s = 1 := by
  simp [splitProjection, splitSection, Matrix.fromCols_mul_fromRows]

/-- The section and actual kernel coordinates form the original integral
source frame, so the determinant comparison introduces no finite index. -/
theorem split_determinant_frame :
    Matrix.fromCols (splitSection R r s) (splitKernelInclusion R r s) = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [splitSection, splitKernelInclusion, Matrix.fromCols,
      Matrix.fromRows, Matrix.one_apply]

theorem split_determinant_frame_det :
    (Matrix.fromCols (splitSection R r s) (splitKernelInclusion R r s)).det = 1 := by
  rw [split_determinant_frame, Matrix.det_one]

theorem split_projection_mulVec (x : Fin r ⊕ Fin s → R) :
    (splitProjection R r s).mulVec x = x ∘ Sum.inl := by
  simp [splitProjection]

theorem split_projection_surjective :
    Function.Surjective (splitProjection R r s).mulVec := by
  intro y
  refine ⟨Sum.elim y 0, ?_⟩
  simp [split_projection_mulVec]

theorem split_projection_range :
    LinearMap.range (splitProjection R r s).mulVecLin = ⊤ :=
  LinearMap.range_eq_top.mpr (split_projection_surjective R r s)

/-- The finite cokernel vanishes over every commutative ring, including
over the integers and over discrete valuation rings. -/
theorem split_projection_cokernel_length :
    Module.length R ((Fin r → R) ⧸
      LinearMap.range (splitProjection R r s).mulVecLin) = 0 := by
  rw [split_projection_range]
  exact Module.length_eq_zero

/-- The kernel is classified from the actual projection equation. -/
def splitKernelCoordinates : (Fin s → R) ≃ₗ[R]
    LinearMap.ker (splitProjection R r s).mulVecLin where
  toFun w := ⟨Sum.elim 0 w, by simp [split_projection_mulVec]⟩
  invFun z := z.val ∘ Sum.inr
  left_inv w := rfl
  right_inv z := by
    apply Subtype.ext
    have hz : z.val ∘ Sum.inl = 0 := by
      simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply,
        split_projection_mulVec] using z.property
    funext i
    rcases i with i | i
    · exact (congrFun hz i).symm
    · rfl
  map_add' w w' := by apply Subtype.ext; ext i; cases i <;> simp
  map_smul' a w := by apply Subtype.ext; ext i; cases i <;> simp

theorem split_kernel_inclusion_coordinates (w : Fin s → R) :
    (splitKernelInclusion R r s).mulVec w =
      (splitKernelCoordinates R r s w).val := by
  simp [splitKernelInclusion, splitKernelCoordinates]

end IntegralProjection

/-- A prescribed scalar positive Hermitian Gram matrix. -/
def scaledGram (n : ℕ) (a : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun _ => (a : ℂ))

def splitSourceGram (r s : ℕ) (u v : ℝ) :
    Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ :=
  Matrix.fromBlocks (scaledGram r u) 0 0 (scaledGram s v)

theorem scaledGram_posDef (n : ℕ) (a : ℝ) (ha : 0 < a) :
    (scaledGram n a).PosDef :=
  Matrix.PosDef.diagonal (fun _ => Complex.zero_lt_real.mpr ha)

theorem splitSourceGram_posDef (r s : ℕ) (u v : ℝ)
    (hu : 0 < u) (hv : 0 < v) : (splitSourceGram r s u v).PosDef := by
  have hd : splitSourceGram r s u v =
      Matrix.diagonal (Sum.elim (fun _ : Fin r => (u : ℂ))
        (fun _ : Fin s => (v : ℂ))) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [splitSourceGram, scaledGram, Matrix.fromBlocks, Matrix.diagonal]
  rw [hd]
  apply Matrix.PosDef.diagonal
  intro i
  cases i
  · exact Complex.zero_lt_real.mpr hu
  · exact Complex.zero_lt_real.mpr hv

/-- The kernel Gram is a pullback along the classified actual kernel
inclusion, so it cannot be varied independently of the source Gram. -/
theorem split_kernel_gram (r s : ℕ) (u v : ℝ) :
    (splitKernelInclusion ℂ r s).conjTranspose * splitSourceGram r s u v *
      splitKernelInclusion ℂ r s = scaledGram s v := by
  simp [splitKernelInclusion, splitSourceGram,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]

theorem split_section_gram (r s : ℕ) (u v : ℝ) :
    (splitSection ℂ r s).conjTranspose * splitSourceGram r s u v *
      splitSection ℂ r s = scaledGram r u := by
  simp [splitSection, splitSourceGram,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]

/-- Source-energy splitting proves that the section realizes the least
energy of every lift. The quotient metric is therefore the first block. -/
theorem split_energy_decomposition (r s : ℕ) (u v : ℝ)
    (x : Fin r ⊕ Fin s → ℂ) :
    (star x ⬝ᵥ (splitSourceGram r s u v *ᵥ x)).re =
      (star (x ∘ Sum.inl) ⬝ᵥ (scaledGram r u *ᵥ (x ∘ Sum.inl))).re +
      (star (x ∘ Sum.inr) ⬝ᵥ (scaledGram s v *ᵥ (x ∘ Sum.inr))).re := by
  have hx : star x = Sum.elim (star (x ∘ Sum.inl)) (star (x ∘ Sum.inr)) := by
    ext i; cases i <;> rfl
  rw [hx]
  simp [splitSourceGram, Matrix.fromBlocks_mulVec,
    sumElim_dotProduct_sumElim]

theorem split_quotient_minimum (r s : ℕ) (u v : ℝ) (hv : 0 < v)
    (y : Fin r → ℂ) (x : Fin r ⊕ Fin s → ℂ)
    (hx : (splitProjection ℂ r s).mulVec x = y) :
    (star y ⬝ᵥ (scaledGram r u *ᵥ y)).re ≤
      (star x ⬝ᵥ (splitSourceGram r s u v *ᵥ x)).re := by
  have hxy : x ∘ Sum.inl = y := by
    simpa only [split_projection_mulVec] using hx
  rw [split_energy_decomposition, hxy]
  have hn : 0 ≤
      (star (x ∘ Sum.inr) ⬝ᵥ (scaledGram s v *ᵥ (x ∘ Sum.inr))).re :=
    (RCLike.nonneg_iff.mp
      ((scaledGram_posDef s v hv).posSemidef.dotProduct_mulVec_nonneg _)).1
  linarith

theorem split_section_energy (r s : ℕ) (u v : ℝ) (y : Fin r → ℂ) :
    (star ((splitSection ℂ r s).mulVec y) ⬝ᵥ
      (splitSourceGram r s u v *ᵥ (splitSection ℂ r s).mulVec y)).re =
      (star y ⬝ᵥ (scaledGram r u *ᵥ y)).re := by
  rw [split_energy_decomposition]
  simp [splitSection]

/-- The quotient norm is proved to be the least lift energy, including an
actual lift attaining it. -/
theorem split_quotient_energy_isLeast (r s : ℕ) (u v : ℝ) (hv : 0 < v)
    (y : Fin r → ℂ) :
    IsLeast
      ((fun x : Fin r ⊕ Fin s → ℂ =>
        (star x ⬝ᵥ (splitSourceGram r s u v *ᵥ x)).re) ''
        {x | (splitProjection ℂ r s).mulVec x = y})
      (star y ⬝ᵥ (scaledGram r u *ᵥ y)).re := by
  constructor
  · refine ⟨(splitSection ℂ r s).mulVec y, ?_, split_section_energy r s u v y⟩
    change (splitProjection ℂ r s).mulVec ((splitSection ℂ r s).mulVec y) = y
    rw [Matrix.mulVec_mulVec, split_projection_section, Matrix.one_mulVec]
  · rintro z ⟨x, hx, rfl⟩
    exact split_quotient_minimum r s u v hv y x hx

theorem scaledGram_determinant (n : ℕ) (a : ℝ) :
    (scaledGram n a).det = (a : ℂ) ^ n := by
  simp [scaledGram, Matrix.det_diagonal]

theorem splitSourceGram_determinant (r s : ℕ) (u v : ℝ) :
    (splitSourceGram r s u v).det = (u : ℂ) ^ r * (v : ℂ) ^ s := by
  rw [splitSourceGram, Matrix.det_fromBlocks_zero₂₁,
    scaledGram_determinant, scaledGram_determinant]

/-- Negative logarithm of the determinant norm in the fixed integral
coordinate frame; Gram determinant is the squared determinant norm. -/
def gramLogDegree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) : ℝ := -(1 / 2 : ℝ) * Real.log H.det.re

theorem scaledGram_logDegree (n : ℕ) (a : ℝ) :
    gramLogDegree (scaledGram n a) = -(n : ℝ) / 2 * Real.log a := by
  rw [gramLogDegree, scaledGram_determinant]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Real.log_pow]
  ring

theorem splitSourceGram_logDegree (r s : ℕ) (u v : ℝ)
    (hu : 0 < u) (hv : 0 < v) :
    gramLogDegree (splitSourceGram r s u v) =
      -(r : ℝ) / 2 * Real.log u - (s : ℝ) / 2 * Real.log v := by
  rw [gramLogDegree, splitSourceGram_determinant]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Real.log_mul (ne_of_gt (pow_pos hu r)) (ne_of_gt (pow_pos hv s)),
    Real.log_pow, Real.log_pow]
  ring

/-- The canonical split determinant map has coordinate determinant one.
Its logarithmic cost is computed directly from its source, kernel and
reference-target Gram determinants. -/
def splitComparisonLogDegree (r s : ℕ) (u v w : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log
    ((splitSourceGram r s u v).det.re /
      ((scaledGram r w).det.re *
        ((splitKernelInclusion ℂ r s).conjTranspose *
          splitSourceGram r s u v * splitKernelInclusion ℂ r s).det.re))

theorem splitComparison_logDegree_identity (r s : ℕ) (u v w : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    splitComparisonLogDegree r s u v w =
      gramLogDegree (scaledGram r w) -
        gramLogDegree (splitSourceGram r s u v) +
        gramLogDegree ((splitKernelInclusion ℂ r s).conjTranspose *
          splitSourceGram r s u v * splitKernelInclusion ℂ r s) := by
  rw [splitComparisonLogDegree, split_kernel_gram]
  simp only [gramLogDegree, splitSourceGram_determinant, scaledGram_determinant,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Real.log_div (ne_of_gt (mul_pos (pow_pos hu r) (pow_pos hv s)))
    (ne_of_gt (mul_pos (pow_pos hw r) (pow_pos hv s))),
    Real.log_mul (ne_of_gt (pow_pos hw r)) (ne_of_gt (pow_pos hv s))]
  ring

/-- Changing only the kernel metric does not change the full comparison
cost. It does change the normalized combined budget below. -/
theorem splitComparison_logDegree_formula (r s : ℕ) (u v w : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    splitComparisonLogDegree r s u v w =
      (r : ℝ) / 2 * (Real.log u - Real.log w) := by
  rw [splitComparison_logDegree_identity r s u v w hu hv hw,
    split_kernel_gram, scaledGram_logDegree, scaledGram_logDegree,
    splitSourceGram_logDegree r s u v hu hv]
  ring

/-- Prescribing the genuine quotient metric on the target makes the
canonical split determinant exact sequence isometric. -/
theorem split_quotient_reference_comparison_zero (r s : ℕ) (u v : ℝ)
    (hu : 0 < u) (hv : 0 < v) : splitComparisonLogDegree r s u v u = 0 := by
  rw [splitComparison_logDegree_formula r s u v u hu hv hu]
  ring

/-- Adding the actual induced-kernel term leaves only the source and
reference-target determinant metrics. This is a conclusion from the
computed matrices, with no arithmetic comparison identity as input. -/
def splitCombinedLogBudget (r s : ℕ) (u v w : ℝ) : ℝ :=
  splitComparisonLogDegree r s u v w +
    ((s : ℝ) / ((r : ℝ) + s)) * gramLogDegree (splitSourceGram r s u v) -
    gramLogDegree ((splitKernelInclusion ℂ r s).conjTranspose *
      splitSourceGram r s u v * splitKernelInclusion ℂ r s)

theorem split_combined_budget_identity (r s : ℕ) (hn : 0 < r + s)
    (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    splitCombinedLogBudget r s u v w = gramLogDegree (scaledGram r w) -
      ((r : ℝ) / ((r : ℝ) + s)) * gramLogDegree (splitSourceGram r s u v) := by
  have hn' : (r : ℝ) + s ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [splitCombinedLogBudget, splitComparison_logDegree_identity r s u v w hu hv hw]
  field_simp
  ring

theorem split_combined_budget_formula (r s : ℕ) (hn : 0 < r + s)
    (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    splitCombinedLogBudget r s u v w =
      (r : ℝ) / (2 * ((r : ℝ) + s)) *
        ((r : ℝ) * Real.log u + (s : ℝ) * Real.log v) -
      (r : ℝ) / 2 * Real.log w := by
  have hn' : (r : ℝ) + s ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [split_combined_budget_identity r s hn u v w hu hv hw,
    scaledGram_logDegree, splitSourceGram_logDegree r s u v hu hv]
  field_simp
  ring

/-- Even with the genuine quotient metric on the target, the normalized
budget measures a quotient-versus-kernel determinant slope gap. -/
theorem split_induced_target_budget_formula (r s : ℕ) (hn : 0 < r + s)
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    splitCombinedLogBudget r s u v u =
      ((r : ℝ) * s) / (2 * ((r : ℝ) + s)) * (Real.log v - Real.log u) := by
  have hn' : (r : ℝ) + s ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [split_combined_budget_formula r s hn u v u hu hv hu]
  field_simp
  ring

/-- Common scaling of all three determinant metrics cancels, as required
by rank balance. The obstruction is relative metric scaling. -/
theorem split_common_metric_scaling_cancels (r s : ℕ) (hn : 0 < r + s)
    (a : ℝ) (ha : 0 < a) : splitCombinedLogBudget r s a a a = 0 := by
  have hn' : (r : ℝ) + s ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [split_combined_budget_formula r s hn a a a ha ha ha]
  field_simp
  ring

/-- Scaling the source while keeping the reference target fixed yields
the same exact discrepancy in every positive target rank. -/
theorem split_source_scaling_formula (r s : ℕ) (hn : 0 < r + s)
    (a : ℝ) (ha : 0 < a) :
    splitCombinedLogBudget r s a a 1 = (r : ℝ) / 2 * Real.log a := by
  have hn' : (r : ℝ) + s ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [split_combined_budget_formula r s hn a a 1 ha ha (by norm_num)]
  simp only [Real.log_one, mul_zero, sub_zero]
  field_simp

/-- No universal upper bound follows from integral surjectivity, induced
kernel/quotient metrics and positivity alone, in any positive target rank.
This constructs positive Gram matrices over a fixed integral split map. -/
theorem unrestricted_source_metrics_unbounded (r s : ℕ) (hr : 0 < r) (H : ℝ) :
    ∃ a : ℝ, 0 < a ∧ (splitSourceGram r s a a).PosDef ∧
      Function.Surjective (splitProjection ℤ r s).mulVec ∧
      Module.length ℤ ((Fin r → ℤ) ⧸
        LinearMap.range (splitProjection ℤ r s).mulVecLin) = 0 ∧
      H < splitCombinedLogBudget r s a a 1 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hn : 0 < r + s := by omega
  let a := Real.exp ((2 / (r : ℝ)) * (H + 1))
  have ha : 0 < a := Real.exp_pos _
  refine ⟨a, ha, splitSourceGram_posDef r s a a ha ha,
    split_projection_surjective ℤ r s, split_projection_cokernel_length ℤ r s, ?_⟩
  rw [split_source_scaling_formula r s hn a ha]
  dsimp [a]
  rw [Real.log_exp]
  have he : (r : ℝ) / 2 * (2 / (r : ℝ) * (H + 1)) = H + 1 := by
    field_simp
  rw [he]
  linarith

theorem genus_three_combined_budget_formula (u v w : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    splitCombinedLogBudget 6 183 u v w =
      (2 / 21 : ℝ) * Real.log u + (61 / 21 : ℝ) * Real.log v -
        3 * Real.log w := by
  rw [split_combined_budget_identity 6 183 (by norm_num) u v w hu hv hw,
    scaledGram_logDegree, splitSourceGram_logDegree 6 183 u v hu hv]
  norm_num
  ring

/-- Even with the split integral map fixed and with no finite cokernel,
scaling only the induced kernel directions makes the combined metric
budget arbitrarily large. These are unrestricted Hermitian metrics. -/
theorem genus_three_unrestricted_kernel_metrics_unbounded (H : ℝ) :
    ∃ v : ℝ, 0 < v ∧ (splitSourceGram 6 183 1 v).PosDef ∧
      Module.length ℤ ((Fin 6 → ℤ) ⧸
        LinearMap.range (splitProjection ℤ 6 183).mulVecLin) = 0 ∧
      splitComparisonLogDegree 6 183 1 v 1 = 0 ∧
      H < splitCombinedLogBudget 6 183 1 v 1 := by
  let v := Real.exp ((21 / 61 : ℝ) * (H + 1))
  have hv : 0 < v := Real.exp_pos _
  refine ⟨v, hv, splitSourceGram_posDef 6 183 1 v (by norm_num) hv,
    split_projection_cokernel_length ℤ 6 183,
    split_quotient_reference_comparison_zero 6 183 1 v (by norm_num) hv, ?_⟩
  rw [genus_three_combined_budget_formula 1 v 1 (by norm_num) hv (by norm_num)]
  simp only [Real.log_one, mul_zero, zero_add, sub_zero]
  dsimp [v]
  rw [Real.log_exp]
  linarith

/-- Scaling just the six quotient directions also gives unbounded combined
budget; neither the fixed integral map nor its induced kernel changes. -/
theorem genus_three_unrestricted_quotient_metrics_unbounded (H : ℝ) :
    ∃ u : ℝ, 0 < u ∧ (splitSourceGram 6 183 u 1).PosDef ∧
      (splitKernelInclusion ℂ 6 183).conjTranspose *
        splitSourceGram 6 183 u 1 * splitKernelInclusion ℂ 6 183 = 1 ∧
      H < splitCombinedLogBudget 6 183 u 1 1 := by
  let u := Real.exp ((21 / 2 : ℝ) * (H + 1))
  have hu : 0 < u := Real.exp_pos _
  refine ⟨u, hu, splitSourceGram_posDef 6 183 u 1 hu (by norm_num), ?_, ?_⟩
  · rw [split_kernel_gram]
    simp [scaledGram]
  · rw [genus_three_combined_budget_formula u 1 1 hu (by norm_num) (by norm_num)]
    simp only [Real.log_one, mul_zero, add_zero, sub_zero]
    dsimp [u]
    rw [Real.log_exp]
    linarith

end ArithCoh.Parshin.PrymKernelTests
