import RequestProject.Parshin.Envelope.Archimedean
import RequestProject.Parshin.PrymIndependent.WeightedGram
import RequestProject.Parshin.PrymKernelComparison.Scalar
import RequestProject.Parshin.PrymKernelObstructions.Algebra
import Mathlib.Data.ZMod.QuotientRing
set_option autoImplicit false
noncomputable section
open scoped BigOperators Set.powersetCard

namespace ArithCoh.Parshin.PrymMultiNode

/-!
Pointwise quantitative selection from the actual Cauchy--Binet identity.
The columns are coordinates in the supplied analytic source frame. A selected
subset need not consist of whole Prym blocks, need not vary algebraically, and
need not be an integral detector. No arithmetic degree bound is inferred.
-/

/-- The number of actual unordered maximal-column selections. -/
theorem maximal_selection_card (r m : ℕ) :
    Fintype.card (Set.powersetCard (Fin m) r) = m.choose r := by
  rw [Fintype.card_eq_nat_card, Set.powersetCard.card]
  simp

/-- A right inverse and the actual rectangular Cauchy--Binet formula give a
nonzero minor indexed by an unordered subset, without assuming a detector. -/
theorem nonzero_selected_minor_of_surjective {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (hA : Function.Surjective A.mulVec) :
    ∃ s : Set.powersetCard (Fin m) r,
      (A.submatrix id (Envelope.selection s)).det ≠ 0 := by
  classical
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hA
  by_contra hnone
  have hz : ∀ s : Set.powersetCard (Fin m) r,
      (A.submatrix id (Envelope.selection s)).det = 0 := by
    simpa using hnone
  have hd := congrArg Matrix.det hB
  rw [Envelope.rectangular_cauchy_binet] at hd
  simp [hz] at hd

/-- Select a largest actual squared minor. Its nonvanishing follows from
surjectivity, rather than entering as a maximizing-minor hypothesis. -/
theorem exists_largest_nonzero_minor {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (hA : Function.Surjective A.mulVec) :
    ∃ s : Set.powersetCard (Fin m) r,
      (A.submatrix id (Envelope.selection s)).det ≠ 0 ∧
      ∀ t : Set.powersetCard (Fin m) r,
        ‖(A.submatrix id (Envelope.selection t)).det‖ ^ 2 ≤
          ‖(A.submatrix id (Envelope.selection s)).det‖ ^ 2 := by
  classical
  obtain ⟨s₀, hs₀⟩ := nonzero_selected_minor_of_surjective A hA
  letI : Nonempty (Set.powersetCard (Fin m) r) := ⟨s₀⟩
  obtain ⟨s, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Set.powersetCard (Fin m) r))
    (fun t => ‖(A.submatrix id (Envelope.selection t)).det‖ ^ 2)
    Finset.univ_nonempty
  refine ⟨s, ?_, fun t => hmax t (Finset.mem_univ t)⟩
  have hp : 0 < ‖(A.submatrix id (Envelope.selection s₀)).det‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hs₀)
  have hm := hmax s₀ (Finset.mem_univ s₀)
  intro hz
  simp only [hz, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hm
  linarith

/-- The saving between a square detector and the full quotient determinant,
in the supplied orthonormal source coordinates and one target frame. -/
def detectorGain {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ)
    (s : Set.powersetCard (Fin m) r) : ℝ :=
  -Real.log ‖(A.submatrix id (Envelope.selection s)).det‖ - Envelope.logEnvelope A

/-- This logarithmic difference is the exact determinant-ratio expression. -/
theorem detectorGain_eq_log_gram_ratio {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ)
    (s : Set.powersetCard (Fin m) r)
    (hs : (A.submatrix id (Envelope.selection s)).det ≠ 0) :
    detectorGain A s = (1 / 2 : ℝ) * Real.log
      ((A * A.conjTranspose).det.re /
        ‖(A.submatrix id (Envelope.selection s)).det‖ ^ 2) := by
  have hp := norm_pos_iff.mpr hs
  have hm := Envelope.minorMass_pos A s hs
  rw [Envelope.real_gram_determinant,
    Real.log_div (ne_of_gt hm) (ne_of_gt (sq_pos_of_pos hp))]
  rw [pow_two, Real.log_mul (ne_of_gt hp) (ne_of_gt hp)]
  unfold detectorGain Envelope.logEnvelope
  ring

/-- A full-row-rank complex packet always has an actual invertible mixed
column detector whose quotient-determinant saving costs at most half the
logarithm of the number of maximal minors. -/
theorem exists_detector_with_uniform_gain {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (hA : Function.Surjective A.mulVec) :
    ∃ s : Set.powersetCard (Fin m) r,
      (A.submatrix id (Envelope.selection s)).det ≠ 0 ∧
      Function.Surjective (A.submatrix id (Envelope.selection s)).mulVec ∧
      0 ≤ detectorGain A s ∧
      detectorGain A s ≤ (1 / 2 : ℝ) * Real.log (m.choose r : ℝ) := by
  obtain ⟨s, hs, hmax⟩ := exists_largest_nonzero_minor A hA
  have hsoft := Envelope.logEnvelope_soft_min A s hs hmax
  rw [maximal_selection_card] at hsoft
  refine ⟨s, hs, ?_, ?_, ?_⟩
  · exact Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs))
  · unfold detectorGain
    linarith [hsoft.2]
  · unfold detectorGain
    linarith [hsoft.1]

/-- Explicit non-diagonal cometric normalization preserves the Gram matrix.
The frame `V` is supplied analytically; its columns need not be integral. -/
theorem normalized_frame_gram {r m : ℕ}
    (M : Matrix (Fin r) (Fin m) ℂ) (V : Matrix (Fin m) (Fin m) ℂ) :
    PrymIndependent.sourceCometricGram M (V * V.conjTranspose) =
      (M * V) * (M * V).conjTranspose := by
  simp [PrymIndependent.sourceCometricGram, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

/-- The estimate holds for any explicit invertible analytic normalization of
the source cometric, and selects the normalized columns of `M * V`. -/
theorem exists_normalized_frame_detector {r m : ℕ}
    (M : Matrix (Fin r) (Fin m) ℂ) (V : Matrix (Fin m) (Fin m) ℂ)
    (hM : Function.Surjective M.mulVec) (hV : IsUnit V) :
    ∃ s : Set.powersetCard (Fin m) r,
      ((M * V).submatrix id (Envelope.selection s)).det ≠ 0 ∧
      0 ≤ (1 / 2 : ℝ) * Real.log
        ((PrymIndependent.sourceCometricGram M (V * V.conjTranspose)).det.re /
          ‖((M * V).submatrix id (Envelope.selection s)).det‖ ^ 2) ∧
      (1 / 2 : ℝ) * Real.log
        ((PrymIndependent.sourceCometricGram M (V * V.conjTranspose)).det.re /
          ‖((M * V).submatrix id (Envelope.selection s)).det‖ ^ 2) ≤
        (1 / 2 : ℝ) * Real.log (m.choose r : ℝ) := by
  have hMV : Function.Surjective (M * V).mulVec := by
    intro y
    obtain ⟨x, hx⟩ := hM y
    obtain ⟨z, hz⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hV) x
    refine ⟨z, ?_⟩
    rw [← Matrix.mulVec_mulVec, hz, hx]
  obtain ⟨s, hs, _, hnonneg, hbound⟩ := exists_detector_with_uniform_gain (M * V) hMV
  rw [detectorGain_eq_log_gram_ratio (M * V) s hs] at hnonneg hbound
  rw [normalized_frame_gram]
  exact ⟨s, hs, hnonneg, hbound⟩

/-- Positive diagonal cometric weights are included in the actual selected
determinant mass, so unequal Hodge weights do not enlarge the selection
constant. The selected columns remain ordinary mixed columns of `M`. -/
theorem exists_weighted_detector_with_uniform_gain {r m : ℕ}
    (M : Matrix (Fin r) (Fin m) ℂ) (w : Fin m → ℝ)
    (hM : Function.Surjective M.mulVec) (hw : ∀ j, 0 < w j) :
    ∃ s : Set.powersetCard (Fin m) r,
      (M.submatrix id (Envelope.selection s)).det ≠ 0 ∧
      0 ≤ (1 / 2 : ℝ) * Real.log
        ((PrymIndependent.sourceCometricGram M
            (PrymIndependent.diagonalCometric w)).det.re /
          (‖(M.submatrix id (Envelope.selection s)).det‖ ^ 2 *
            ∏ j : Fin r, w (Envelope.selection s j))) ∧
      (1 / 2 : ℝ) * Real.log
        ((PrymIndependent.sourceCometricGram M
            (PrymIndependent.diagonalCometric w)).det.re /
          (‖(M.submatrix id (Envelope.selection s)).det‖ ^ 2 *
            ∏ j : Fin r, w (Envelope.selection s j))) ≤
        (1 / 2 : ℝ) * Real.log (m.choose r : ℝ) := by
  classical
  obtain ⟨s₀, hs₀⟩ := nonzero_selected_minor_of_surjective M hM
  letI : Nonempty (Set.powersetCard (Fin m) r) := ⟨s₀⟩
  let score : Set.powersetCard (Fin m) r → ℝ := fun s =>
    ‖(M.submatrix id (Envelope.selection s)).det‖ ^ 2 *
      ∏ j : Fin r, w (Envelope.selection s j)
  have hp₀ : 0 < score s₀ :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hs₀))
      (Finset.prod_pos (fun j _ => hw _))
  obtain ⟨s, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Set.powersetCard (Fin m) r)) score Finset.univ_nonempty
  have hp : 0 < score s := lt_of_lt_of_le hp₀ (hmax s₀ (Finset.mem_univ s₀))
  have hs : (M.submatrix id (Envelope.selection s)).det ≠ 0 := by
    intro hz
    simp [score, hz] at hp
  have hmass : 0 < PrymIndependent.weightedMinorMass M w :=
    PrymIndependent.weightedMinorMass_pos M w hw s hs
  have hlow : score s ≤ PrymIndependent.weightedMinorMass M w :=
    PrymIndependent.weighted_selected_minor_le_mass M w (fun j => le_of_lt (hw j)) s
  have hhigh : PrymIndependent.weightedMinorMass M w ≤
      (Fintype.card (Set.powersetCard (Fin m) r) : ℝ) * score s := by
    unfold PrymIndependent.weightedMinorMass
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => hmax t (Finset.mem_univ t))
  have hc : 0 < (Fintype.card (Set.powersetCard (Fin m) r) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hloglow := Real.log_le_log hp hlow
  have hloghigh := Real.log_le_log hmass hhigh
  rw [Real.log_mul (ne_of_gt hc) (ne_of_gt hp), maximal_selection_card] at hloghigh
  refine ⟨s, hs, ?_, ?_⟩ <;>
    rw [PrymIndependent.real_weighted_gram_determinant,
      Real.log_div (ne_of_gt hmass) (ne_of_gt hp)]
  · linarith
  · linarith

/-- Specializing the general theorem uses all mixed six-column minors of the
189-column smooth genus-three packet; it does not select two whole blocks. -/
theorem genus_three_detector_selection
    (M : Matrix (Fin 6) (Fin 189) ℂ) (hM : Function.Surjective M.mulVec) :
    ∃ s : Set.powersetCard (Fin 189) 6,
      (M.submatrix id (Envelope.selection s)).det ≠ 0 ∧
      Function.Surjective (M.submatrix id (Envelope.selection s)).mulVec ∧
      0 ≤ detectorGain M s ∧
      detectorGain M s ≤ (1 / 2 : ℝ) * Real.log (58429377468 : ℝ) := by
  have hchoose : Nat.choose 189 6 = 58429377468 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    norm_num [Nat.descFactorial, Nat.factorial]
  simpa only [hchoose] using exists_detector_with_uniform_gain M hM

/-- Independent analytic choices at finitely many embeddings have a total
gain bounded by the number of embeddings times the same rank-dependent
constant. This is a family of local subsets, not one global integral subset. -/
theorem exists_embeddingwise_selection {ι : Type*} [Fintype ι] {r m : ℕ}
    (A : ι → Matrix (Fin r) (Fin m) ℂ)
    (hA : ∀ i, Function.Surjective (A i).mulVec) :
    ∃ s : ι → Set.powersetCard (Fin m) r,
      (∀ i, ((A i).submatrix id (Envelope.selection (s i))).det ≠ 0 ∧
        Function.Surjective ((A i).submatrix id (Envelope.selection (s i))).mulVec) ∧
      (∀ i, 0 ≤ detectorGain (A i) (s i)) ∧
      ∑ i, detectorGain (A i) (s i) ≤
        (Fintype.card ι : ℝ) * ((1 / 2 : ℝ) * Real.log (m.choose r : ℝ)) := by
  classical
  choose s hs hsurj hnonneg hbound using
    fun i => exists_detector_with_uniform_gain (A i) (hA i)
  refine ⟨s, fun i => ⟨hs i, hsurj i⟩, hnonneg, ?_⟩
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hbound i)

/-- A row of equally sized columns attains the selection bound exactly in
rank one. Its Gram determinant and every selected determinant are computed
from the actual matrix, rather than supplied as sum hypotheses. -/
theorem rank_one_equal_columns_attain_bound (m : ℕ)
    (s : Set.powersetCard (Fin m) 1) :
    detectorGain (fun (_ : Fin 1) (_ : Fin m) => (1 : ℂ)) s =
      (1 / 2 : ℝ) * Real.log (m : ℝ) := by
  let A : Matrix (Fin 1) (Fin m) ℂ := fun _ _ => 1
  have hs : (A.submatrix id (Envelope.selection s)).det = 1 := by
    simp [A, Matrix.det_unique, Matrix.submatrix_apply]
  have hgram : (A * A.conjTranspose).det.re = (m : ℝ) := by
    simp [A, Matrix.det_unique, Matrix.mul_apply, Matrix.conjTranspose_apply]
  change detectorGain A s = _
  rw [detectorGain_eq_log_gram_ratio A s (by rw [hs]; norm_num), hs, hgram]
  simp

/-- The actual scalar packet `[a,1]`, with the larger column selected when
`a ≥ 1`. Its complementary unit column keeps the full integral image full. -/
def scalarSelectionRow (a : ℝ) : Matrix (Fin 1) (Fin 2) ℂ :=
  fun _ j => if j = 0 then (a : ℂ) else 1

def scalarSelectedSquare (a : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  (scalarSelectionRow a).submatrix id (fun _ => 0)

theorem scalar_selected_determinant (a : ℝ) :
    (scalarSelectedSquare a).det = (a : ℂ) := by
  simp [scalarSelectedSquare, scalarSelectionRow, Matrix.det_unique]

theorem scalarSelectionRow_mulVec (a : ℝ) (z : Fin 2 → ℂ) :
    (scalarSelectionRow a).mulVec z 0 = (a : ℂ) * z 0 + z 1 := by
  simp [scalarSelectionRow, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem scalar_packet_gram_determinant (a : ℝ) :
    (scalarSelectionRow a * (scalarSelectionRow a).conjTranspose).det.re = 1 + a ^ 2 := by
  simp [scalarSelectionRow, Matrix.det_unique, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_two, pow_two]
  ring

/-- The logarithmic quotient saving computed from the actual row and its
actual selected square determinant. -/
def scalarSelectedGain (a : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log
    ((scalarSelectionRow a * (scalarSelectionRow a).conjTranspose).det.re /
      ‖(scalarSelectedSquare a).det‖ ^ 2)

theorem scalarSelectedGain_formula (a : ℝ) :
    scalarSelectedGain a = (1 / 2 : ℝ) * Real.log ((1 + a ^ 2) / a ^ 2) := by
  rw [scalarSelectedGain, scalar_packet_gram_determinant, scalar_selected_determinant]
  simp [Complex.norm_real, sq_abs]

/-- Selecting the large column bounds the entire analytic gain uniformly. -/
theorem scalarSelectedGain_bounds (a : ℝ) (ha : 1 ≤ a) :
    0 ≤ scalarSelectedGain a ∧
      scalarSelectedGain a ≤ (1 / 2 : ℝ) * Real.log 2 := by
  have hp : 0 < a ^ 2 := by positivity
  have hsq : 1 ≤ a ^ 2 := by nlinarith
  have hlo : 1 ≤ (1 + a ^ 2) / a ^ 2 := by
    apply (le_div_iff₀ hp).mpr
    linarith
  have hhi : (1 + a ^ 2) / a ^ 2 ≤ 2 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  rw [scalarSelectedGain_formula]
  constructor
  · exact mul_nonneg (by norm_num) (Real.log_nonneg hlo)
  · exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (lt_of_lt_of_le (by norm_num) hlo) hhi) (by norm_num)

/-- Exact principal-log accounting: the saved analytic cost reappears in
the selected integral index. No number-field product formula is asserted. -/
theorem scalar_principal_log_ledger (a : ℝ) (ha : 0 < a) :
    Real.log a + scalarSelectedGain a = (1 / 2 : ℝ) * Real.log (1 + a ^ 2) := by
  rw [scalarSelectedGain_formula,
    Real.log_div (by positivity) (ne_of_gt (sq_pos_of_pos ha)),
    pow_two, Real.log_mul (ne_of_gt ha) (ne_of_gt ha)]
  ring

/-- The finite term is the actual DVR projection-cokernel length, reused
from the proved kernel map calculation rather than assigned numerically. -/
theorem scalar_selection_projection_length {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (a : R) (ha : a ≠ 0) :
    Module.length R
      (R ⧸ LinearMap.range (PrymKernelComparison.kernelProjection
        (LinearMap.mulLeft R a) (LinearMap.id : R →ₗ[R] R))) =
      IsDiscreteValuationRing.addVal R a :=
  PrymKernelComparison.scalar_projection_length a ha

/-- Over the integers the actual projection cokernel has order `|a|`. -/
theorem scalar_integer_projection_card (a : ℤ) :
    Nat.card (ℤ ⧸ LinearMap.range (PrymKernelComparison.kernelProjection
      (LinearMap.mulLeft ℤ a) (LinearMap.id : ℤ →ₗ[ℤ] ℤ))) = a.natAbs := by
  rw [PrymKernelComparison.scalar_projection_range]
  exact (Nat.card_congr (Int.quotientSpanEquivZMod a).toEquiv).trans (Nat.card_zmod _)

/-- The total cost uses the actual integer projection-cokernel order. -/
def scalarIntegerTotalCost (a : ℤ) : ℝ :=
  Real.log (Nat.card (ℤ ⧸ LinearMap.range (PrymKernelComparison.kernelProjection
      (LinearMap.mulLeft ℤ a) (LinearMap.id : ℤ →ₗ[ℤ] ℤ))) : ℝ) +
    scalarSelectedGain (a : ℝ)

theorem scalarIntegerTotalCost_formula (a : ℤ) (ha : 0 < a) :
    scalarIntegerTotalCost a = (1 / 2 : ℝ) * Real.log (1 + (a : ℝ) ^ 2) := by
  have hcast : (a.natAbs : ℝ) = (a : ℝ) := by
    calc
      (a.natAbs : ℝ) = ((a.natAbs : ℤ) : ℝ) := by simp
      _ = (a : ℝ) := congrArg (fun z : ℤ => (z : ℝ))
        (by simp [abs_of_nonneg (le_of_lt ha)])
  rw [scalarIntegerTotalCost, scalar_integer_projection_card, hcast]
  exact scalar_principal_log_ledger (a : ℝ) (by exact_mod_cast ha)

/-- Uniform analytic selection does not bound the actual finite-plus-infinite
gain: integral cokernel order grows even while the analytic gain stays small. -/
theorem integer_selected_cost_unbounded (H : ℝ) :
    ∃ a : ℤ, 0 < a ∧
      0 ≤ scalarSelectedGain (a : ℝ) ∧
      scalarSelectedGain (a : ℝ) ≤ (1 / 2 : ℝ) * Real.log 2 ∧
      H < scalarIntegerTotalCost a := by
  obtain ⟨a, ha, hlarge⟩ := PrymKernelObstructions.integer_unitProjection_gain_unbounded H
  have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast (show (1 : ℤ) ≤ a by omega)
  obtain ⟨hlo, hhi⟩ := scalarSelectedGain_bounds (a : ℝ) ha₁
  exact ⟨a, ha, hlo, hhi, by rwa [scalarIntegerTotalCost_formula a ha]⟩

/-- The scalar obstruction concerns the projection gain alone. With the
standard trivial source and reference target, the full comparison has the
negative Gram logarithmic cost and cancels this gain exactly. Thus this
example does not contradict a bound on their combined normalized budget. -/
theorem scalar_full_comparison_plus_gain_cancels (a : ℤ) (ha : 0 < a) :
    -(1 / 2 : ℝ) * Real.log
        (scalarSelectionRow (a : ℝ) * (scalarSelectionRow (a : ℝ)).conjTranspose).det.re +
      scalarIntegerTotalCost a = 0 := by
  rw [scalar_packet_gram_determinant, scalarIntegerTotalCost_formula a ha]
  ring

end ArithCoh.Parshin.PrymMultiNode
