module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.PrymKernelObstructions

/-!
The scalar ledger below is conditional on the displayed Riemann--Roch and
metric-comparison identities. It constructs no arithmetic surface, Quillen
metric, or arithmetic degree. In contrast, the rank-one regression constructs
its actual module map, kernel, and projection; their images are conclusions.
-/

section Ledger

/-- All terms in the corrected two-block ledger are retained. The final
argument allows additional cohomological lattice terms when the vanishing
hypotheses of the printed formula are unavailable. -/
def arithmeticCorrection (verticalEta verticalXi kappa fieldDegree
    torsionTarget torsionEta torsionXi cohomologicalCorrection : ℝ) : ℝ :=
  -18 * (verticalEta + verticalXi) - 5 * kappa * fieldDegree -
    12 * fieldDegree * Real.log 2 +
    12 * (-torsionTarget + 3 * torsionEta + 3 * torsionXi) +
    cohomologicalCorrection

/-- A deduction from three specified scalar Riemann--Roch identities, not a
replacement of those geometric inputs by their desired final conclusion. -/
theorem pair_quillen_ledger (W D kappa fieldDegree verticalEta verticalXi
    targetDegree etaDegree xiDegree : ℝ)
    (hTarget : 12 * targetDegree = 13 * W + D + kappa * fieldDegree)
    (hEta : 12 * etaDegree = W + D + 6 * verticalEta + kappa * fieldDegree)
    (hXi : 12 * xiDegree = W + D + 6 * verticalXi + kappa * fieldDegree) :
    12 * (targetDegree - 3 * etaDegree - 3 * xiDegree) =
      7 * W - 5 * D - 18 * (verticalEta + verticalXi) -
        5 * kappa * fieldDegree := by
  linarith

/-- Switching the three Quillen determinant norms and the two symmetric-square
source norms gives exactly the correction recorded in the paper. -/
theorem corrected_pair_ledger (W D kappa fieldDegree verticalEta verticalXi
    targetDegree etaDegree xiDegree torsionTarget torsionEta torsionXi
    cohomologicalCorrection pairDegree : ℝ)
    (hTarget : 12 * targetDegree = 13 * W + D + kappa * fieldDegree)
    (hEta : 12 * etaDegree = W + D + 6 * verticalEta + kappa * fieldDegree)
    (hXi : 12 * xiDegree = W + D + 6 * verticalXi + kappa * fieldDegree)
    (hMetric : pairDegree = targetDegree - 3 * etaDegree - 3 * xiDegree -
      torsionTarget + 3 * torsionEta + 3 * torsionXi -
      fieldDegree * Real.log 2 + cohomologicalCorrection / 12) :
    12 * pairDegree = 7 * W - 5 * D +
      arithmeticCorrection verticalEta verticalXi kappa fieldDegree
        torsionTarget torsionEta torsionXi cohomologicalCorrection := by
  have hRR := pair_quillen_ledger W D kappa fieldDegree verticalEta verticalXi
    targetDegree etaDegree xiDegree hTarget hEta hXi
  unfold arithmeticCorrection
  linarith

/-- The corrected converter retains the kernel-projection gain degree. -/
theorem corrected_converter (W D pairDegree fullDegree gainDegree correction : ℝ)
    (hRR : 12 * pairDegree = 7 * W - 5 * D + correction)
    (hFactor : pairDegree = fullDegree + gainDegree) :
    7 * W - 5 * D = 12 * (fullDegree + gainDegree) - correction := by
  linarith

/-- Exact necessary and sufficient degree budget for the specified target
W ≤ 3D + H. This is a scalar consequence of the corrected identity. -/
theorem corrected_budget_iff (W D H fullDegree gainDegree correction : ℝ)
    (hConverter : 7 * W - 5 * D =
      12 * (fullDegree + gainDegree) - correction) :
    W ≤ 3 * D + H ↔
      fullDegree + gainDegree ≤ (4 / 3 : ℝ) * D + (7 * H + correction) / 12 := by
  constructor <;> intro h <;> linarith

/-- Equivalent exact budget for the previously omitted gain line. -/
theorem gain_budget_iff (W D H fullDegree gainDegree correction : ℝ)
    (hConverter : 7 * W - 5 * D =
      12 * (fullDegree + gainDegree) - correction) :
    W ≤ 3 * D + H ↔
      gainDegree ≤ (4 / 3 : ℝ) * D + (7 * H + correction) / 12 - fullDegree := by
  rw [corrected_budget_iff W D H fullDegree gainDegree correction hConverter]
  constructor <;> intro h <;> linarith

/-- The excess in the arithmetic inequality is exactly the excess in the
combined degree budget, with its positive conversion factor. -/
theorem budget_excess_identity (W D H fullDegree gainDegree correction : ℝ)
    (hConverter : 7 * W - 5 * D =
      12 * (fullDegree + gainDegree) - correction) :
    (7 / 12 : ℝ) * (W - 3 * D - H) =
      fullDegree + gainDegree -
        ((4 / 3 : ℝ) * D + (7 * H + correction) / 12) := by
  linarith

/-- Nonnegative gain alone permits an arbitrarily large positive W even when
the full degree, discriminant, target error and correction are all zero.
This is a logical counterexample to dropping gain from the converter, not
an assertion that these scalars arise from an arithmetic surface. -/
theorem full_degree_bound_does_not_imply_target (gain : ℝ) (hGain : 0 < gain) :
    let W := 12 * gain / 7
    7 * W - 5 * (0 : ℝ) = 12 * ((0 : ℝ) + gain) - 0 ∧
      (0 : ℝ) ≤ (4 / 3 : ℝ) * 0 ∧ ¬W ≤ 3 * (0 : ℝ) + 0 := by
  dsimp
  constructor
  · ring
  constructor
  · norm_num
  · linarith

end Ledger

section UnitRegression
variable {R : Type*} [CommRing R]

/-- The actual redundant row [1,a]. -/
def unitPacket (a : R) : (R × R) →ₗ[R] R :=
  LinearMap.fst R R R + a • LinearMap.snd R R R

theorem unitPacket_apply (a x y : R) : unitPacket a (x,y) = x + a * y := by
  simp [unitPacket]

/-- The actual second projection restricted to the packet kernel. -/
def unitProjection (a : R) : LinearMap.ker (unitPacket a) →ₗ[R] R :=
  (LinearMap.snd R R R).comp (LinearMap.ker (unitPacket a)).subtype

/-- The integral graph generator (-a,1) gives an actual kernel equivalence,
valid over any commutative ring, with no index hypothesis. -/
def unitKernelEquiv (a : R) : R ≃ₗ[R] LinearMap.ker (unitPacket a) where
  toFun w := ⟨(-a * w, w), by simp [unitPacket, neg_mul]⟩
  invFun z := z.val.2
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · have hz := z.property
      change z.val.1 + a * z.val.2 = 0 at hz
      change -a * z.val.2 = z.val.1
      rw [neg_mul]
      exact (eq_neg_of_add_eq_zero_left hz).symm
    · rfl
  map_add' x y := by
    apply Subtype.ext
    simp [mul_add]
  map_smul' x y := by
    apply Subtype.ext
    simp [mul_left_comm, mul_comm]

theorem unitKernelEquiv_apply (a w : R) :
    (unitKernelEquiv a w).val = (-a * w,w) := rfl

theorem unitProjection_equiv (a : R) :
    unitProjection a = (unitKernelEquiv a).symm.toLinearMap := rfl

theorem unitProjection_generator (a : R) :
    unitProjection a (unitKernelEquiv a 1) = 1 := rfl

theorem unitProjection_parameter (a w : R) :
    unitProjection a (unitKernelEquiv a w) = w := rfl

theorem unitPacket_surjective (a : R) : Function.Surjective (unitPacket a) := by
  intro y
  exact ⟨(y,0), by simp [unitPacket]⟩

theorem unitProjection_bijective (a : R) : Function.Bijective (unitProjection a) := by
  rw [unitProjection_equiv]
  exact (unitKernelEquiv a).symm.bijective

theorem unitPacket_range (a : R) : LinearMap.range (unitPacket a) = ⊤ :=
  LinearMap.range_eq_top.mpr (unitPacket_surjective a)

theorem unitProjection_range (a : R) : LinearMap.range (unitProjection a) = ⊤ :=
  LinearMap.range_eq_top.mpr (unitProjection_bijective a).surjective

theorem unitPacket_cokernel_zero (a : R) (z : R ⧸ LinearMap.range (unitPacket a)) :
    z = 0 := by
  refine Quotient.inductionOn' z ?_
  intro x
  change (Submodule.Quotient.mk x : R ⧸ LinearMap.range (unitPacket a)) = 0
  rw [Submodule.Quotient.mk_eq_zero, unitPacket_range]
  exact Submodule.mem_top

theorem unitProjection_cokernel_zero (a : R)
    (z : R ⧸ LinearMap.range (unitProjection a)) : z = 0 := by
  refine Quotient.inductionOn' z ?_
  intro x
  change (Submodule.Quotient.mk x : R ⧸ LinearMap.range (unitProjection a)) = 0
  rw [Submodule.Quotient.mk_eq_zero, unitProjection_range]
  exact Submodule.mem_top

theorem unitPacket_cokernel_length (a : R) :
    Module.length R (R ⧸ LinearMap.range (unitPacket a)) = 0 := by
  apply Module.length_eq_zero_iff.mpr
  exact ⟨fun x y => (unitPacket_cokernel_zero a x).trans
    (unitPacket_cokernel_zero a y).symm⟩

theorem unitProjection_cokernel_length (a : R) :
    Module.length R (R ⧸ LinearMap.range (unitProjection a)) = 0 := by
  apply Module.length_eq_zero_iff.mpr
  exact ⟨fun x y => (unitProjection_cokernel_zero a x).trans
    (unitProjection_cokernel_zero a y).symm⟩

end UnitRegression

section EuclideanRegression

/-- The real realization of the integral graph vector (-a,1), with its
prescribed Euclidean metric. -/
def unitGraphVector (a x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-a * x,x]

theorem unitGraphVector_parameterization (a x : ℝ) :
    unitGraphVector a x = x • unitGraphVector a 1 := by
  ext i
  fin_cases i <;> simp [unitGraphVector, mul_comm]

theorem unitGraphVector_norm_sq (a x : ℝ) :
    ‖unitGraphVector a x‖ ^ 2 = (1 + a ^ 2) * x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [unitGraphVector, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
  ring

/-- The induced kernel Gram coefficient, computed from the actual generator. -/
theorem unitGraphVector_generator_gram (a : ℝ) :
    ‖unitGraphVector a 1‖ ^ 2 = 1 + a ^ 2 := by
  simpa using unitGraphVector_norm_sq a 1

theorem unitGraphVector_generator_norm (a : ℝ) :
    ‖unitGraphVector a 1‖ = Real.sqrt (1 + a ^ 2) := by
  rw [← unitGraphVector_generator_gram a, Real.sqrt_sq (norm_nonneg _)]

/-- Evaluating the actual projection on this generator gives determinant norm
1/sqrt(1+a²). The denominator is proved from its induced source metric. -/
theorem unitProjection_generator_norm_ratio (a : ℝ) :
    ‖unitProjection a (unitKernelEquiv a 1)‖ / ‖unitGraphVector a 1‖ =
      1 / Real.sqrt (1 + a ^ 2) := by
  rw [unitProjection_generator, norm_one, unitGraphVector_generator_norm]

/-- The same norm ratio holds for every kernel parameter, not only for a
chosen vector. -/
theorem unitProjection_parameter_norm (a x : ℝ) :
    ‖unitProjection a (unitKernelEquiv a x)‖ =
      (1 / Real.sqrt (1 + a ^ 2)) * ‖unitGraphVector a x‖ := by
  rw [unitProjection_parameter, unitGraphVector_parameterization, norm_smul,
    unitGraphVector_generator_norm]
  have hSqrt : Real.sqrt (1 + a ^ 2) ≠ 0 := ne_of_gt (by positivity)
  field_simp

/-- The logarithmic gain read from the computed rank-one determinant norm. -/
theorem unitProjection_log_gain (a : ℝ) :
    -Real.log (‖unitProjection a (unitKernelEquiv a 1)‖ /
      ‖unitGraphVector a 1‖) = (1 / 2 : ℝ) * Real.log (1 + a ^ 2) := by
  rw [unitProjection_generator_norm_ratio, one_div, Real.log_inv,
    Real.log_sqrt (by positivity)]
  ring

theorem unitProjection_gain_nonnegative (a : ℝ) :
    0 ≤ (1 / 2 : ℝ) * Real.log (1 + a ^ 2) := by
  apply mul_nonneg (by norm_num)
  exact Real.log_nonneg (by nlinarith [sq_nonneg a])

/-- Even integer rows [1,a] have unbounded archimedean gain while both the
packet and its integral kernel projection are surjective. -/
theorem integer_unitProjection_gain_unbounded (H : ℝ) :
    ∃ a : ℤ, 0 < a ∧ H < (1 / 2 : ℝ) * Real.log (1 + (a : ℝ) ^ 2) := by
  obtain ⟨a,ha⟩ := exists_int_gt (Real.exp H)
  have haPos : (0 : ℝ) < a := lt_trans (Real.exp_pos H) ha
  have hLog : H < Real.log (a : ℝ) := by
    simpa using (Real.log_lt_log (Real.exp_pos H) ha)
  have hSq : (a : ℝ) ^ 2 < 1 + (a : ℝ) ^ 2 := by linarith
  have hLogSq := Real.log_lt_log (sq_pos_of_pos haPos) hSq
  rw [Real.log_pow] at hLogSq
  norm_num at hLogSq
  refine ⟨a, by exact_mod_cast haPos, ?_⟩
  linarith

end EuclideanRegression
end ArithCoh.Parshin.PrymKernelObstructions
