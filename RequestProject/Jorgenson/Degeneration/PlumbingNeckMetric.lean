module

public import RequestProject.Jorgenson.Degeneration.PlumbingGraft
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The grafted metric coefficient on the actual complex annulus

The two inputs are fixed base metric coefficients on the two coordinate
disks. The output is a smooth positive density on the constructed neck,
with the exact tensor transformation law under z ↦ τ/z.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

def neckSwap (τ : Parameter) (z : ℂ) : ℂ := τ.value / z

theorem neck_log_mem (τ : Parameter) {z : ℂ} (hz : z ∈ τ.neck) :
    Real.log ‖z‖ ∈ Ioo (-τ.logLength) 0 := by
  have hp : 0 < ‖z‖ := (norm_nonneg τ.value).trans_lt hz.1
  exact ⟨by simpa [Parameter.logLength] using Real.log_lt_log (norm_pos_iff.mpr τ.nonzero) hz.1,
    Real.log_neg hp hz.2⟩

theorem neckSwap_mem (τ : Parameter) {z : ℂ} (hz : z ∈ τ.neck) : neckSwap τ z ∈ τ.neck := by
  have hp : 0 < ‖z‖ := (norm_nonneg τ.value).trans_lt hz.1
  have ht : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  change ‖τ.value‖ < ‖τ.value / z‖ ∧ ‖τ.value / z‖ < 1
  rw [norm_div]
  constructor
  · apply (lt_div_iff₀ hp).mpr
    nlinarith [hz.2]
  · exact (div_lt_one hp).mpr hz.1

theorem neckSwap_involutive (τ : Parameter) {z : ℂ} (hz : z ≠ 0) :
    neckSwap τ (neckSwap τ z) = z := by
  unfold neckSwap
  field_simp [τ.nonzero, hz]

theorem neckSwap_log (τ : Parameter) {z : ℂ} (hz : z ≠ 0) :
    Real.log ‖neckSwap τ z‖ = -τ.logLength - Real.log ‖z‖ := by
  rw [neckSwap, norm_div, Real.log_div (norm_ne_zero_iff.mpr τ.nonzero) (norm_ne_zero_iff.mpr hz)]
  simp [Parameter.logLength]

/-- Squared modulus of the actual plumbing derivative -τ/z². -/
def swapJacobian (τ : Parameter) (z : ℂ) : ℝ := ‖τ.value / z ^ 2‖ ^ 2

theorem swapJacobian_pos (τ : Parameter) {z : ℂ} (hz : z ≠ 0) : 0 < swapJacobian τ z :=
  sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero τ.nonzero (pow_ne_zero _ hz)))

theorem swapJacobian_inverse (τ : Parameter) {z : ℂ} (hz : z ≠ 0) :
    swapJacobian τ (neckSwap τ z) * swapJacobian τ z = 1 := by
  unfold swapJacobian neckSwap
  simp only [norm_div, norm_pow]
  field_simp [norm_ne_zero_iff.mpr τ.nonzero, norm_ne_zero_iff.mpr hz]

/-- Hyperbolic model density in the actual z coordinate. -/
def neckModelDensity (τ : Parameter) (z : ℂ) : ℝ :=
  modelDensity τ (Real.log ‖z‖) / ‖z‖ ^ 2

theorem neckModelDensity_pos (τ : Parameter) {z : ℂ} (hz : z ∈ τ.neck) :
    0 < neckModelDensity τ z :=
  div_pos (modelDensity_pos τ (neck_log_mem τ hz))
    (sq_pos_of_pos ((norm_nonneg τ.value).trans_lt hz.1))

theorem neckModelDensity_transform (τ : Parameter) {z : ℂ} (hz : z ≠ 0) :
    neckModelDensity τ (neckSwap τ z) * swapJacobian τ z = neckModelDensity τ z := by
  unfold neckModelDensity
  rw [neckSwap_log τ hz, modelDensity_reflect]
  unfold swapJacobian neckSwap
  simp only [norm_div, norm_pow]
  field_simp [norm_ne_zero_iff.mpr τ.nonzero, norm_ne_zero_iff.mpr hz]

/-- Actual complex-coordinate coefficient of the grafted neck metric. -/
def neckDensity (τ : Parameter) (A₁ A₂ : ℂ → ℝ) (z : ℂ) : ℝ :=
  (1 - endCutoff (Real.log ‖z‖) - endCutoff (Real.log ‖neckSwap τ z‖)) * neckModelDensity τ z +
    endCutoff (Real.log ‖z‖) * A₁ z +
      endCutoff (Real.log ‖neckSwap τ z‖) * A₂ (neckSwap τ z) * swapJacobian τ z

theorem neckDensity_pos (τ : Parameter) (A₁ A₂ : ℂ → ℝ) {z : ℂ} (hz : z ∈ τ.neck)
    (hA₁ : 0 < A₁ z) (hA₂ : 0 < A₂ (neckSwap τ z)) : 0 < neckDensity τ A₁ A₂ z := by
  have h0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg τ.value).trans_lt hz.1)
  have hm := neckModelDensity_pos τ hz
  have hj := swapJacobian_pos τ h0
  have hd := endCutoff_disjoint τ (Real.log ‖z‖)
  rw [← neckSwap_log τ h0] at hd
  rcases hd with h | h
  · simp only [neckDensity, h, sub_zero, zero_mul, add_zero]
    have hp := convex_pair_pos (endCutoff_nonneg (Real.log ‖neckSwap τ z‖))
      (endCutoff_le_one _) hm (mul_pos hA₂ hj)
    nlinarith [hp]
  · simp only [neckDensity, h, sub_zero, zero_mul, add_zero]
    exact convex_pair_pos (endCutoff_nonneg _) (endCutoff_le_one _) hm hA₁

/-- Tensor compatibility is exact on the same annulus, with the two base
branches interchanged. -/
theorem neckDensity_transform (τ : Parameter) (A₁ A₂ : ℂ → ℝ) {z : ℂ} (hz : z ≠ 0) :
    neckDensity τ A₂ A₁ (neckSwap τ z) * swapJacobian τ z = neckDensity τ A₁ A₂ z := by
  have hi := neckSwap_involutive τ hz
  have hj := swapJacobian_inverse τ hz
  have hm := neckModelDensity_transform τ hz
  unfold neckDensity
  rw [hi]
  linear_combination
    (1 - endCutoff (Real.log ‖z‖) - endCutoff (Real.log ‖neckSwap τ z‖)) * hm +
    endCutoff (Real.log ‖z‖) * A₁ z * hj

/-- All geometric ingredients of the annular density are smooth in z. -/
theorem neckModelDensity_smooth (τ : Parameter) : ContDiffOn ℝ ∞ (neckModelDensity τ) τ.neck := by
  have hn : ContDiffOn ℝ ∞ (fun z : ℂ => ‖z‖) τ.neck :=
    contDiffOn_id.norm ℂ (fun z hz => norm_pos_iff.mp ((norm_nonneg τ.value).trans_lt hz.1))
  have hl := hn.log (fun z hz => ne_of_gt ((norm_nonneg τ.value).trans_lt hz.1))
  exact ((modelDensity_smooth τ).comp hl (fun z hz => neck_log_mem τ hz)).div (hn.pow 2)
    (fun z hz => pow_ne_zero _ (ne_of_gt ((norm_nonneg τ.value).trans_lt hz.1)))

theorem neckDensity_smooth (τ : Parameter) (A₁ A₂ : ℂ → ℝ)
    (hA₁ : ContDiffOn ℝ ∞ A₁ (Metric.ball 0 1))
    (hA₂ : ContDiffOn ℝ ∞ A₂ (Metric.ball 0 1)) : ContDiffOn ℝ ∞ (neckDensity τ A₁ A₂) τ.neck := by
  have hz0 : ∀ z ∈ τ.neck, z ≠ (0 : ℂ) :=
    fun z hz => norm_pos_iff.mp ((norm_nonneg τ.value).trans_lt hz.1)
  have hs' : ContDiffOn ℝ ∞ (fun z : ℂ => τ.value * z⁻¹) τ.neck :=
    contDiffOn_const.mul (contDiffOn_id.inv hz0)
  have hs : ContDiffOn ℝ ∞ (neckSwap τ) τ.neck := by
    simpa only [neckSwap, div_eq_mul_inv] using hs'
  have hn : ContDiffOn ℝ ∞ (fun z : ℂ => ‖z‖) τ.neck := contDiffOn_id.norm ℂ hz0
  have hl := hn.log (fun z hz => norm_ne_zero_iff.mpr (hz0 z hz))
  have hn' := hs.norm ℂ (fun z hz => div_ne_zero τ.nonzero (hz0 z hz))
  have hl' := hn'.log (fun z hz => norm_ne_zero_iff.mpr (div_ne_zero τ.nonzero (hz0 z hz)))
  have hc₁ := endCutoff_smooth.comp_contDiffOn hl
  have hc₂ := endCutoff_smooth.comp_contDiffOn hl'
  have h1 : ContDiffOn ℝ ∞ A₁ τ.neck := hA₁.mono (fun z hz => by simpa [Metric.mem_ball, dist_zero_right] using hz.2)
  have h2 := hA₂.comp hs (fun z hz => by
    simpa [Metric.mem_ball, dist_zero_right] using (neckSwap_mem τ hz).2)
  have hd : ContDiffOn ℝ ∞ (fun z : ℂ => τ.value * (z ^ 2)⁻¹) τ.neck :=
    contDiffOn_const.mul ((contDiffOn_id.pow 2).inv (fun z hz => pow_ne_zero _ (hz0 z hz)))
  have hj : ContDiffOn ℝ ∞ (swapJacobian τ) τ.neck := by
    simpa only [swapJacobian, div_eq_mul_inv] using hd.norm_sq ℂ
  exact ((((contDiffOn_const.sub hc₁).sub hc₂).mul (neckModelDensity_smooth τ)).add
    (hc₁.mul h1)).add ((hc₂.mul h2).mul hj)

theorem endCutoff_log_one {r : ℝ} (hr : (1 / 2 : ℝ) ≤ r) : endCutoff (Real.log r) = 1 := by
  apply endCutoff_one
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hr
  have he : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rwa [he] at h

theorem endCutoff_log_zero {r : ℝ} (hr : 0 < r) (hr' : r ≤ (1 / 4 : ℝ)) :
    endCutoff (Real.log r) = 0 := by
  apply endCutoff_zero
  have h := Real.log_le_log hr hr'
  have he : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num
  rwa [he] at h

/-- Exact background agreement on the outer overlap of the metric cover. -/
theorem neckDensity_outer (τ : Parameter) (A₁ A₂ : ℂ → ℝ) {z : ℂ} (hz : z ∈ τ.neck)
    (hr : (1 / 2 : ℝ) ≤ ‖z‖) : neckDensity τ A₁ A₂ z = A₁ z := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg τ.value).trans_lt hz.1)
  have h1 := endCutoff_log_one hr
  have h2 : endCutoff (Real.log ‖neckSwap τ z‖) = 0 := by
    have hd := endCutoff_disjoint τ (Real.log ‖z‖)
    rw [← neckSwap_log τ hz0] at hd
    rcases hd with h | h
    · rw [h1] at h; norm_num at h
    · exact h
  simp [neckDensity, h1, h2]

/-- Exact background agreement at the other end, including its Jacobian. -/
theorem neckDensity_inner (τ : Parameter) (A₁ A₂ : ℂ → ℝ) {z : ℂ} (hz : z ∈ τ.neck)
    (hr : (1 / 2 : ℝ) ≤ ‖neckSwap τ z‖) :
    neckDensity τ A₁ A₂ z = A₂ (neckSwap τ z) * swapJacobian τ z := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg τ.value).trans_lt hz.1)
  have h := neckDensity_transform τ A₁ A₂ hz0
  rw [neckDensity_outer τ A₂ A₁ (neckSwap_mem τ hz) hr] at h
  exact h.symm

/-- Exact model agreement on the central subannulus. -/
theorem neckDensity_central (τ : Parameter) (A₁ A₂ : ℂ → ℝ) {z : ℂ} (hz : z ∈ τ.neck)
    (h1 : ‖z‖ ≤ (1 / 4 : ℝ)) (h2 : ‖neckSwap τ z‖ ≤ (1 / 4 : ℝ)) :
    neckDensity τ A₁ A₂ z = neckModelDensity τ z := by
  have hp := (norm_nonneg τ.value).trans_lt hz.1
  have hp' := (norm_nonneg τ.value).trans_lt (neckSwap_mem τ hz).1
  simp [neckDensity, endCutoff_log_zero hp h1, endCutoff_log_zero hp' h2]

/-- The Jacobian in the tensor law is the modulus of the actual derivative. -/
theorem neckSwap_hasDerivAt (τ : Parameter) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (neckSwap τ) (-τ.value / z ^ 2) z := by
  convert (hasDerivAt_inv hz).const_mul τ.value using 1
  simp only [div_eq_mul_inv]
  ring

theorem swapJacobian_eq_deriv (τ : Parameter) {z : ℂ} (hz : z ≠ 0) :
    swapJacobian τ z = ‖deriv (neckSwap τ) z‖ ^ 2 := by
  rw [(neckSwap_hasDerivAt τ hz).deriv]
  simp only [swapJacobian, neg_div, norm_neg]

end ArithCoh.Jorgenson.Degeneration.Plumbing
