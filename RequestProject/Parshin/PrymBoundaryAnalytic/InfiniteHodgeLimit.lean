import RequestProject.Parshin.PrymBoundaryAnalytic.InfiniteCollar
import RequestProject.Parshin.PrymBoundaryAnalytic.ResidueGram
import RequestProject.Parshin.PrymBoundaryAnalytic.ThickGram

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexOrder BigOperators

namespace ArithCoh.Parshin.PrymBoundaryAnalytic
open PrymOneNodeMetric

/-- Gram of actual infinite collar functions, with the coefficient convention
conjugate-linear in the first index. -/
def infiniteCollarCoordinateGram {d : ℕ} (c : Fin d → ℂ)
    (f g : Fin d → ℕ → ℂ) (ρ : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => infiniteCollarGram (c j) (c i) (f j) (g j) (f i) (g i) (-Real.log ρ)

/-- Actual collar integrals plus actual integrals on a fixed thick patch.
This defines an analytic model, not a Hodge metric on an already constructed curve. -/
def collarPatchHodgeGram {Z : Type*} [MeasurableSpace Z]
    (r : ℂ) (f g : Fin 2 → ℕ → ℂ) (μ : Measure Z)
    (h : Fin 2 → Z → ℂ) (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  infiniteCollarCoordinateGram ![r,0] f g ρ + patchGram μ h

/-- The bounded coefficient is an actual sum of mode energies and a patch
integral. It is not supplied as an unspecified positive metric constant. -/
def boundedHodgeEnergy {Z : Type*} [MeasurableSpace Z]
    (f g : ℕ → ℂ) (μ : Measure Z) (h : Z → ℂ) : ℝ :=
  Real.pi * ((∑' n : ℕ, ‖f n‖^2/(n+1)) + (∑' n : ℕ, ‖g n‖^2/(n+1))) +
    ∫ z, ‖h z‖^2 ∂μ

theorem collarRegularLimit_diagonal {d : ℕ} (f g : Fin d → ℕ → ℂ) (i : Fin d) :
    collarRegularLimit f g i i =
      ((Real.pi * ((∑' n : ℕ, ‖f i n‖^2/(n+1)) +
        (∑' n : ℕ, ‖g i n‖^2/(n+1))) : ℝ) : ℂ) := by
  simp only [collarRegularLimit,pairedCoefficients,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp_rw [←Complex.ofReal_mul,←Complex.ofReal_tsum,←Complex.ofReal_add]
  have he (a : ℕ → ℂ) : (∑' n : ℕ, 1/(n+1)*‖a n‖^2) =
      ∑' n : ℕ, ‖a n‖^2/(n+1) := by
    apply tsum_congr
    intro n
    ring
  rw [he,he,Complex.ofReal_mul]

theorem patchGram_diagonal {Z : Type*} [MeasurableSpace Z] {d : ℕ}
    (μ : Measure Z) (h : Fin d → Z → ℂ) (i : Fin d) :
    patchGram μ h i i = ((∫ z, ‖h i z‖^2 ∂μ : ℝ) : ℂ) := by
  have he (z : Z) : star (h i z) * h i z = ((‖h i z‖^2 : ℝ) : ℂ) := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [patchGram]
  simp_rw [he]
  exact integral_ofReal (𝕜 := ℂ)

theorem boundedHodgeEnergy_identification {Z : Type*} [MeasurableSpace Z]
    (f g : Fin 2 → ℕ → ℂ) (μ : Measure Z) (h : Fin 2 → Z → ℂ) :
    ((collarRegularLimit f g).transpose + patchGram μ h) 1 1 =
      (boundedHodgeEnergy (f 1) (g 1) μ (h 1) : ℂ) := by
  simp only [Matrix.add_apply,Matrix.transpose_apply,collarRegularLimit_diagonal,patchGram_diagonal]
  simp only [boundedHodgeEnergy,Complex.ofReal_add]

theorem boundedHodgeEnergy_nonneg {Z : Type*} [MeasurableSpace Z]
    (f g : ℕ → ℂ) (μ : Measure Z) (h : Z → ℂ) :
    0 ≤ boundedHodgeEnergy f g μ h := by
  apply add_nonneg
  · exact mul_nonneg Real.pi_pos.le (add_nonneg
      (tsum_nonneg (fun _ => by positivity)) (tsum_nonneg (fun _ => by positivity)))
  · exact integral_nonneg (fun _ => sq_nonneg _)

theorem boundedHodgeEnergy_pos_of_coefficient {Z : Type*} [MeasurableSpace Z]
    (f g : ℕ → ℂ) (μ : Measure Z) (h : Z → ℂ)
    (hf : Summable (fun n => ‖f n‖)) (n : ℕ) (hn : f n ≠ 0) :
    0 < boundedHodgeEnergy f g μ h := by
  have hs := finiteRegularEnergy_of_summable_norm f hf
  have ht : 0 < ∑' k : ℕ, ‖f k‖^2/(k+1) :=
    (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)) (by positivity)).trans_le
      (hs.le_tsum n (fun _ _ => by positivity))
  exact lt_of_lt_of_le (mul_pos Real.pi_pos
    (add_pos_of_pos_of_nonneg ht (tsum_nonneg (fun _ => by positivity))))
    (le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _)))

theorem infiniteCollarCoordinate_regular_tendsto {X : Type*} {l : Filter X} {d : ℕ}
    (ρ : X → ℝ) (c : Fin d → ℂ) (f g : Fin d → ℕ → ℂ)
    (hρ : Tendsto ρ l (𝓝 0)) (hrange : ∀ᶠ x in l, 0 < ρ x ∧ ρ x ≤ 1)
    (hf : ∀ i, Summable (fun n => ‖f i n‖))
    (hg : ∀ i, Summable (fun n => ‖g i n‖)) :
    Tendsto (fun x => (infiniteCollarRegularMatrix (ρ x) c f g).transpose) l
      (𝓝 (collarRegularLimit f g).transpose) := by
  have ht := infiniteCollarRegularMatrix_tendsto ρ c f g hρ hrange hf hg
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact (ht.apply_nhds j).apply_nhds i

/-- Exact residue splitting for the actual model. The convergence of the
integral remainder is proved separately, rather than included in its definition. -/
theorem collarPatchHodgeGram_eq_residueGram {Z : Type*} [MeasurableSpace Z]
    (r : ℂ) (f g : Fin 2 → ℕ → ℂ) (μ : Measure Z)
    (h : Fin 2 → Z → ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    collarPatchHodgeGram r f g μ h ρ =
      residueGram (Real.sqrt (-Real.log ρ)) (2 * Real.pi * Complex.normSq r)
        ((infiniteCollarRegularMatrix ρ ![r,0] f g).transpose + patchGram μ h) := by
  have hl : 0 ≤ -Real.log ρ := neg_nonneg.mpr (Real.log_nonpos hρ.le hρ₁)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [collarPatchHodgeGram,infiniteCollarCoordinateGram,residueGram,
      infiniteCollarRegularMatrix,Real.sq_sqrt hl,Complex.mul_conj]
  ring

/-- A normalized Hodge limit derived from actual collar and thick-patch
integrals. Inputs concern coefficient summability and pointwise dominated
convergence of functions; no Gram or normalized Gram limit is assumed. -/
theorem collarPatchHodge_normalized_limit {X Z : Type*} [MeasurableSpace Z]
    {l : Filter X} [l.IsCountablyGenerated]
    (ρ : X → ℝ) (r : ℂ) (f g : Fin 2 → ℕ → ℂ)
    (μ : Measure Z) [IsFiniteMeasure μ]
    (h : X → Fin 2 → Z → ℂ) (h₀ : Fin 2 → Z → ℂ) (M : ℝ)
    (hρ : Tendsto ρ l (𝓝[>] 0))
    (hf : ∀ i, Summable (fun n => ‖f i n‖))
    (hg : ∀ i, Summable (fun n => ‖g i n‖))
    (hmeas : ∀ᶠ x in l, ∀ i, AEStronglyMeasurable (h x i) μ)
    (hbound : ∀ᶠ x in l, ∀ i, ∀ᵐ z ∂μ, ‖h x i z‖ ≤ M)
    (hpoint : ∀ i, ∀ᵐ z ∂μ, Tendsto (fun x => h x i z) l (𝓝 (h₀ i z))) :
    Tendsto (fun x =>
      hodgeScale (Real.sqrt (-Real.log (ρ x)))⁻¹ *
        collarPatchHodgeGram r f g μ (h x) (ρ x) *
      hodgeScale (Real.sqrt (-Real.log (ρ x)))⁻¹) l
      (𝓝 (Matrix.diagonal ![(2 * Real.pi * Complex.normSq r : ℝ),
        ((collarRegularLimit f g).transpose + patchGram μ h₀) 1 1])) := by
  have hzero : Tendsto ρ l (𝓝 0) := hρ.mono_right nhdsWithin_le_nhds
  have hrange : ∀ᶠ x in l, 0 < ρ x ∧ ρ x ≤ 1 := by
    have hpos := hρ.eventually self_mem_nhdsWithin
    have hsmall := hzero.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hpos,hsmall] with x hx hy
    exact ⟨hx,hy.le⟩
  have hB := (infiniteCollarCoordinate_regular_tendsto ρ ![r,0] f g hzero hrange hf hg).add
    (patchGram_tendsto μ h h₀ M hmeas hbound hpoint)
  have ht := residueGram_normalized_limit
    (fun x => Real.sqrt (-Real.log (ρ x))) (2 * Real.pi * Complex.normSq r)
    (fun x => (infiniteCollarRegularMatrix (ρ x) ![r,0] f g).transpose + patchGram μ (h x))
    ((collarRegularLimit f g).transpose + patchGram μ h₀)
    (log_neck_scale_tendsto ρ hρ) hB
  apply ht.congr'
  filter_upwards [hrange] with x hx
  rw [collarPatchHodgeGram_eq_residueGram r f g μ (h x) (ρ x) hx.1 hx.2]

/-- The symmetric-square metric limit follows from the integral calculation,
with both limiting diagonal constants computed from actual coefficient data. -/
theorem collarPatch_square_gram_limit {X Z : Type*} [MeasurableSpace Z]
    {l : Filter X} [l.IsCountablyGenerated]
    (ρ : X → ℝ) (r : ℂ) (f g : Fin 2 → ℕ → ℂ)
    (μ : Measure Z) [IsFiniteMeasure μ]
    (h : X → Fin 2 → Z → ℂ) (h₀ : Fin 2 → Z → ℂ) (M : ℝ)
    (hρ : Tendsto ρ l (𝓝[>] 0))
    (hf : ∀ i, Summable (fun n => ‖f i n‖))
    (hg : ∀ i, Summable (fun n => ‖g i n‖))
    (hmeas : ∀ᶠ x in l, ∀ i, AEStronglyMeasurable (h x i) μ)
    (hbound : ∀ᶠ x in l, ∀ i, ∀ᵐ z ∂μ, ‖h x i z‖ ≤ M)
    (hpoint : ∀ i, ∀ᵐ z ∂μ, Tendsto (fun x => h x i z) l (𝓝 (h₀ i z))) :
    let b := boundedHodgeEnergy (f 1) (g 1) μ (h₀ 1)
    Tendsto (fun x =>
      squareScale (Real.sqrt (-Real.log (ρ x)))⁻¹ *
        symmetricSquareGram (collarPatchHodgeGram r f g μ (h x) (ρ x)) *
      squareScale (Real.sqrt (-Real.log (ρ x)))⁻¹) l
      (𝓝 (Matrix.diagonal ![
        (((2 * Real.pi * Complex.normSq r)^2 : ℝ) : ℂ),
        (((2 * Real.pi * Complex.normSq r)*b/2 : ℝ) : ℂ),((b^2 : ℝ) : ℂ)])) := by
  dsimp only
  apply normalized_square_gram_limit
  simpa only [boundedHodgeEnergy_identification] using collarPatchHodge_normalized_limit
    ρ r f g μ h h₀ M hρ hf hg hmeas hbound hpoint

/-- A nonzero regular mode forces strict positivity of the computed bounded
energy. This is a coefficient test, not a positive-metric assumption. -/
theorem boundedHodgeEnergy_pos {Z : Type*} [MeasurableSpace Z]
    (f g : ℕ → ℂ) (μ : Measure Z) (h : Z → ℂ)
    (hf : Summable (fun n => ‖f n‖)) (hg : Summable (fun n => ‖g n‖))
    (hreg : ∃ n, f n ≠ 0 ∨ g n ≠ 0) :
    0 < boundedHodgeEnergy f g μ h := by
  obtain ⟨n,hn⟩ := hreg
  rcases hn with hfn | hgn
  · exact boundedHodgeEnergy_pos_of_coefficient f g μ h hf n hfn
  · simpa only [boundedHodgeEnergy,add_comm] using
      boundedHodgeEnergy_pos_of_coefficient g f μ h hg n hgn

theorem collarPatchHodge_limit_posDef {Z : Type*} [MeasurableSpace Z]
    (r : ℂ) (f g : Fin 2 → ℕ → ℂ) (μ : Measure Z) (h : Fin 2 → Z → ℂ)
    (hr : r ≠ 0) (hf : Summable (fun n => ‖f 1 n‖))
    (hg : Summable (fun n => ‖g 1 n‖))
    (hreg : ∃ n, f 1 n ≠ 0 ∨ g 1 n ≠ 0) :
    (Matrix.diagonal ![((2 * Real.pi * Complex.normSq r : ℝ) : ℂ),
      ((collarRegularLimit f g).transpose + patchGram μ h) 1 1]).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i
  · exact RCLike.pos_iff.mpr ⟨by
      simpa using mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
        (Complex.normSq_pos.mpr hr), by simp⟩
  · rw [boundedHodgeEnergy_identification]
    exact RCLike.pos_iff.mpr ⟨by
      simpa using boundedHodgeEnergy_pos (f 1) (g 1) μ (h 1) hf hg hreg, by simp⟩

/-- The inverse metric limit is derived for the actual integral model, with
strict positivity proved from its residue and regular coefficient data. -/
theorem collarPatch_square_inverse_limit {X Z : Type*} [MeasurableSpace Z]
    {l : Filter X} [l.IsCountablyGenerated]
    (ρ : X → ℝ) (r : ℂ) (f g : Fin 2 → ℕ → ℂ)
    (μ : Measure Z) [IsFiniteMeasure μ]
    (h : X → Fin 2 → Z → ℂ) (h₀ : Fin 2 → Z → ℂ) (M : ℝ)
    (hρ : Tendsto ρ l (𝓝[>] 0))
    (hf : ∀ i, Summable (fun n => ‖f i n‖))
    (hg : ∀ i, Summable (fun n => ‖g i n‖))
    (hmeas : ∀ᶠ x in l, ∀ i, AEStronglyMeasurable (h x i) μ)
    (hbound : ∀ᶠ x in l, ∀ i, ∀ᵐ z ∂μ, ‖h x i z‖ ≤ M)
    (hpoint : ∀ i, ∀ᵐ z ∂μ, Tendsto (fun x => h x i z) l (𝓝 (h₀ i z)))
    (hr : r ≠ 0) (hreg : ∃ n, f 1 n ≠ 0 ∨ g 1 n ≠ 0) :
    let κ := 2 * Real.pi * Complex.normSq r
    let b := boundedHodgeEnergy (f 1) (g 1) μ (h₀ 1)
    Tendsto (fun x =>
      (squareScale (Real.sqrt (-Real.log (ρ x)))⁻¹ *
        symmetricSquareGram (collarPatchHodgeGram r f g μ (h x) (ρ x)) *
      squareScale (Real.sqrt (-Real.log (ρ x)))⁻¹)⁻¹) l
      (𝓝 (Matrix.diagonal ![((κ^2 : ℝ) : ℂ),((κ*b/2 : ℝ) : ℂ),((b^2 : ℝ) : ℂ)])⁻¹) := by
  dsimp only
  apply matrix_inverse_tendsto _ _
    (collarPatch_square_gram_limit ρ r f g μ h h₀ M hρ hf hg hmeas hbound hpoint)
  apply Matrix.PosDef.isUnit
  apply square_limit_posDef
  · exact mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
      (Complex.normSq_pos.mpr hr)
  · exact boundedHodgeEnergy_pos (f 1) (g 1) μ (h₀ 1) (hf 1) (hg 1) hreg

end ArithCoh.Parshin.PrymBoundaryAnalytic
