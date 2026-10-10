module

public import RequestProject.Archimedean.ChartHeatOriginalSecondJointIntegrability
public import RequestProject.Archimedean.ChartHeatSecondIntegralRescaling
public import RequestProject.Archimedean.ChartHeatSecondNormalizedIntegralNested

/-! The literal original weighted Q₀*(R₁*R₁) cutoff correction has its actual
frozen metric coefficient plus uniform O(sqrt(t)). Both original and normalized
four-variable absolute integrability are derived before using Fubini and Haar.
Identification with the global curve heat kernel remains separate. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

theorem exists_chartHeatOriginalSecondCorrectionAsymptotic
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R d : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hd : 0 < d) :
    ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ γ : (ℝ × ℝ) × (ℂ × ℂ) → ℂ, Measurable γ →
      (∀ s ∈ Ioo (0 : ℝ) (ε^2), ∀ r ∈ Ioo (0 : ℝ) (ε^2), ∀ z y : ℂ,
        ‖γ ((s,r),(z,y))‖ ≤ 1) →
      (∀ s ∈ Ioo (0 : ℝ) (ε^2), ∀ r ∈ Ioo (0 : ℝ) s, ∀ z y : ℂ,
        γ ((s,r),(z,y)) ≠ 0 → z ∈ closedBall z₀ R ∧ y ∈ closedBall z₀ R) →
      (∀ s ∈ Ioo (0 : ℝ) (ε^2), ∀ r ∈ Ioo (0 : ℝ) s, ∀ z y : ℂ,
        γ ((s,r),(z,y)) ≠ 1 → d ≤ ‖z-x‖ ∨ d ≤ ‖y-x‖) →
      Integrable (fun z : (ℝ × ℝ) × (ℂ × ℂ) => if z.1.2 < z.1.1 then γ z *
        chartHeatSecondDiagonalDensity A H (ε^2-z.1.1) (z.1.1-z.1.2) z.1.2 x z.2.1 z.2.2 else 0)
        (((volume.restrict (Ioo (0 : ℝ) (ε^2))).prod
          (volume.restrict (Ioo (0 : ℝ) (ε^2)))).prod ((volume : Measure ℂ).prod volume)) ∧
      ‖chartHeatCutoffSecondDiagonalCorrection A H (fun s r z y => γ ((s,r),(z,y))) (ε^2) x -
        chartHeatSecondDiagonalConstantNormalized A H x‖ ≤ C*ε := by
  obtain ⟨C,hC,hnormalized⟩ := exists_chartHeatSecondCorrectionNormalizedAsymptotic
    hA hH hApos hHpos hKΩ hd
  refine ⟨C,hC,?_⟩
  intro x hx ε hε hε1 γ hγ hγbound hsupport hdefect
  have ht : 0 < ε^2 := sq_pos_of_pos hε
  have ht1 : ε^2 ≤ 1 := by nlinarith
  have hi := integrable_chartHeatOriginalSecondDiagonalProduct A H hA hH hApos hHpos
    (isCompact_closedBall z₀ R) hKΩ ht ht1 hx hγ.aestronglyMeasurable hγbound hsupport
  let Γ : (ℝ × ℝ) × (ℂ × ℂ) → ℂ := fun z =>
    γ ((ε^2*z.1.1,ε^2*z.1.2),(x+ε • z.2.1,x+ε • z.2.2))
  have hΓ : Measurable Γ := hγ.comp
    (show Measurable (fun z : (ℝ × ℝ) × (ℂ × ℂ) =>
      ((ε^2*z.1.1,ε^2*z.1.2),(x+ε • z.2.1,x+ε • z.2.2))) from by fun_prop)
  have htime (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ε^2*s ∈ Ioo (0 : ℝ) (ε^2) :=
    ⟨mul_pos ht hs.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hs.2 ht⟩
  have hinner (s r : ℝ) (hr : r ∈ Ioo (0 : ℝ) s) :
      ε^2*r ∈ Ioo (0 : ℝ) (ε^2*s) :=
    ⟨mul_pos ht hr.1, mul_lt_mul_of_pos_left hr.2 ht⟩
  have hΓbound (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) s)
      (p q : ℂ) : ‖Γ ((s,r),(p,q))‖ ≤ 1 :=
    hγbound _ (htime s hs) _ (htime r ⟨hr.1,hr.2.trans hs.2⟩) _ _
  have hΓsupport (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) s)
      (p q : ℂ) (hg : Γ ((s,r),(p,q)) ≠ 0) :
      x+ε • p ∈ closedBall z₀ R ∧ x+ε • q ∈ closedBall z₀ R :=
    hsupport _ (htime s hs) _ (hinner s r hr) _ _ hg
  have hΓdefect (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) s)
      (p q : ℂ) (hg : Γ ((s,r),(p,q)) ≠ 1) : d ≤ ε*‖p‖ ∨ d ≤ ε*‖q‖ := by
    simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε] using
      hdefect _ (htime s hs) _ (hinner s r hr) _ _ hg
  obtain ⟨hni,hnb⟩ := hnormalized x hx ε hε hε1 Γ hΓ.aestronglyMeasurable
    hΓbound hΓsupport hΓdefect
  refine ⟨hi,?_⟩
  rw [chartHeatCutoffSecondDiagonalCorrection_eq_normalized hH hApos hHpos hKΩ hx hε
    (fun s r z y => γ ((s,r),(z,y))) hsupport]
  have hnested := chartHeatSecondRescaledCutoffProduct_integral_eq_nested A H x ε Γ hni
  change ‖(∫ s in Ioo (0 : ℝ) 1, ∫ r in Ioo (0 : ℝ) s, ∫ p : ℂ, ∫ q : ℂ,
      Γ ((s,r),(p,q))*chartHeatSecondRescaledMetricDensity A H x ε (1-s) (s-r) r p q) -
      chartHeatSecondDiagonalConstantNormalized A H x‖ ≤ C*ε
  rw [← hnested]
  exact hnb

end ArithCoh.Archimedean
