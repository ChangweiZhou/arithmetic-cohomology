module

public import RequestProject.Jorgenson.Gluing.DoubleDifferenceZeta
public import RequestProject.Jorgenson.Gluing.SpectralInputsAtlas
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedZetaDeterminant
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# T6, part 2: from the Laplace-side double difference to the limit of log-determinants

The chain (all four surfaces AtlasPort surfaces with `h⁰ = 0`):

1. `log det = −ζ'(0) = −twoTermZetaDerivativeValue`
   (`complexFibreIntegratedZetaDeterminant_log_finitePart`);
2. `Σ± log det = −∫₀^∞ dλ ∫₀^∞ e^{−λt} D(t) dt`, `D = Σ± θ` (`doubleDifference_logDet_laplace`,
   needs the heat-coefficient cancellations `hlead`, `hconst`);
3. for every `λ > 0`: `∫₀^∞ e^{−λt} 2D(t) dt = Φ(λ) := Σ± Tr(R(λ)⁻¹R′(λ))`
   (`KreinSpectralInputs.laplace_doubleDifference_two`, needs spectral inputs on the four forms
   and the Dirichlet cancellation `hδ`, T5);
4. **`atlas_logDet_doubleDifference_eq_integral_kreinTrace`**: hence
   `Σ± log det = −½ ∫₀^∞ Φ(λ) dλ`, and `Φ` is integrable on `(0, ∞)`
   (`integrableOn_laplace_of_div`: `λ ↦ ∫ e^{−λt}D` is integrable when `D/t` is);
5. **`tendsto_of_eq_neg_half_integral`**: dominated convergence in `λ`: if eventually
   `Σ± log det(m) = −½∫Φ_m`, `Φ_m → 0` pointwise on `(0, ∞)` and `|Φ_m| ≤ g` with `g` integrable, then
   `Σ± log det(m) → 0`, the shape of `GluingGateMatched.hdd`.

`ClosedForm.kreinTrace F λ = Tr(R(λ)⁻¹ R′(λ))` for `λ > 0` (`0` otherwise), so that `Φ` is a
function on `ℝ`.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.Convergence

open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Archimedean ArithCoh.Archimedean.HeatZetaBridge ArithCoh.Archimedean.AtlasPort

/-! ### Laplace integrability and dominated convergence -/

/-- If `D(t)/t` is integrable on `(0, ∞)`, so is its Laplace transform `λ ↦ ∫ e^{−λt} D(t) dt`. -/
theorem integrableOn_laplace_of_div {D : ℝ → ℝ}
    (hD : IntegrableOn (fun t => D t / t) (Ioi 0)) :
    IntegrableOn (fun lam => ∫ t in Ioi 0, Real.exp (-(lam * t)) * D t) (Ioi 0) := by
  set μ : Measure ℝ := volume.restrict (Ioi 0)
  have hDm : AEStronglyMeasurable D μ := by
    refine (hD.aestronglyMeasurable.mul aestronglyMeasurable_id).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    show D t / t * t = D t
    field_simp
  have hF : Integrable (Function.uncurry fun lam t => Real.exp (-(lam * t)) * D t)
      (μ.prod μ) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun lam t => Real.exp (-(lam * t)) * D t)
        (μ.prod μ) := by
      have hc : Continuous fun p : ℝ × ℝ => Real.exp (-(p.1 * p.2)) := by fun_prop
      exact hc.aestronglyMeasurable.mul hDm.comp_snd
    rw [integrable_prod_iff' hm]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact (integrableOn_exp_neg_mul_Ioi ht).mul_const (D t)
    · refine (hD.norm).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      simp only [Function.uncurry_apply_pair, norm_mul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      rw [integral_mul_const, integral_exp_neg_mul_Ioi ht, abs_div, abs_of_pos ht]; ring
  exact hF.integral_prod_left

/-- **Dominated convergence on `(0, ∞)`.** -/
theorem tendsto_setIntegral_Ioi_of_dominated {Φ : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hmeas : ∀ᶠ m in atTop, AEStronglyMeasurable (Φ m) (volume.restrict (Ioi 0)))
    (hg : IntegrableOn g (Ioi 0))
    (hbound : ∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ), |Φ m lam| ≤ g lam)
    (hlim : ∀ lam ∈ Ioi (0 : ℝ), Tendsto (fun m => Φ m lam) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ lam in Ioi 0, Φ m lam) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
    (F := Φ) (f := fun _ => (0 : ℝ)) g hmeas
    (hbound.mono fun m hm => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      rw [Real.norm_eq_abs]; exact hm lam hlam)
    hg
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam; exact hlim lam hlam)
  simpa using h

/-- **T6, scalar form.** If eventually `ℓ m = −½ ∫₀^∞ Φ_m` with `Φ_m` a.e. strongly measurable
on `(0, ∞)`, `Φ_m → 0` pointwise there and eventually `|Φ_m| ≤ g` with `g` integrable, then
`ℓ m → 0`. -/
theorem tendsto_of_eq_neg_half_integral {ld : ℕ → ℝ} {Φ : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (heq : ∀ᶠ m in atTop, ld m = -(1 / 2) * ∫ lam in Ioi 0, Φ m lam)
    (hmeas : ∀ᶠ m in atTop, AEStronglyMeasurable (Φ m) (volume.restrict (Ioi 0)))
    (hg : IntegrableOn g (Ioi 0))
    (hbound : ∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ), |Φ m lam| ≤ g lam)
    (hlim : ∀ lam ∈ Ioi (0 : ℝ), Tendsto (fun m => Φ m lam) atTop (𝓝 0)) :
    Tendsto ld atTop (𝓝 0) := by
  have h := (tendsto_setIntegral_Ioi_of_dominated hmeas hg hbound hlim).const_mul (-(1 / 2))
  rw [mul_zero] at h
  exact h.congr' (heq.mono fun m hm => hm.symm)

/-! ### The Krein trace as a function of `λ` -/

variable {V B W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- `Tr(R(λ)⁻¹ R′(λ))` for `λ > 0`, `0` for `λ ≤ 0`. -/
def kreinTrace (F : ClosedForm V B W) (lam : ℝ) : ℝ :=
  if h : 0 < lam then trace ((F.toFormData lam h).dtnInv ∘L deriv F.R lam) else 0

theorem kreinTrace_of_pos (F : ClosedForm V B W) {lam : ℝ} (h : 0 < lam) :
    kreinTrace F lam = trace ((F.toFormData lam h).dtnInv ∘L deriv F.R lam) := by
  rw [kreinTrace, dif_pos h]

/-! ### The four-surface identity on AtlasPort surfaces -/

section Atlas

variable {𝔐₁ 𝔐₀ 𝔐₁' 𝔐₀' : Type}
  [TopologicalSpace 𝔐₁] [CompactSpace 𝔐₁] [T2Space 𝔐₁]
  [TopologicalSpace 𝔐₀] [CompactSpace 𝔐₀] [T2Space 𝔐₀]
  [TopologicalSpace 𝔐₁'] [CompactSpace 𝔐₁'] [T2Space 𝔐₁']
  [TopologicalSpace 𝔐₀'] [CompactSpace 𝔐₀'] [T2Space 𝔐₀']
  {𝔛₁ : LineAtlas 𝔐₁} {𝔛₀ : LineAtlas 𝔐₀} {𝔛₁' : LineAtlas 𝔐₁'} {𝔛₀' : LineAtlas 𝔐₀'}
  (P₁ : ComplexFibreFiniteFramePartition 𝔛₁) (A₁ : ComplexFibreSmoothAreaDensity 𝔛₁)
  (H₁ : ComplexFibreSmoothLineCoefficientMetric 𝔛₁)
  (P₀ : ComplexFibreFiniteFramePartition 𝔛₀) (A₀ : ComplexFibreSmoothAreaDensity 𝔛₀)
  (H₀ : ComplexFibreSmoothLineCoefficientMetric 𝔛₀)
  (P₁' : ComplexFibreFiniteFramePartition 𝔛₁') (A₁' : ComplexFibreSmoothAreaDensity 𝔛₁')
  (H₁' : ComplexFibreSmoothLineCoefficientMetric 𝔛₁')
  (P₀' : ComplexFibreFiniteFramePartition 𝔛₀') (A₀' : ComplexFibreSmoothAreaDensity 𝔛₀')
  (H₀' : ComplexFibreSmoothLineCoefficientMetric 𝔛₀')

variable {V₁ V₀ V₁' V₀' B₁ B₀ B₁' B₀' W₁ W₀ W₁' W₀' : Type*}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁'] [InnerProductSpace ℝ V₁'] [CompleteSpace V₁']
  [NormedAddCommGroup V₀'] [InnerProductSpace ℝ V₀'] [CompleteSpace V₀']
  [NormedAddCommGroup B₁] [InnerProductSpace ℝ B₁] [CompleteSpace B₁]
  [NormedAddCommGroup B₀] [InnerProductSpace ℝ B₀] [CompleteSpace B₀]
  [NormedAddCommGroup B₁'] [InnerProductSpace ℝ B₁'] [CompleteSpace B₁']
  [NormedAddCommGroup B₀'] [InnerProductSpace ℝ B₀'] [CompleteSpace B₀']
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
  [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁'] [CompleteSpace W₁']
  [NormedAddCommGroup W₀'] [InnerProductSpace ℝ W₀'] [CompleteSpace W₀']

/-- **The per-`λ` hypothesis of T6** for four closed forms over four AtlasPort surfaces: Krein
spectral inputs at `λ` whose closed heat traces are twice the AtlasPort heat traces (as given by
`nsFibre_kreinSpectralInputs_uncond`, `matchedCapped_kreinSpectralInputs_uncond`) and whose
Dirichlet heat traces cancel in the alternating sum (T5, `hδ`). -/
def FourSurfaceLaplaceInputs (F₁ : ClosedForm V₁ B₁ W₁) (F₀ : ClosedForm V₀ B₀ W₀)
    (F₁' : ClosedForm V₁' B₁' W₁') (F₀' : ClosedForm V₀' B₀' W₀') : Prop :=
  ∀ lam (hlam : 0 < lam), ∃ (S₁ : KreinSpectralInputs F₁ lam hlam)
    (S₀ : KreinSpectralInputs F₀ lam hlam) (S₁' : KreinSpectralInputs F₁' lam hlam)
    (S₀' : KreinSpectralInputs F₀' lam hlam),
    (∀ t, 0 < t → spectralTrace S₁.ℓ t =
      2 * spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁ P₁ A₁ H₁) t) ∧
    (∀ t, 0 < t → spectralTrace S₀.ℓ t =
      2 * spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₀ P₀ A₀ H₀) t) ∧
    (∀ t, 0 < t → spectralTrace S₁'.ℓ t =
      2 * spectralTrace
        (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁' P₁' A₁' H₁') t) ∧
    (∀ t, 0 < t → spectralTrace S₀'.ℓ t =
      2 * spectralTrace
        (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₀' P₀' A₀' H₀') t) ∧
    (∀ t, 0 < t → spectralTrace S₁.m t - spectralTrace S₀.m t - spectralTrace S₁'.m t +
      spectralTrace S₀'.m t = 0)

/-- **`Σ± log det = −½ ∫₀^∞ Σ± Tr(R⁻¹R′) dλ`.** For four AtlasPort surfaces with `h⁰ = 0`,
cancelling leading and constant heat coefficients, and four closed forms satisfying the per-`λ`
hypothesis `FourSurfaceLaplaceInputs`: the integrand `Φ = Σ± kreinTrace` is integrable on
`(0, ∞)` and the log-determinant double difference is `−½ ∫ Φ`. -/
theorem atlas_logDet_doubleDifference_eq_integral_kreinTrace
    [IsEmpty (ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁ P₁ A₁ H₁))]
    [IsEmpty (ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₀ P₀ A₀ H₀))]
    [IsEmpty (ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁' P₁' A₁' H₁'))]
    [IsEmpty (ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₀' P₀' A₀' H₀'))]
    (hlead : (complexFibreIntegratedHeatTwoTermExpansion 𝔛₁ P₁ A₁ H₁).leading -
        (complexFibreIntegratedHeatTwoTermExpansion 𝔛₀ P₀ A₀ H₀).leading -
        (complexFibreIntegratedHeatTwoTermExpansion 𝔛₁' P₁' A₁' H₁').leading +
        (complexFibreIntegratedHeatTwoTermExpansion 𝔛₀' P₀' A₀' H₀').leading = 0)
    (hconst : (complexFibreIntegratedHeatTwoTermExpansion 𝔛₁ P₁ A₁ H₁).constantTerm -
        (complexFibreIntegratedHeatTwoTermExpansion 𝔛₀ P₀ A₀ H₀).constantTerm -
        (complexFibreIntegratedHeatTwoTermExpansion 𝔛₁' P₁' A₁' H₁').constantTerm +
        (complexFibreIntegratedHeatTwoTermExpansion 𝔛₀' P₀' A₀' H₀').constantTerm = 0)
    {F₁ : ClosedForm V₁ B₁ W₁} {F₀ : ClosedForm V₀ B₀ W₀}
    {F₁' : ClosedForm V₁' B₁' W₁'} {F₀' : ClosedForm V₀' B₀' W₀'}
    (hS : FourSurfaceLaplaceInputs P₁ A₁ H₁ P₀ A₀ H₀ P₁' A₁' H₁' P₀' A₀' H₀' F₁ F₀ F₁' F₀') :
    IntegrableOn (fun lam => kreinTrace F₁ lam - kreinTrace F₀ lam - kreinTrace F₁' lam +
        kreinTrace F₀' lam) (Ioi 0) ∧
    Real.log (complexFibreIntegratedZetaDeterminant 𝔛₁ P₁ A₁ H₁) -
        Real.log (complexFibreIntegratedZetaDeterminant 𝔛₀ P₀ A₀ H₀) -
        (Real.log (complexFibreIntegratedZetaDeterminant 𝔛₁' P₁' A₁' H₁') -
          Real.log (complexFibreIntegratedZetaDeterminant 𝔛₀' P₀' A₀' H₀')) =
      -(1 / 2) * ∫ lam in Ioi 0, (kreinTrace F₁ lam - kreinTrace F₀ lam -
        kreinTrace F₁' lam + kreinTrace F₀' lam) := by
  set e₁ := complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁ P₁ A₁ H₁
  set e₀ := complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₀ P₀ A₀ H₀
  set f₁ := complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁' P₁' A₁' H₁'
  set f₀ := complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₀' P₀' A₀' H₀'
  set E₁ := complexFibreIntegratedHeatTwoTermExpansion 𝔛₁ P₁ A₁ H₁
  set E₀ := complexFibreIntegratedHeatTwoTermExpansion 𝔛₀ P₀ A₀ H₀
  set G₁ := complexFibreIntegratedHeatTwoTermExpansion 𝔛₁' P₁' A₁' H₁'
  set G₀ := complexFibreIntegratedHeatTwoTermExpansion 𝔛₀' P₀' A₀' H₀'
  set D : ℝ → ℝ := fun t => spectralTrace e₁ t - spectralTrace e₀ t - spectralTrace f₁ t +
    spectralTrace f₀ t with hDdef
  set Φ : ℝ → ℝ := fun lam => kreinTrace F₁ lam - kreinTrace F₀ lam - kreinTrace F₁' lam +
    kreinTrace F₀' lam with hΦdef
  have hDD := doubleDifference_twoTermZetaDerivativeValue
    (complexFibreIntegratedHeatSpectralControl 𝔛₁ P₁ A₁ H₁)
    (complexFibreIntegratedHeatSpectralControl 𝔛₀ P₀ A₀ H₀)
    (complexFibreIntegratedHeatSpectralControl 𝔛₁' P₁' A₁' H₁')
    (complexFibreIntegratedHeatSpectralControl 𝔛₀' P₀' A₀' H₀') E₁ E₀ G₁ G₀
    E₁.time_pos le_rfl E₀.time_pos le_rfl G₁.time_pos le_rfl G₀.time_pos le_rfl hlead hconst
  have hLap := doubleDifference_logDet_laplace
    (complexFibreIntegratedHeatSpectralControl 𝔛₁ P₁ A₁ H₁)
    (complexFibreIntegratedHeatSpectralControl 𝔛₀ P₀ A₀ H₀)
    (complexFibreIntegratedHeatSpectralControl 𝔛₁' P₁' A₁' H₁')
    (complexFibreIntegratedHeatSpectralControl 𝔛₀' P₀' A₀' H₀') E₁ E₀ G₁ G₀
    E₁.time_pos le_rfl E₀.time_pos le_rfl G₁.time_pos le_rfl G₀.time_pos le_rfl hlead hconst
  -- the per-`λ` identity `∫ e^{-λt} D = Φ(λ)/2`
  have hpt : ∀ lam ∈ Ioi (0 : ℝ),
      ∫ t in Ioi 0, Real.exp (-(lam * t)) * D t = (1 / 2) * Φ lam := by
    intro lam hlam
    obtain ⟨S₁, S₀, S₁', S₀', h₁, h₀, h₁', h₀', hδ⟩ := hS lam hlam
    have h2 := KreinSpectralInputs.laplace_doubleDifference_two S₁ S₀ S₁' S₀' h₁ h₀ h₁' h₀' hδ
    have e : (fun t => Real.exp (-(lam * t)) * (2 * (spectralTrace e₁ t - spectralTrace e₀ t -
        spectralTrace f₁ t + spectralTrace f₀ t))) =
        fun t => 2 * (Real.exp (-(lam * t)) * D t) := by
      funext t; simp only [hDdef]; ring
    have h2' : ∫ t in Ioi 0, 2 * (Real.exp (-(lam * t)) * D t) =
        trace ((F₁.toFormData lam hlam).dtnInv ∘L deriv F₁.R lam) -
          trace ((F₀.toFormData lam hlam).dtnInv ∘L deriv F₀.R lam) -
          trace ((F₁'.toFormData lam hlam).dtnInv ∘L deriv F₁'.R lam) +
          trace ((F₀'.toFormData lam hlam).dtnInv ∘L deriv F₀'.R lam) := by
      rw [← e]; exact h2
    rw [integral_const_mul] at h2'
    simp only [hΦdef, kreinTrace_of_pos _ hlam]
    rw [← h2']; ring
  have hint := integrableOn_laplace_of_div hDD.1
  have hΦint : IntegrableOn Φ (Ioi 0) := by
    have h2 : IntegrableOn (fun lam => 2 * ∫ t in Ioi 0, Real.exp (-(lam * t)) * D t) (Ioi 0) :=
      hint.const_mul 2
    refine h2.congr_fun (fun lam hlam => ?_) measurableSet_Ioi
    rw [hpt lam hlam]; ring
  refine ⟨hΦint, ?_⟩
  rw [complexFibreIntegratedZetaDeterminant_log_finitePart,
    complexFibreIntegratedZetaDeterminant_log_finitePart,
    complexFibreIntegratedZetaDeterminant_log_finitePart,
    complexFibreIntegratedZetaDeterminant_log_finitePart, hLap,
    setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  ring

end Atlas

end ArithCoh.Jorgenson.Gluing.Convergence
