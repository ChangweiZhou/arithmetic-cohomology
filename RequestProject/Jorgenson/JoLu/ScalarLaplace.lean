module

public import RequestProject.Jorgenson.Gluing.ConvergenceBoundsHeat

/-!
# R3d: the four-surface Laplace identity with zero modes (scalar gate)

The spin chain (`Gluing.Convergence.atlas_logDet_doubleDifference_eq_integral_kreinTrace`)
assumes empty zero-mode index sets on all four surfaces. On the scalar Laplacian every
connected surface has exactly one zero mode (`Surface.scalar_zeroModes_card`). The
zero-mode-removed heat trace is `θ⁺ = θ − #zero modes` (`PolyakovSurface.positiveTrace`), and
`log det* = −ζ'(0)` is computed from `θ⁺`.

When the zero-mode counts cancel in the alternating sum (`hcard`), `Σ± θ⁺ = Σ± θ`. So the
double-difference integrand is unchanged, and the `1/λ` poles of the four Krein traces cancel.

* `doubleDifferenceTrace_eq_of_card`: `Σ± θ⁺ = Σ± θ` under `hcard`;
* **`atlas_logDet_doubleDifference_eq_integral_kreinTrace_zeroModes`**: for four AtlasPort
  surfaces with *arbitrary* zero modes whose counts cancel, cancelling leading and constant heat
  coefficients, and `FourSurfaceLaplaceInputs`,
  `Σ± log det* = −½ ∫₀^∞ Σ± kreinTrace`, and the integrand is integrable;
* **`atlas_logDet_doubleDifference_zeroModes_of_bound`**: the same with `hlead`, `hconst`
  replaced by an integrable bound on `Σ± kreinTrace`
  (`Gluing.Convergence.hlead_hconst_of_laplaceInputs`, T7, which needs no zero-mode hypothesis);
* `tendsto_of_eq_neg_half_integral_split`: dominated convergence on one part `Ψ` of the
  integrand, with the other part `χ` handled explicitly (the shape of the R3e zero-mode block).
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarLaplace

open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Archimedean ArithCoh.Archimedean.HeatZetaBridge ArithCoh.Archimedean.AtlasPort
open ArithCoh.Archimedean.AtlasPort.PolyakovSurface

/-! ### Zero-mode bookkeeping -/

theorem doubleDifferenceTrace_eq_of_card {ι₁ ι₀ κ₁ κ₀ : Type*} {e₁ : ι₁ → ℝ} {e₀ : ι₀ → ℝ}
    {f₁ : κ₁ → ℝ} {f₀ : κ₀ → ℝ}
    (hcard : (Nat.card (ZeroIndex e₁) : ℝ) - Nat.card (ZeroIndex e₀) -
      Nat.card (ZeroIndex f₁) + Nat.card (ZeroIndex f₀) = 0) (t : ℝ) :
    doubleDifferenceTrace e₁ e₀ f₁ f₀ t =
      spectralTrace e₁ t - spectralTrace e₀ t - spectralTrace f₁ t + spectralTrace f₀ t := by
  unfold doubleDifferenceTrace positiveTrace
  linear_combination -hcard

/-! ### Dominated convergence with an explicit part -/

/-- **Split dominated convergence.** If eventually `ℓ m = −½ ∫ (Ψ_m + χ_m)`, both parts are
integrable, `Ψ_m → 0` pointwise with an integrable dominating function, and
`−½ ∫ χ_m → 0` (the explicit zero-mode block), then `ℓ m → 0`. -/
theorem tendsto_of_eq_neg_half_integral_split {ld : ℕ → ℝ} {Ψ χ : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (heq : ∀ᶠ m in atTop, ld m = -(1 / 2) * ∫ lam in Ioi 0, (Ψ m lam + χ m lam))
    (hΨi : ∀ᶠ m in atTop, IntegrableOn (Ψ m) (Ioi 0))
    (hχi : ∀ᶠ m in atTop, IntegrableOn (χ m) (Ioi 0))
    (hg : IntegrableOn g (Ioi 0))
    (hbound : ∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ), |Ψ m lam| ≤ g lam)
    (hlim : ∀ lam ∈ Ioi (0 : ℝ), Tendsto (fun m => Ψ m lam) atTop (𝓝 0))
    (hχ : Tendsto (fun m => -(1 / 2) * ∫ lam in Ioi 0, χ m lam) atTop (𝓝 0)) :
    Tendsto ld atTop (𝓝 0) := by
  have hΨ := (tendsto_setIntegral_Ioi_of_dominated
    (hΨi.mono fun m hm => hm.aestronglyMeasurable) hg hbound hlim).const_mul (-(1 / 2))
  rw [mul_zero] at hΨ
  have hsum := hΨ.add hχ
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [heq, hΨi, hχi] with m hm hΨm hχm
  rw [hm, integral_add hΨm hχm]
  ring

/-! ### The four-surface identity with zero modes -/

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

/-- The zero-mode-count cancellation of four AtlasPort surfaces. -/
def ZeroModeCancel : Prop :=
  (Nat.card (ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁ P₁ A₁ H₁))
      : ℝ) -
    Nat.card (ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₀ P₀ A₀ H₀)) -
    Nat.card (ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁' P₁' A₁' H₁')) +
    Nat.card (ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₀' P₀' A₀' H₀')) = 0

/-- Four surfaces with one zero mode each have cancelling zero-mode counts. -/
theorem zeroModeCancel_of_one
    (h₁ : (Nat.card (ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁ P₁ A₁ H₁)) : ℝ) = 1)
    (h₀ : (Nat.card (ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₀ P₀ A₀ H₀)) : ℝ) = 1)
    (h₁' : (Nat.card (ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁' P₁' A₁' H₁')) : ℝ) = 1)
    (h₀' : (Nat.card (ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₀' P₀' A₀' H₀')) : ℝ) = 1) :
    ZeroModeCancel P₁ A₁ H₁ P₀ A₀ H₀ P₁' A₁' H₁' P₀' A₀' H₀' := by
  unfold ZeroModeCancel
  rw [h₁, h₀, h₁', h₀']
  norm_num

/-- **R3d: `Σ± log det* = −½ ∫₀^∞ Σ± Tr(R⁻¹R′) dλ` with zero modes.** For four AtlasPort
surfaces whose zero-mode counts cancel, with cancelling leading and constant heat coefficients,
and four closed forms satisfying `FourSurfaceLaplaceInputs`: the integrand is integrable on
`(0, ∞)` and the double difference of `log det*` is `−½ ∫` of it. -/
theorem atlas_logDet_doubleDifference_eq_integral_kreinTrace_zeroModes
    (hcard : ZeroModeCancel P₁ A₁ H₁ P₀ A₀ H₀ P₁' A₁' H₁' P₀' A₀' H₀')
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
  have hcard' : (Nat.card (ZeroIndex e₁) : ℝ) - Nat.card (ZeroIndex e₀) -
      Nat.card (ZeroIndex f₁) + Nat.card (ZeroIndex f₀) = 0 := hcard
  have hconst' : (E₁.constantTerm - (Nat.card (ZeroIndex e₁) : ℝ)) -
      (E₀.constantTerm - (Nat.card (ZeroIndex e₀) : ℝ)) -
      (G₁.constantTerm - (Nat.card (ZeroIndex f₁) : ℝ)) +
      (G₀.constantTerm - (Nat.card (ZeroIndex f₀) : ℝ)) = 0 := by
    linear_combination hconst - hcard'
  have hDD := doubleDifference_twoTermZetaDerivativeValue_positive
    (complexFibreIntegratedHeatSpectralControl 𝔛₁ P₁ A₁ H₁)
    (complexFibreIntegratedHeatSpectralControl 𝔛₀ P₀ A₀ H₀)
    (complexFibreIntegratedHeatSpectralControl 𝔛₁' P₁' A₁' H₁')
    (complexFibreIntegratedHeatSpectralControl 𝔛₀' P₀' A₀' H₀') E₁ E₀ G₁ G₀
    E₁.time_pos le_rfl E₀.time_pos le_rfl G₁.time_pos le_rfl G₀.time_pos le_rfl hlead hconst'
  have hDeq : ∀ t, doubleDifferenceTrace e₁ e₀ f₁ f₀ t = D t := fun t =>
    doubleDifferenceTrace_eq_of_card hcard' t
  have hInt : IntegrableOn (fun t => D t / t) (Ioi 0) :=
    hDD.1.congr_fun (fun t _ => congrArg (· / t) (hDeq t)) measurableSet_Ioi
  have hVal : twoTermZetaDerivativeValue e₁ E₁ E₁.time -
      twoTermZetaDerivativeValue e₀ E₀ E₀.time -
      twoTermZetaDerivativeValue f₁ G₁ G₁.time + twoTermZetaDerivativeValue f₀ G₀ G₀.time =
      ∫ t in Ioi 0, D t / t := by
    refine hDD.2.trans (setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_)
    exact congrArg (· / t) (hDeq t)
  -- the per-`λ` identity `∫ e^{-λt} D = Φ(λ)/2`
  have hpt : ∀ lam ∈ Ioi (0 : ℝ),
      ∫ t in Ioi 0, Real.exp (-(lam * t)) * D t = (1 / 2) * Φ lam := fun lam hlam =>
    (laplace_heatDoubleDifference P₁ A₁ H₁ P₀ A₀ H₀ P₁' A₁' H₁' P₀' A₀' H₀' hS hlam).2
  have hint := integrableOn_laplace_of_div hInt
  have hΦint : IntegrableOn Φ (Ioi 0) := by
    have h2 : IntegrableOn (fun lam => 2 * ∫ t in Ioi 0, Real.exp (-(lam * t)) * D t) (Ioi 0) :=
      hint.const_mul 2
    refine h2.congr_fun (fun lam hlam => ?_) measurableSet_Ioi
    rw [hpt lam hlam]; ring
  refine ⟨hΦint, ?_⟩
  rw [complexFibreIntegratedZetaDeterminant_log_finitePart,
    complexFibreIntegratedZetaDeterminant_log_finitePart,
    complexFibreIntegratedZetaDeterminant_log_finitePart,
    complexFibreIntegratedZetaDeterminant_log_finitePart]
  have hL : ∫ t in Ioi 0, D t / t = ∫ lam in Ioi 0, (1 / 2) * Φ lam := by
    rw [integral_div_eq_integral_laplace hInt]
    exact setIntegral_congr_fun measurableSet_Ioi hpt
  rw [integral_const_mul] at hL
  linear_combination (-1 : ℝ) * hVal - hL

/-- **R3d without heat coefficients.** As above, with `hlead`, `hconst` derived from an integrable
bound on the integrand (T7, `hlead_hconst_of_laplaceInputs`). -/
theorem atlas_logDet_doubleDifference_zeroModes_of_bound
    (hcard : ZeroModeCancel P₁ A₁ H₁ P₀ A₀ H₀ P₁' A₁' H₁' P₀' A₀' H₀')
    {F₁ : ClosedForm V₁ B₁ W₁} {F₀ : ClosedForm V₀ B₀ W₀}
    {F₁' : ClosedForm V₁' B₁' W₁'} {F₀' : ClosedForm V₀' B₀' W₀'}
    (hS : FourSurfaceLaplaceInputs P₁ A₁ H₁ P₀ A₀ H₀ P₁' A₁' H₁' P₀' A₀' H₀' F₁ F₀ F₁' F₀')
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (hbd : ∀ lam ∈ Ioi (0 : ℝ), |kreinTrace F₁ lam - kreinTrace F₀ lam - kreinTrace F₁' lam +
      kreinTrace F₀' lam| ≤ g lam) :
    IntegrableOn (fun lam => kreinTrace F₁ lam - kreinTrace F₀ lam - kreinTrace F₁' lam +
        kreinTrace F₀' lam) (Ioi 0) ∧
    Real.log (complexFibreIntegratedZetaDeterminant 𝔛₁ P₁ A₁ H₁) -
        Real.log (complexFibreIntegratedZetaDeterminant 𝔛₀ P₀ A₀ H₀) -
        (Real.log (complexFibreIntegratedZetaDeterminant 𝔛₁' P₁' A₁' H₁') -
          Real.log (complexFibreIntegratedZetaDeterminant 𝔛₀' P₀' A₀' H₀')) =
      -(1 / 2) * ∫ lam in Ioi 0, (kreinTrace F₁ lam - kreinTrace F₀ lam -
        kreinTrace F₁' lam + kreinTrace F₀' lam) := by
  obtain ⟨hlead, hconst⟩ :=
    hlead_hconst_of_laplaceInputs P₁ A₁ H₁ P₀ A₀ H₀ P₁' A₁' H₁' P₀' A₀' H₀' hS hg hbd
  exact atlas_logDet_doubleDifference_eq_integral_kreinTrace_zeroModes P₁ A₁ H₁ P₀ A₀ H₀
    P₁' A₁' H₁' P₀' A₀' H₀' hcard hlead hconst hS

end Atlas

end ArithCoh.Jorgenson.JoLu.ScalarLaplace
