module

public import RequestProject.Jorgenson.Gluing.NeckTracePlumbing

/-!
# The flat collar: AtlasPort energies are flat-cylinder energies (gluing route, B4b link)

The missing link between the flat-neck metric of `FlatNeckMetric` and the circle traces of
`NeckTrace*`.

**Fibre data.** On the plumbing fibre `Fiber B τ` with the plumbing spin line
`plumbingSpinLineAtlas` (charts `differentialChart`, neck chart `Sum.inr ()`, target `τ.neck`),
the flat-neck metric `flatFibreMetric = e^Φ · grafted`, `Φ = flatNeckWeight`, gives

* `flatFibreMetric_neck_weight`: on the whole neck its chart density is `flatNeckDensity`;
* `flatFibreMetric_collar_weight`: on the **collar** `{4|τ| ≤ |z| ≤ ¼}` it is exactly `|z|⁻²`
  (`|dz|²/|z|²`, from `flatNeckDensity_central`);
* `flatFibreSpinArea_collar`: the AtlasPort area density of the flat-neck spin data
  (`spinAnalyticArea … flatFibreMetric`, the one of `flatFibreSpinLogDet`) is `|z|⁻²` there;
* `flatFibreSpinMetric_collar`: the spin line metric (`spinAnalyticMetric`, i.e.
  `H = A^{-1/2}`, the `(dz)^{1/2}`-normalized metric) is exactly `H = |z|` there.

So on the collar the AtlasPort energy densities of a smooth section `f` with chart coefficient
`F = chartRep f (Sum.inr ())` are (`flatCollar_dbarDensity`, `flatCollar_scalarDensity`)

  `H |∂̄F|² = |z| |∂̄F|²`,   `A H |F|² = |z|⁻¹ |F|²`.

**Cylinder frame.** With `z = e^{s+iθ}` (`cyl`) and the frame `(dζ)^{1/2} = z^{-1/2}(dz)^{1/2}`
the section is `G(s,θ) = e^{τ(s+iθ)} F(e^{s+iθ})` (`cylFrame τ F`, twist `τ = ½` NS, `τ = 0`
scalar). Pointwise (`cylFrame_dbar`): `∂_s G + i ∂_θ G = e^{τ(s+iθ)} · 2 z̄ ∂̄F`, since
`τ + i(iτ) = 0`. Hence with `dx dy = e^{2s} ds dθ` (`integral_cyl_eq`):

* `flatCollar_dbarDensity_cyl`: `e^{2s} · H|∂̄F|² = ¼ |∂_s G + i ∂_θ G|²`;
* `flatCollar_scalarDensity_cyl`: `e^{2s} · A H |F|² = |G|²`.

That is: on the collar the AtlasPort ∂̄-energy and `L²` mass **are exactly** the flat-cylinder
energies `¼ ∫∫ |(∂_s + i∂_θ) G|²` and `∫∫ |G|²`; in the Fourier mode `e^{iνθ}`, `ν ∈ ½ + ℤ`
(`G = Σ g_ν(s) e^{iνθ}`), `(∂_s + i∂_θ) ↦ g_ν' − ν g_ν`, the integrand of `modeDbarEnergy ν`
(`KreinAtlasCircle`) and of the mode blocks of `CollarDtNMode`.
-/

@[expose] public noncomputable section

open Set ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Gluing.NeckTrace
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### The flat-neck density from the log-ratio weight -/

section Density

variable (τ : Parameter) (A₁ A₂ : ℂ → ℝ)

/-- `e^{Φ} · grafted = flat` on the neck. -/
theorem exp_flatNeckLogRatio_mul {z : ℂ} (hz : z ∈ τ.neck) (hA₁ : 0 < A₁ z)
    (hA₂ : 0 < A₂ (neckSwap τ z)) :
    Real.exp (flatNeckLogRatio τ A₁ A₂ z) * neckDensity τ A₁ A₂ z = flatNeckDensity τ A₁ A₂ z := by
  classical
  have hf := flatNeckDensity_pos τ A₁ A₂ hz hA₁ hA₂
  have hn := neckDensity_pos τ A₁ A₂ hz hA₁ hA₂
  simp only [flatNeckLogRatio]
  rw [if_pos hz]
  rw [Real.exp_log (div_pos hf hn), div_mul_cancel₀ _ hn.ne']

/-- The collar `{4|τ| ≤ |z| ≤ ¼}` lies in the central flat annulus. -/
theorem collar_central {z : ℂ} (h₁ : 4 * ‖τ.value‖ ≤ ‖z‖) (h₂ : ‖z‖ ≤ 1 / 4) :
    z ∈ τ.neck ∧ ‖z‖ ≤ 1 / 4 ∧ ‖neckSwap τ z‖ ≤ 1 / 4 := by
  have ht : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  have hz : 0 < ‖z‖ := by linarith
  refine ⟨annulus_subset_neck τ (r₂ := 1 / 4) (by norm_num) ⟨h₁, h₂⟩, h₂, ?_⟩
  rw [neckSwap, norm_div, div_le_iff₀ hz]
  linarith

theorem collar_flatNeckDensity {z : ℂ} (h₁ : 4 * ‖τ.value‖ ≤ ‖z‖) (h₂ : ‖z‖ ≤ 1 / 4) :
    flatNeckDensity τ A₁ A₂ z = (‖z‖ ^ 2)⁻¹ := by
  obtain ⟨hz, ha, hb⟩ := collar_central τ h₁ h₂
  exact flatNeckDensity_central τ A₁ A₂ hz ha hb

end Density

/-! ### The flat-neck fibre data on the collar -/

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))

/-- **The flat-neck metric on the neck chart** is `flatNeckDensity` on the whole neck. -/
theorem flatFibreMetric_neck_weight {z : ℂ} (hz : z ∈ τ.neck) :
    (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂).weight (Sum.inr ()) z =
      flatNeckDensity τ (A.weight ⟨B.first, he₁ ▸ hcharts e₁⟩)
        (A.weight ⟨B.second, he₂ ▸ hcharts e₂⟩) z := by
  rw [PaperJ.conformalAtlasMetric_weight, flatNeckWeight_chart, one_mul,
    plumbingSpinAtlasMetric_neck_weight B τ S hcharts _ _ A hz]
  exact exp_flatNeckLogRatio_mul τ _ _ hz
    (baseMetric_marked_pos A _ B.first_disk z (neck_mem_ball hz))
    (baseMetric_marked_pos A _ B.second_disk _ (neck_mem_ball (neckSwap_mem τ hz)))

/-- **The flat-neck metric is exactly `|dz|²/|z|²` on the collar** `{4|τ| ≤ |z| ≤ ¼}`. -/
theorem flatFibreMetric_collar_weight {z : ℂ} (h₁ : 4 * ‖τ.value‖ ≤ ‖z‖) (h₂ : ‖z‖ ≤ 1 / 4) :
    (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂).weight (Sum.inr ()) z = (‖z‖ ^ 2)⁻¹ := by
  rw [flatFibreMetric_neck_weight B τ S e₁ e₂ he₁ he₂ hcharts A (collar_central τ h₁ h₂).1,
    collar_flatNeckDensity τ _ _ h₁ h₂]

/-- The flat-neck spin area density (that of `flatFibreSpinLogDet`). -/
abbrev flatFibreSpinArea :
    ComplexFibreSmoothAreaDensity (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) :=
  spinAnalyticArea (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂)

/-- The flat-neck spin line metric (that of `flatFibreSpinLogDet`). -/
abbrev flatFibreSpinMetric :
    ComplexFibreSmoothLineCoefficientMetric (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) :=
  spinAnalyticMetric (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂)

/-- **Area density on the collar**: `A = |z|⁻²`. -/
theorem flatFibreSpinArea_collar {z : ℂ} (h₁ : 4 * ‖τ.value‖ ≤ ‖z‖) (h₂ : ‖z‖ ≤ 1 / 4) :
    (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A).weight (Sum.inr ()) z = (‖z‖ ^ 2)⁻¹ :=
  flatFibreMetric_collar_weight B τ S e₁ e₂ he₁ he₂ hcharts A h₁ h₂

/-- **Spin line metric on the collar**: `H = A^{-1/2} = |z|`, the `(dz)^{1/2}`-normalized
metric of the flat cylinder. -/
theorem flatFibreSpinMetric_collar {z : ℂ} (h₁ : 4 * ‖τ.value‖ ≤ ‖z‖) (h₂ : ‖z‖ ≤ 1 / 4) :
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A).weight (Sum.inr ()) z = ‖z‖ := by
  change spinFrameMetric (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂) (Sum.inr ()) z = ‖z‖
  rw [spinFrameMetric, flatFibreMetric_collar_weight B τ S e₁ e₂ he₁ he₂ hcharts A h₁ h₂,
    Real.sqrt_inv, Real.sqrt_sq (norm_nonneg _), one_div, inv_inv]

/-- The collar lies in the neck-chart target. -/
theorem collar_mem_target {z : ℂ} (h₁ : 4 * ‖τ.value‖ ≤ ‖z‖) (h₂ : ‖z‖ ≤ 1 / 4) :
    z ∈ (AtlasPort.complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (Sum.inr ())).target := by
  rw [plumbingSpinLineAtlas_neck_target]; exact (collar_central τ h₁ h₂).1

/-- **The ∂̄-energy density on the collar**: `H |∂̄F|² = |z| |∂̄F|²`. -/
theorem flatCollar_dbarDensity
    (f : complexFibreOpenSmoothLineZeroSubmodule (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
    {z : ℂ} (h₁ : 4 * ‖τ.value‖ ≤ ‖z‖) (h₂ : ‖z‖ ≤ 1 / 4) :
    AtlasPort.complexFibreLineDbarEnergyDensity _ (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f
        (Sum.inr ()) z =
      ‖z‖ * ‖localDbar (chartRep _ f (Sum.inr ())) z‖ ^ 2 := by
  rw [AtlasPort.complexFibreLineDbarEnergyDensity, flatFibreSpinMetric_collar B τ S P e₁ e₂ he₁ he₂ hcharts A h₁ h₂,
    AtlasPort.complexFibreOriginalLineDbarCoefficient_eq_representative _ f _
      (collar_mem_target B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₂), Complex.normSq_eq_norm_sq]
  rfl

/-- **The `L²` density on the collar**: `A H |F|² = |z|⁻¹ |F|²`. -/
theorem flatCollar_scalarDensity
    (f : complexFibreOpenSmoothLineZeroSubmodule (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
    {z : ℂ} (h₁ : 4 * ‖τ.value‖ ≤ ‖z‖) (h₂ : ‖z‖ ≤ 1 / 4) :
    AtlasPort.complexFibreLineScalarEnergyDensity _ (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f (Sum.inr ()) z =
      ‖z‖⁻¹ * ‖chartRep _ f (Sum.inr ()) z‖ ^ 2 := by
  have hz : 0 < ‖z‖ := by
    have := norm_pos_iff.mpr τ.nonzero; linarith
  rw [AtlasPort.complexFibreLineScalarEnergyDensity, flatFibreSpinArea_collar B τ S P e₁ e₂ he₁ he₂ hcharts A h₁ h₂,
    flatFibreSpinMetric_collar B τ S P e₁ e₂ he₁ he₂ hcharts A h₁ h₂,
    AtlasPort.complexFibreOriginalLineCoefficient_eq_representative _ f _
      (collar_mem_target B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₂), Complex.normSq_eq_norm_sq]
  change (‖z‖ ^ 2)⁻¹ * (‖z‖ * ‖chartRep _ f (Sum.inr ()) z‖ ^ 2) = _
  field_simp

end Fibre

/-! ### The cylinder frame -/

section Cylinder

/-- The section in the cylinder frame: `G(s,θ) = e^{τ(s+iθ)} F(e^{s+iθ})`. -/
def cylFrame (τ : ℝ) (F : ℂ → ℂ) (s θ : ℝ) : ℂ :=
  Complex.exp ((τ : ℂ) * ((s : ℂ) + (θ : ℂ) * Complex.I)) * F (cyl s θ)

theorem norm_cylFrame_exp (τ s θ : ℝ) :
    ‖Complex.exp ((τ : ℂ) * ((s : ℂ) + (θ : ℂ) * Complex.I))‖ = Real.exp (τ * s) := by
  rw [Complex.norm_exp]; congr 1; simp

variable {F : ℂ → ℂ} {τ s θ : ℝ}

theorem hasDerivAt_cylFrame_s (hF : DifferentiableAt ℝ F (cyl s θ)) :
    HasDerivAt (fun s => cylFrame τ F s θ)
      ((τ : ℂ) * cylFrame τ F s θ + Complex.exp ((τ : ℂ) * ((s : ℂ) + (θ : ℂ) * Complex.I)) *
        fderiv ℝ F (cyl s θ) (cyl s θ)) s := by
  have he : HasDerivAt (fun s : ℝ => Complex.exp ((τ : ℂ) * ((s : ℂ) + (θ : ℂ) * Complex.I)))
      (Complex.exp ((τ : ℂ) * ((s : ℂ) + (θ : ℂ) * Complex.I)) * (τ : ℂ)) s := by
    have h1 : HasDerivAt (fun s : ℝ => (τ : ℂ) * ((s : ℂ) + (θ : ℂ) * Complex.I)) (τ : ℂ) s := by
      have := ((hasDerivAt_id s).ofReal_comp.add_const ((θ : ℂ) * Complex.I)).const_mul (τ : ℂ)
      simpa using this
    exact h1.cexp
  have hc : HasDerivAt (fun s => F (cyl s θ)) (fderiv ℝ F (cyl s θ) (cyl s θ)) s :=
    hF.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_cyl_s s θ)
  convert he.mul hc using 1
  simp only [cylFrame]; ring

theorem hasDerivAt_cylFrame_θ (hF : DifferentiableAt ℝ F (cyl s θ)) :
    HasDerivAt (fun θ => cylFrame τ F s θ)
      ((τ : ℂ) * Complex.I * cylFrame τ F s θ +
        Complex.exp ((τ : ℂ) * ((s : ℂ) + (θ : ℂ) * Complex.I)) *
          fderiv ℝ F (cyl s θ) (Complex.I * cyl s θ)) θ := by
  have he : HasDerivAt (fun θ : ℝ => Complex.exp ((τ : ℂ) * ((s : ℂ) + (θ : ℂ) * Complex.I)))
      (Complex.exp ((τ : ℂ) * ((s : ℂ) + (θ : ℂ) * Complex.I)) * ((τ : ℂ) * Complex.I)) θ := by
    have h1 : HasDerivAt (fun θ : ℝ => (τ : ℂ) * ((s : ℂ) + (θ : ℂ) * Complex.I))
        ((τ : ℂ) * Complex.I) θ := by
      have := (((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).const_add (s : ℂ)).const_mul
        (τ : ℂ)
      simpa using this
    exact h1.cexp
  have hc : HasDerivAt (fun θ => F (cyl s θ)) (fderiv ℝ F (cyl s θ) (Complex.I * cyl s θ)) θ :=
    hF.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_cyl_θ s θ)
  convert he.mul hc using 1
  simp only [cylFrame]; ring

/-- **Wirtinger identity in the cylinder frame**:
`∂_s G + i ∂_θ G = e^{τ(s+iθ)} · 2 z̄ ∂̄F(z)`, `z = e^{s+iθ}` (the twist terms cancel). -/
theorem cylFrame_dbar (hF : DifferentiableAt ℝ F (cyl s θ)) {gs gθ : ℂ}
    (hs : HasDerivAt (fun s => cylFrame τ F s θ) gs s)
    (hθ : HasDerivAt (fun θ => cylFrame τ F s θ) gθ θ) :
    gs + Complex.I * gθ = Complex.exp ((τ : ℂ) * ((s : ℂ) + (θ : ℂ) * Complex.I)) *
      (2 * (starRingEnd ℂ) (cyl s θ) * localDbar F (cyl s θ)) := by
  rw [hs.unique (hasDerivAt_cylFrame_s hF), hθ.unique (hasDerivAt_cylFrame_θ hF), localDbar,
    ← add_I_mul_apply_I_mul]
  linear_combination ((τ : ℂ) * cylFrame τ F s θ) * Complex.I_mul_I

/-- `¼ |∂_s G + i ∂_θ G|² = e^{2τs} e^{2s} |∂̄F|²`. -/
theorem norm_sq_cylFrame_dbar (hF : DifferentiableAt ℝ F (cyl s θ)) {gs gθ : ℂ}
    (hs : HasDerivAt (fun s => cylFrame τ F s θ) gs s)
    (hθ : HasDerivAt (fun θ => cylFrame τ F s θ) gθ θ) :
    1 / 4 * ‖gs + Complex.I * gθ‖ ^ 2 =
      Real.exp (τ * s) ^ 2 * Real.exp s ^ 2 * ‖localDbar F (cyl s θ)‖ ^ 2 := by
  rw [cylFrame_dbar hF hs hθ, norm_mul, norm_mul, norm_mul, norm_cylFrame_exp, Complex.norm_conj,
    norm_cyl]
  norm_num
  ring

theorem norm_sq_cylFrame (τ : ℝ) (F : ℂ → ℂ) (s θ : ℝ) :
    ‖cylFrame τ F s θ‖ ^ 2 = Real.exp (τ * s) ^ 2 * ‖F (cyl s θ)‖ ^ 2 := by
  rw [cylFrame, norm_mul, norm_cylFrame_exp]; ring

end Cylinder

/-! ### The collar energies are the flat-cylinder energies -/

section FibreCylinder

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))

theorem collar_cyl_bounds {s θ : ℝ} (h₁ : Real.log (4 * ‖τ.value‖) ≤ s) (h₂ : s ≤ Real.log (1 / 4)) :
    4 * ‖τ.value‖ ≤ ‖cyl s θ‖ ∧ ‖cyl s θ‖ ≤ 1 / 4 := by
  have ht : 0 < 4 * ‖τ.value‖ := by have := norm_pos_iff.mpr τ.nonzero; positivity
  rw [norm_cyl]
  exact ⟨by rw [← Real.exp_log ht]; exact Real.exp_le_exp.mpr h₁,
    by rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4)]; exact Real.exp_le_exp.mpr h₂⟩

theorem chartRep_differentiableAt
    (f : complexFibreOpenSmoothLineZeroSubmodule (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
    {z : ℂ} (h₁ : 4 * ‖τ.value‖ ≤ ‖z‖) (h₂ : ‖z‖ ≤ 1 / 4) :
    DifferentiableAt ℝ (chartRep _ f (Sum.inr ())) z := by
  have hz := collar_mem_target B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₂
  exact ((chartRep_contDiffOn _ f _).contDiffAt
    ((AtlasPort.complexFibreLineFrameChart _ _).open_target.mem_nhds hz)).differentiableAt (by simp)

/-- **Collar ∂̄-energy = flat-cylinder energy** (NS frame, twist `½`): at `z = e^{s+iθ}` in the
collar, `e^{2s} · H |∂̄F|² = ¼ |∂_s G + i ∂_θ G|²`, `G = cylFrame ½ F`. -/
theorem flatCollar_dbarDensity_cyl
    (f : complexFibreOpenSmoothLineZeroSubmodule (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
    {s θ : ℝ} (h₁ : Real.log (4 * ‖τ.value‖) ≤ s) (h₂ : s ≤ Real.log (1 / 4)) {gs gθ : ℂ}
    (hs : HasDerivAt (fun s => cylFrame (1 / 2) (chartRep _ f (Sum.inr ())) s θ) gs s)
    (hθ : HasDerivAt (fun θ => cylFrame (1 / 2) (chartRep _ f (Sum.inr ())) s θ) gθ θ) :
    Real.exp s ^ 2 * AtlasPort.complexFibreLineDbarEnergyDensity _
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f (Sum.inr ()) (cyl s θ) =
      1 / 4 * ‖gs + Complex.I * gθ‖ ^ 2 := by
  obtain ⟨b₁, b₂⟩ := collar_cyl_bounds τ (θ := θ) h₁ h₂
  rw [flatCollar_dbarDensity B τ S P e₁ e₂ he₁ he₂ hcharts A f b₁ b₂,
    norm_sq_cylFrame_dbar (chartRep_differentiableAt B τ S P e₁ e₂ he₁ he₂ hcharts f b₁ b₂) hs hθ,
    norm_cyl]
  have : Real.exp (1 / 2 * s) ^ 2 = Real.exp s := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [this]; ring

/-- **Collar `L²` density = flat-cylinder density**: `e^{2s} · A H |F|² = |G|²`. -/
theorem flatCollar_scalarDensity_cyl
    (f : complexFibreOpenSmoothLineZeroSubmodule (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
    {s θ : ℝ} (h₁ : Real.log (4 * ‖τ.value‖) ≤ s) (h₂ : s ≤ Real.log (1 / 4)) :
    Real.exp s ^ 2 * AtlasPort.complexFibreLineScalarEnergyDensity _
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f (Sum.inr ()) (cyl s θ) =
      ‖cylFrame (1 / 2) (chartRep _ f (Sum.inr ())) s θ‖ ^ 2 := by
  obtain ⟨b₁, b₂⟩ := collar_cyl_bounds τ (θ := θ) h₁ h₂
  rw [flatCollar_scalarDensity B τ S P e₁ e₂ he₁ he₂ hcharts A f b₁ b₂, norm_sq_cylFrame, norm_cyl]
  have : Real.exp (1 / 2 * s) ^ 2 = Real.exp s := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [this]
  have := Real.exp_pos s
  field_simp

end FibreCylinder

end ArithCoh.Jorgenson.Gluing.CollarDtN
