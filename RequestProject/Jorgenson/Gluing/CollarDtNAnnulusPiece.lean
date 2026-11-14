module

public import RequestProject.Jorgenson.Gluing.CollarDtNOperatorNormalization

/-!
# The collar energy of the AtlasPort form is `cylEnergy` (gluing route, B4b/B6)

**Combined normalization lemma** (`collar_qt_eq_cylEnergy`). For a smooth section `f` of the
flat-neck plumbing spin line whose ∂̄- and `L²`-coefficients vanish off the neck chart and, in
the neck chart, off the collar `{4|τ| ≤ |z| ≤ ¼}`, the AtlasPort closed form at spectral
parameter `μ` is exactly the flat-cylinder energy of the **shifted** cylinder frame:

  `(atlasClosedForm … γ hγ).qt μ u u = cylEnergy μ L G Gs Gθ`,

with `u` the graph element of `f`, `a = log 4|τ|` (`collarShift`), `L = log ¼ − a`
(`collarLength`), `G(s,θ) = cylFrame ½ F (s + a) θ` and its explicit partial derivatives
`cylFrameS`, `cylFrameθ` (shifted), `F` the neck chart coefficient (`collarG`, `collarGs`,
`collarGθ`). This sums the two halves of the normalization audit
(`flatCollar_integratedDbarEnergy_eq`, `flatCollar_integratedScalarEnergy_eq`), replaces the
`deriv`-defined partials by the explicit ones and shifts `s ↦ s + a`. The trace-space
consequence (`2π · annulusModeQuad ≤ cylEnergy`) is `annulusModeQuad_le_cylEnergy`.

The construction of an annulus *closed form* `Fa` with `Fa.R μ = 2π • annulusDtNOp` is
impossible (`CollarDtNAnnulusPieceObstruction`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real
open Set Filter Topology MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Gluing.NeckTrace
open scoped Manifold ContDiff

/-! ### The shifted cylinder frame -/

/-- The left end `a = log 4|τ|` of the collar log-interval. -/
def collarShift (τ : Parameter) : ℝ := Real.log (4 * ‖τ.value‖)

/-- The collar length `L = log ¼ − log 4|τ|`. -/
def collarLength (τ : Parameter) : ℝ := Real.log (1 / 4) - collarShift τ

/-- The shifted cylinder frame `G(s, θ) = cylFrame ½ F (s + a) θ`, `s ∈ [0, L]`. -/
def collarG (τ : Parameter) (F : ℂ → ℂ) (s θ : ℝ) : ℂ := cylFrame (1 / 2) F (s + collarShift τ) θ

/-- `∂_s` of the shifted frame. -/
def collarGs (τ : Parameter) (F : ℂ → ℂ) (s θ : ℝ) : ℂ :=
  cylFrameS (1 / 2) F (s + collarShift τ) θ

/-- `∂_θ` of the shifted frame. -/
def collarGθ (τ : Parameter) (F : ℂ → ℂ) (s θ : ℝ) : ℂ :=
  cylFrameθ (1 / 2) F (s + collarShift τ) θ

theorem collarLogInterval_subset_strip (τ : Parameter) :
    collarLogInterval τ ⊆ Ioo (Real.log ‖τ.value‖) 0 := by
  have h0 : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  intro s hs
  refine ⟨lt_of_lt_of_le (Real.log_lt_log h0 (by linarith)) hs.1, lt_of_le_of_lt hs.2 ?_⟩
  exact Real.log_neg (by norm_num) (by norm_num)

theorem cyl_mem_neck_of_strip (τ : Parameter) {s : ℝ} (hs : s ∈ Ioo (Real.log ‖τ.value‖) 0)
    (θ : ℝ) : cyl s θ ∈ τ.neck := by
  have h0 : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  change ‖τ.value‖ < ‖cyl s θ‖ ∧ ‖cyl s θ‖ < 1
  rw [norm_cyl]
  refine ⟨?_, Real.exp_lt_one_iff.mpr hs.2⟩
  rw [← Real.exp_log h0]; exact Real.exp_lt_exp.mpr hs.1

/-- **The analytic core**: for `F` whose cylinder frame is `C¹` on the neck strip, the sum of
the two collar integrals of the normalization audit is `cylEnergy` of the shifted frame. -/
theorem collar_integrals_eq_cylEnergy (τ : Parameter) (hτ : 16 * ‖τ.value‖ ≤ 1) (F : ℂ → ℂ)
    (hG : CylinderC1 (1 / 2) (Real.log ‖τ.value‖) 0 (cylFrame (1 / 2) F) (cylFrameS (1 / 2) F)
      (cylFrameθ (1 / 2) F)) (μ : ℝ) :
    (∫ s in collarLogInterval τ, ∫ θ in -π..π,
        1 / 4 * ‖collarFrameS F s θ + Complex.I * collarFrameΘ F s θ‖ ^ 2) +
      μ * (∫ s in collarLogInterval τ, ∫ θ in -π..π, ‖cylFrame (1 / 2) F s θ‖ ^ 2) =
      cylEnergy μ (collarLength τ) (collarG τ F) (collarGs τ F) (collarGθ τ F) := by
  have hsub := collarLogInterval_subset_strip τ
  have e₁ : (∫ s in collarLogInterval τ, ∫ θ in -π..π,
      1 / 4 * ‖collarFrameS F s θ + Complex.I * collarFrameΘ F s θ‖ ^ 2) =
      ∫ s in collarLogInterval τ, ∫ θ in -π..π,
        1 / 4 * ‖cylFrameS (1 / 2) F s θ + Complex.I * cylFrameθ (1 / 2) F s θ‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    refine intervalIntegral.integral_congr fun θ _ => ?_
    change 1 / 4 * ‖collarFrameS F s θ + Complex.I * collarFrameΘ F s θ‖ ^ 2 = _
    rw [collarFrameS, collarFrameΘ, (hG.deriv_s s (hsub hs) θ).deriv,
      (hG.deriv_θ s (hsub hs) θ).deriv]
  rw [e₁]
  have c₁ : ContinuousOn (Function.uncurry fun s θ =>
      1 / 4 * ‖cylFrameS (1 / 2) F s θ + Complex.I * cylFrameθ (1 / 2) F s θ‖ ^ 2)
      (Ioo (Real.log ‖τ.value‖) 0 ×ˢ univ) :=
    continuousOn_const.mul ((hG.cont_s.add (continuousOn_const.mul hG.cont_θ)).norm.pow 2)
  have c₂ : ContinuousOn (Function.uncurry fun s θ => ‖cylFrame (1 / 2) F s θ‖ ^ 2)
      (Ioo (Real.log ‖τ.value‖) 0 ×ˢ univ) := hG.cont.norm.pow 2
  have i₁ : IntegrableOn (fun s => ∫ θ in -π..π,
      1 / 4 * ‖cylFrameS (1 / 2) F s θ + Complex.I * cylFrameθ (1 / 2) F s θ‖ ^ 2)
      (collarLogInterval τ) := ((continuousOn_intervalIntegral_param c₁ (-π) π).mono hsub).integrableOn_compact
    (μ := volume) isCompact_Icc
  have i₂ : IntegrableOn (fun s => ∫ θ in -π..π, ‖cylFrame (1 / 2) F s θ‖ ^ 2)
      (collarLogInterval τ) := ((continuousOn_intervalIntegral_param c₂ (-π) π).mono hsub).integrableOn_compact
    (μ := volume) isCompact_Icc
  rw [← integral_const_mul, ← integral_add i₁ (i₂.const_mul μ)]
  have hab : collarShift τ ≤ Real.log (1 / 4) :=
    Real.log_le_log (by have := norm_pos_iff.mpr τ.nonzero; positivity) (by linarith)
  unfold cylEnergy collarG collarGs collarGθ
  rw [intervalIntegral.integral_comp_add_right
    (fun s => ∫ θ in -π..π, (1 / 4 * ‖cylFrameS (1 / 2) F s θ + Complex.I *
      cylFrameθ (1 / 2) F s θ‖ ^ 2 + μ * ‖cylFrame (1 / 2) F s θ‖ ^ 2)),
    zero_add, collarLength, sub_add_cancel, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc]
  refine (setIntegral_congr_fun measurableSet_Icc fun s hs => ?_).symm
  have k₁ := continuous_slice c₁ (hsub hs)
  have k₂ := continuous_slice c₂ (hsub hs)
  have k₃ : Continuous fun θ => μ * ‖cylFrame (1 / 2) F s θ‖ ^ 2 := continuous_const.mul k₂
  rw [intervalIntegral.integral_add (k₁.intervalIntegrable (-π) π) (k₃.intervalIntegrable (-π) π),
    intervalIntegral.integral_const_mul μ]

section Collar

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))

/-- **The neck chart coefficient's cylinder frame is in the regularity class** on the strip
`(log |τ|, 0)` (the neck `|τ| < |z| < 1`). -/
theorem cylinderC1_neck
    (f : complexFibreOpenSmoothLineZeroSubmodule (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤) :
    CylinderC1 (1 / 2) (Real.log ‖τ.value‖) 0 (cylFrame (1 / 2) (chartRep _ f (Sum.inr ())))
      (cylFrameS (1 / 2) (chartRep _ f (Sum.inr ())))
      (cylFrameθ (1 / 2) (chartRep _ f (Sum.inr ()))) :=
  cylinderC1_cylFrame (1 / 2)
    (complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (Sum.inr ())).open_target
    ((chartRep_contDiffOn (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) f
      (Sum.inr ())).of_le (by exact_mod_cast le_top)) fun s hs θ => by
      rw [NeckTrace.plumbingSpinLineAtlas_neck_target]; exact cyl_mem_neck_of_strip τ hs θ

variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
variable {Bd : Type*} [NormedAddCommGroup Bd] [InnerProductSpace ℝ Bd] [CompleteSpace Bd]
  (γ : Realify (complexFibreIntegratedGlobalGraph (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) →L[ℝ] Bd)
  (hγ : Function.Surjective γ)

/-- **Combined collar normalization.** For a smooth section supported (∂̄- and `L²`-coefficients)
in the collar of the neck chart, the AtlasPort form `qt μ` of its graph element is the
flat-cylinder energy `cylEnergy μ L` of the shifted cylinder frame (no `(2π)⁻¹`). -/
theorem collar_qt_eq_cylEnergy (hτ : 16 * ‖τ.value‖ ≤ 1) (μ : ℝ)
    (f : ComplexFibreLineEnergySection (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))
    (hsupp_dbar : ∀ i z, z ∈ (complexFibreLineFrameChart _ i).target →
      (complexFibreLineFrameChart _ i).symm z ∉
        (complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
          (Sum.inr ())).source →
        complexFibreOriginalLineDbarCoefficient _
          (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z = 0)
    (hcol_dbar : ∀ z, z ∉ collarSet τ →
      complexFibreOriginalLineDbarCoefficient _
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ()) z = 0)
    (hsupp : ∀ i z, z ∈ (complexFibreLineFrameChart _ i).target →
      (complexFibreLineFrameChart _ i).symm z ∉
        (complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
          (Sum.inr ())).source →
        complexFibreOriginalLineCoefficient _
          (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z = 0)
    (hcol : ∀ z, z ∉ collarSet τ →
      complexFibreOriginalLineCoefficient _
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ()) z = 0) :
    (atlasClosedForm _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) γ hγ).qt μ
        (Realify.up (complexFibreIntegratedGlobalGraphOfSmooth _ Pt _ _ f))
        (Realify.up (complexFibreIntegratedGlobalGraphOfSmooth _ Pt _ _ f)) =
      cylEnergy μ (collarLength τ)
        (collarG τ (chartRep _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ())))
        (collarGs τ (chartRep _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ())))
        (collarGθ τ (chartRep _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ()))) := by
  rw [Krein.ClosedForm.qt_apply, real_inner_self_eq_norm_sq, atlasClosedForm_q_ofSmooth,
    atlasClosedForm_ι_ofSmooth,
    flatCollar_integratedDbarEnergy_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt _ hsupp_dbar hcol_dbar,
    flatCollar_integratedScalarEnergy_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt _ hsupp hcol]
  exact collar_integrals_eq_cylEnergy τ hτ _ (cylinderC1_neck B τ S P e₁ e₂ he₁ he₂ hcharts _) μ

end Collar

end ArithCoh.Jorgenson.Gluing.CollarDtN
