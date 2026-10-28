module

public import RequestProject.Archimedean.ComplexFibreCutoffIntegratedEquation
public import RequestProject.Archimedean.ComplexFibreCutoffResolventDerivativeTriangle
public import RequestProject.Archimedean.ChartHeatLocalResidualResolventEquation
public import RequestProject.Archimedean.ChartHeatLocalVolterraDefectOperator
public import RequestProject.Archimedean.HeatTestedDuhamelMultiplier
public import RequestProject.Archimedean.ComplexFibreCutoffCorrectedWeakDefect
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolventEquation
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolventFamilies
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalVolterraDefectOperator
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreCutoffResolventDerivativeTriangle
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreCutoffResolventGraphConvolution

/-! The actual selected-cutoff corrected action obeys the original tested
weak equation with its literal (1-psi squared) Phi defect. It is not treated
as homogeneous: the genuine initial multiplier and the defect both remain. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean.UHG.L

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance cutoffCorrectedWeakPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)
  (j : P.frames)
  (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (LD : LocalEnvelopeData (A.weight j.val) (H.weight j.val) (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ)
  (hψsupport : tsupport ψ ⊆ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
  (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)

local notation "Y" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "Q" => chartSourceFrozenOperatorTotal (A.weight j.val) (A.smooth j.val)
  (A.positive j.val) ψ ψ hψ hψ
local notation "E" => chartCompactResidualSchurFamily (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val)
  (postcompComplex ψ) (postcompComplex ψ) (chartHeatLocalComplexCutoff_norm_le ψ hψ)
local notation "Φ" => chartHeatLocalResidualResolvent (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "τ" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "b" => LD.Cr
local notation "M" => chartCutoffL2Multiplier ψ ψ hψ hψ
local notation "g" => complexFibreCutoffGraphIntegral C σ hSmooth L P A H j ψ ψ
local notation "ℓ" => complexFibreReceivingTestFunctional C σ hSmooth L P A H f j
local notation "v" => LinearEquiv.symm (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H) f
local notation "m" => innerSL ℂ (complexFibreLineL2SmoothDbar C σ hSmooth L P H A v)
local notation "Defect" => chartHeatLocalVolterraDefectOperator (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD

local instance cutoffCorrectedWeakGraphComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance cutoffCorrectedWeakGraphReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance cutoffCorrectedWeakFormReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

include hψsupport in
theorem complexFibreCutoffCorrected_integrated_defect_test
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    ℓ (Q t u - ∫ s in Ioo 0 t, Q (t-s) (Φ s u)) =
      ℓ (M u) -
        (∫ r in Ioo 0 t, m (D (g r u) - ∫ s in Ioo 0 r, D (g (r-s) (Φ s u)))) +
        ∫ r in Ioo 0 t, ℓ (Defect r u) := by
  have hb := LD.Cr_nonneg
  have hEc (w : ChartL2) (r : ℝ) (hr : 0 < r) : ContinuousAt (fun s => E s w) r :=
    chartCompactResidualSchurFamily_continuousAt _ _ _ _ _ _ _ _ _ w hr
  have hEnorm (r : ℝ) (hr : r ∈ Ioo 0 t) : ‖E r‖ ≤ b*(Real.sqrt r)⁻¹ := by
    rw [← chartHeatLocalResidualSchurFamily_operator (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ hr.1]
    simpa only [div_eq_mul_inv] using chartHeatLocalResidualSchurFamily_norm_le
      (A.weight j.val) (H.weight j.val) (A.smooth j.val) (H.smooth j.val)
      (A.positive j.val) (H.positive j.val) ψ hψ LD hr.1 (hr.2.le.trans htτ)
  have hΦm (r : ℝ) (hrτ : r ≤ τ) :
      AEStronglyMeasurable (fun s => Φ s u) (volume.restrict (Ioo 0 r)) :=
    chartHeatLocalResidualResolvent_aestronglyMeasurable (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD u r hrτ
  have hΦnorm (s : ℝ) (hs : s ∈ Ioo 0 t) : ‖Φ s u‖ ≤ (2*b*‖u‖)*(Real.sqrt s)⁻¹ :=
    chartHeatLocalResidualResolvent_apply_norm_le (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD u
      hs.1 (hs.2.le.trans htτ)
  have hφi : IntegrableOn (fun s => Φ s u) (Ioo 0 t) :=
    chartHeatLocalResidualResolvent_integrableOn (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD u ht htτ
  have hei (r : ℝ) (hr : r ∈ Ioo 0 t) :
      IntegrableOn (fun s => E (r-s) (Φ s u)) (Ioo 0 r) := by
    apply positiveStrongAction_shift_integrable E hEc (fun s => Φ s u) hr.1
      (hΦm r (hr.2.le.trans htτ)) hb (by positivity : 0 ≤ 2*b*‖u‖)
    · exact fun a ha => hEnorm a ⟨ha.1,ha.2.trans hr.2⟩
    · exact fun s hs => hΦnorm s ⟨hs.1,hs.2.trans hr.2⟩
  have hep := positiveStrongAction_triangle_integrable E hEc (fun s => Φ s u)
    (hΦm t htτ) hb (by positivity : 0 ≤ 2*b*‖u‖) hEnorm hΦnorm
  have hdp := complexFibreCutoffResolvent_derivative_triangle_integrable
    C σ hSmooth L P A H j ψ hψ LD hψsupport ht htτ u
  have hdpm : Integrable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then m (D (g (p.1-p.2) (Φ p.2 u))) else 0)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
    apply ((m).integrable_comp hdp).congr
    exact Eventually.of_forall fun p => by
      by_cases hp : p.2 < p.1 <;> simp only [hp,ite_true,ite_false,map_zero]
  have hepl : Integrable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then ℓ (E (p.1-p.2) (Φ p.2 u)) else 0)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
    apply ((ℓ).integrable_comp hep).congr
    exact Eventually.of_forall fun p => by
      by_cases hp : p.2 < p.1 <;> simp only [hp,ite_true,ite_false,map_zero]
  have hd (r : ℝ) (hr : r ∈ Ioo 0 t) :
      IntegrableOn (fun s => D (g (r-s) (Φ s u))) (Ioo 0 r) :=
    (complexFibreCutoffResolventGraphIntegrand_integrable C σ hSmooth L P A H j ψ hψ LD
      hψsupport hr.1 (hr.2.le.trans htτ) u).2
  have hDuhamel := heatTestedDuhamelMultiplier ℓ m M Q E (fun r w => D (g r w))
    (fun s => Φ s u) t hφi
    (complexFibreCutoffResolventComposition_integrable C σ hSmooth L P A H j ψ hψ LD ht htτ u)
    hd hei hdpm hepl (fun s hs => by
      have heq := complexFibreCutoffHeatOperator_integrated_test_allL2
        C σ hSmooth L P A H j ψ ψ hψ hψ hψsupport f (Φ s u) (sub_pos.mpr hs.2)
      change ℓ (Q (t-s) (Φ s u)) = ℓ (M (Φ s u)) +
        ∫ a in Ioo 0 (t-s), ℓ (E a (Φ s u)) - m (D (g a (Φ s u))) at heq
      refine heq.trans (congrArg (fun z : ℂ => ℓ (M (Φ s u)) + z) ?_)
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      change ℓ (E a (Φ s u)) - m (D (g a (Φ s u))) =
        -m (D (g a (Φ s u))) + ℓ (E a (Φ s u))
      ring)
  have hInitial : ℓ (Q t u) = ℓ (M u) + ∫ r in Ioo 0 t, -m (D (g r u)) + ℓ (E r u) := by
    have heq := complexFibreCutoffHeatOperator_integrated_test_allL2
      C σ hSmooth L P A H j ψ ψ hψ hψ hψsupport f u ht
    change ℓ (Q t u) = ℓ (M u) +
      ∫ r in Ioo 0 t, ℓ (E r u) - m (D (g r u)) at heq
    refine heq.trans (congrArg (fun z : ℂ => ℓ (M u) + z) ?_)
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    change ℓ (E r u) - m (D (g r u)) = -m (D (g r u)) + ℓ (E r u)
    ring
  have hResolvent (r : ℝ) (hr : r ∈ Ioo 0 t) :
      E r u = Φ r u + ∫ s in Ioo 0 r, E (r-s) (Φ s u) := by
    exact (eq_sub_iff_add_eq.mp (chartHeatLocalResidualResolvent_vector_equation
      (A.weight j.val) (H.weight j.val) (A.smooth j.val) (H.smooth j.val)
      (A.positive j.val) (H.positive j.val) ψ hψ LD hr.1 (hr.2.le.trans htτ) u)).symm
  have hcancel := heatTestedVolterraMultiplierDefect ℓ m M t u (Q t u)
    (∫ s in Ioo 0 t, Q (t-s) (Φ s u))
    (fun r => D (g r u)) (fun r => ∫ s in Ioo 0 r, D (g (r-s) (Φ s u)))
    (fun r => E r u) (fun r => Φ r u) (fun r => ∫ s in Ioo 0 r, E (r-s) (Φ s u))
    (complexFibreCutoffGraphIntegral_derivative_integrableOn C σ hSmooth L P A H j ψ ψ hψ hψ hψsupport u ht)
    (complexFibreCutoffResolvent_derivative_convolution_integrableOn C σ hSmooth L P A H j ψ hψ LD hψsupport ht htτ u)
    hφi (heatTimeTriangle_integrable_rows (fun r s => E (r-s) (Φ s u)) t hep)
    hInitial hDuhamel hResolvent
  simpa only [chartHeatLocalVolterraDefectOperator_apply] using hcancel

end ArithCoh.Archimedean.UHG.L