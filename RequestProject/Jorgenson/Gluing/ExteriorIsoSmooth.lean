module

public import RequestProject.Jorgenson.Gluing.ExteriorIsoReduce
public import RequestProject.Jorgenson.Gluing.CapDtNOperator

/-!
# The exterior isometry, part 3: the smooth-section form of the transfer data (T5/T6)

The outside energies of smooth sections on both sides, as integrals:

* fibre (`nsOut_q_smooth`, `nsOut_m_smooth`): for a smooth section `f` of the flat-neck NS
  fibre, `q_out(f) = ∫ H|∂̄f|² (total) − ∫_{ρ₁<|z|≤ρ₂} H|∂̄F_neck|²` and the same for the `L²`
  mass;
* capped base (`capOut_q_smooth`, `capOut_m_smooth`, any `CapCut`): for a smooth section `g`,
  `q_out(g) = ∫ H|∂̄g| (total) − ∫_{|z|<r₁} H|∂̄G_{j₁}|² − ∫_{|z|<r₂} H|∂̄G_{j₂}|²`, likewise
  for the mass.

**`ExteriorSmoothTransfer E U`** packages the remaining *geometric* content of `IX` purely in
terms of smooth sections — a real-linear transfer `E` (fibre sections → capped base sections)
with equal outside energies and masses (as integrals), traces matched by `U` and dense outside
image — and **`ExteriorSmoothTransfer.toData`** turns it into `ExteriorTransferData`, hence into
`IX` (`kerIso`) and the `R`-identity (`R_identity`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Manifold
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.Convergence

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorIso

/-! ### The capped side, any capped two-chart cut -/

section CapGeneric

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  {Ar : ComplexFibreSmoothAreaDensity 𝔛} {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛}
  {wq wm : ℂ → ℝ} {r₁ r₂ : ℝ} (D : CapCut Ar Hm wq wm r₁ r₂)
  (Pt : ComplexFibreFiniteFramePartition 𝔛)
  (hcq : Continuous wq) (hnq : ∀ z, 0 ≤ wq z) (hcm : Continuous wm)
  (hnm : ∀ z, 0 ≤ wm z) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)

/-- **The outside energy of a smooth section of a capped surface.** -/
theorem capOut_q_smooth (g : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm) :
    (twoChartClosedForm Pt Ar Hm D.T).q (gReal Pt g) (gReal Pt g) -
        (capCutKerForm D Pt hcq hnq hcm hnm hr₁ hr₂).q
          (capCutRestr D Pt hcq hnq hcm hnm hr₁ hr₂ (gReal Pt g))
          (capCutRestr D Pt hcq hnq hcm hnm hr₁ hr₂ (gReal Pt g)) =
      complexFibreIntegratedDbarEnergy 𝔛 Pt Hm (complexFibreLineEnergySectionEquiv _ _ _ _ g) -
        ((∫ z, (ball (0 : ℂ) r₁).indicator (complexFibreLineDbarEnergyDensity 𝔛 Hm
            (complexFibreLineEnergySectionEquiv _ _ _ _ g) D.T.c₁.j) z) +
          ∫ z, (ball (0 : ℂ) r₂).indicator (complexFibreLineDbarEnergyDensity 𝔛 Hm
            (complexFibreLineEnergySectionEquiv _ _ _ _ g) D.T.c₂.j) z) := by
  have hR := capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂
  have e : capCutRestr D Pt hcq hnq hcm hnm hr₁ hr₂ (gReal Pt g) =
      gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) (capRestrSmooth D Pt g) :=
    graphRestr_apply hR g
  have h1 : (capCutKerForm D Pt hcq hnq hcm hnm hr₁ hr₂).q
      (gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) (capRestrSmooth D Pt g))
      (gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) (capRestrSmooth D Pt g)) =
      capQb wq r₁ r₂ (capRestrSmooth D Pt g) (capRestrSmooth D Pt g) :=
    gQ_ΦV _ _ _ _ _
  have h2 : (twoChartClosedForm Pt Ar Hm D.T).q (gReal Pt g) (gReal Pt g) =
      complexFibreIntegratedDbarEnergy 𝔛 Pt Hm (complexFibreLineEnergySectionEquiv _ _ _ _ g) :=
    atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ g
  rw [e, h1, h2]
  unfold capQb
  rw [capRestrSmooth_fst, capRestrSmooth_snd, wPair_dbar_cutCoeff _ D.disk₁ D.lt₁ D.wq₁,
    wPair_dbar_cutCoeff _ D.disk₂ D.lt₂ D.wq₂]

/-- **The outside mass of a smooth section of a capped surface.** -/
theorem capOut_m_smooth (g : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm) :
    ‖(twoChartClosedForm Pt Ar Hm D.T).ι (gReal Pt g)‖ ^ 2 -
        (capCutKerForm D Pt hcq hnq hcm hnm hr₁ hr₂).m
          (capCutRestr D Pt hcq hnq hcm hnm hr₁ hr₂ (gReal Pt g))
          (capCutRestr D Pt hcq hnq hcm hnm hr₁ hr₂ (gReal Pt g)) =
      complexFibreIntegratedScalarEnergy 𝔛 Pt Ar Hm
          (complexFibreLineEnergySectionEquiv _ _ _ _ g) -
        ((∫ z, (ball (0 : ℂ) r₁).indicator (complexFibreLineScalarEnergyDensity 𝔛 Ar Hm
            (complexFibreLineEnergySectionEquiv _ _ _ _ g) D.T.c₁.j) z) +
          ∫ z, (ball (0 : ℂ) r₂).indicator (complexFibreLineScalarEnergyDensity 𝔛 Ar Hm
            (complexFibreLineEnergySectionEquiv _ _ _ _ g) D.T.c₂.j) z) := by
  have hR := capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂
  have e : capCutRestr D Pt hcq hnq hcm hnm hr₁ hr₂ (gReal Pt g) =
      gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) (capRestrSmooth D Pt g) :=
    graphRestr_apply hR g
  have h1 : (capCutKerForm D Pt hcq hnq hcm hnm hr₁ hr₂).m
      (gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) (capRestrSmooth D Pt g))
      (gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) (capRestrSmooth D Pt g)) =
      capMb wm r₁ r₂ (capRestrSmooth D Pt g) (capRestrSmooth D Pt g) :=
    gM_ΦV _ _ _ _ _
  have h2 : ‖(twoChartClosedForm Pt Ar Hm D.T).ι (gReal Pt g)‖ ^ 2 =
      complexFibreIntegratedScalarEnergy 𝔛 Pt Ar Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ g) :=
    atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ g
  rw [e, h1, h2]
  unfold capMb
  rw [capRestrSmooth_fst, capRestrSmooth_snd, wPair_mass_cutCoeff _ D.lt₁ D.wm₁,
    wPair_mass_cutCoeff _ D.lt₂ D.wm₂]

end CapGeneric

/-! ### The fibre side and the smooth transfer data -/

section Smooth

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
  (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P))
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
  (L : ℝ) {r₁ r₂ : ℝ}
  (k₁ : Real.sqrt 2 * capRadius L < r₁) (k₁' : r₁ < 1 / 4)
  (k₂ : Real.sqrt 2 * capRadius L < r₂) (k₂' : r₂ < 1 / 4)

set_option maxHeartbeats 1000000 in
/-- **The outside energy of a smooth fibre section.** -/
theorem nsOut_q_smooth (f : FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A Pt) :
    (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).q
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f) -
      (nsAnn τ h₁ h₁₂ h₂).q
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)) =
      complexFibreIntegratedDbarEnergy _ Pt (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (complexFibreLineEnergySectionEquiv _ _ _ _ f) -
        ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineDbarEnergyDensity _
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ())) z := by
  have h := annRestr_graph_q_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f
  change _ - qVa (1 / 2) (Real.log (ρ₂ / ρ₁)) _ _ = _
  rw [h]
  congr 1
  exact atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ f

set_option maxHeartbeats 1000000 in
/-- **The outside mass of a smooth fibre section.** -/
theorem nsOut_m_smooth (f : FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A Pt) :
    ‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).ι
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)‖ ^ 2 -
      (nsAnn τ h₁ h₁₂ h₂).m
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)) =
      complexFibreIntegratedScalarEnergy _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (complexFibreLineEnergySectionEquiv _ _ _ _ f) -
        ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineScalarEnergyDensity _
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ())) z := by
  have h := annRestr_graph_m_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f
  change _ - mVa (1 / 2) (Real.log (ρ₂ / ρ₁)) _ _ = _
  rw [h]
  congr 1
  exact atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ f

/-- **Smooth exterior transfer data**: the geometric content of `IX`, stated on smooth sections.
`E` transfers a smooth fibre section to a smooth section of the matched capped base (through
`exteriorInclusion`; on the cap disks: the neck coefficient, cut off inside the annulus); the
outside energies/masses are equal as integrals, the traces correspond by `U`, and the outside
graph of the image is dense. -/
structure ExteriorSmoothTransfer
    (E : FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A Pt →ₗ[ℝ] CapSec B S P e₁ e₂ he₁ he₂ hcharts A Pc L)
    (U : TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace) : Prop where
  q_eq : ∀ f, complexFibreIntegratedDbarEnergy _ Pc
        (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
        (complexFibreLineEnergySectionEquiv _ _ _ _ (E f)) -
      ((∫ z, (ball (0 : ℂ) r₁).indicator (complexFibreLineDbarEnergyDensity _
          (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
          (complexFibreLineEnergySectionEquiv _ _ _ _ (E f)) e₁) z) +
        ∫ z, (ball (0 : ℂ) r₂).indicator (complexFibreLineDbarEnergyDensity _
          (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
          (complexFibreLineEnergySectionEquiv _ _ _ _ (E f)) e₂) z) =
    complexFibreIntegratedDbarEnergy _ Pt (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) -
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineDbarEnergyDensity _
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ())) z
  m_eq : ∀ f, complexFibreIntegratedScalarEnergy _ Pc
        (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
        (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
        (complexFibreLineEnergySectionEquiv _ _ _ _ (E f)) -
      ((∫ z, (ball (0 : ℂ) r₁).indicator (complexFibreLineScalarEnergyDensity _
          (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
          (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
          (complexFibreLineEnergySectionEquiv _ _ _ _ (E f)) e₁) z) +
        ∫ z, (ball (0 : ℂ) r₂).indicator (complexFibreLineScalarEnergyDensity _
          (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
          (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
          (complexFibreLineEnergySectionEquiv _ _ _ _ (E f)) e₂) z) =
    complexFibreIntegratedScalarEnergy _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) -
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineScalarEnergyDensity _
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ())) z
  γ_eq : ∀ f, (matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).γ (gReal Pc (E f)) =
    U ((nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f))
  dense : DenseRange (fun f => restrOutRestr
      (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc) (gReal Pc (E f)))

variable {B τ S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₁' k₂ k₂'}

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Smooth exterior transfer data give the abstract exterior transfer data.** -/
theorem ExteriorSmoothTransfer.toData
    {E : FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A Pt →ₗ[ℝ] CapSec B S P e₁ e₂ he₁ he₂ hcharts A Pc L}
    {U : TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace}
    (hS : ExteriorSmoothTransfer B τ S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₁' k₂ k₂'
      E U) :
    ExteriorTransferData B τ S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₁' k₂ k₂' E U where
  dense₁ := denseRange_outRestr_comp _ _ _ _ _
    (graphReal_denseRange B τ S P e₁ e₂ he₁ he₂ hcharts A Pt)
  dense₂ := hS.dense
  q_eq f := by
    have hc := capOut_q_smooth (matchedCapCut B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂') Pc
      (continuous_matchedWq L) (matchedWq_nonneg L) (continuous_matchedWm L) (matchedWm_nonneg L)
      (pos_of_matched L k₁) (pos_of_matched L k₂) (E f)
    have hf := nsOut_q_smooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f
    exact hc.trans ((hS.q_eq f).trans hf.symm)
  m_eq f := by
    have hc := capOut_m_smooth (matchedCapCut B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂') Pc
      (continuous_matchedWq L) (matchedWq_nonneg L) (continuous_matchedWm L) (matchedWm_nonneg L)
      (pos_of_matched L k₁) (pos_of_matched L k₂) (E f)
    have hf := nsOut_m_smooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f
    exact hc.trans ((hS.m_eq f).trans hf.symm)
  γ_eq f := hS.γ_eq f

/-- **`IX` from smooth exterior transfer data.** -/
def ExteriorSmoothTransfer.kerIso
    {E : FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A Pt →ₗ[ℝ] CapSec B S P e₁ e₂ he₁ he₂ hcharts A Pc L}
    {U : TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace}
    (hS : ExteriorSmoothTransfer B τ S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₁' k₂ k₂'
      E U) :
    KerIso (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
      (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc) :=
  hS.toData.kerIso

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The `R`-identity in the T6 normalization** `U = capFibreIso p q` (capped → fibre
coordinates): if the smooth transfer matches the fibre traces to the capped ones by `U⁻¹`, then
with the capped density statements, for `μ > 0`,
`conjL U (R_cap(μ) − N_cap(μ)) = R_fib(μ) − 2π N_ann(μ)`. -/
theorem ExteriorSmoothTransfer.R_identity_capFibreIso
    {E : FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A Pt →ₗ[ℝ] CapSec B S P e₁ e₂ he₁ he₂ hcharts A Pc L}
    {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (hS : ExteriorSmoothTransfer B τ S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₁' k₂ k₂'
      E (CapDtN.capFibreIso hp hq).symm)
    (hDa : ModelDense (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc))
    (hDo : OutsideDense (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc))
    {μ : ℝ} (hμ : 0 < μ) :
    conjL (CapDtN.capFibreIso hp hq)
        ((matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).R μ -
          (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).R μ) =
      (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ -
        (2 * π) • annulusDtNOp (1 / 2) μ (Real.log (ρ₂ / ρ₁)) :=
  hS.toData.R_identity hDa hDo hμ

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The outside DtNs agree in the T6 normalization**:
`conjL U (R°_cap(μ)) = R°_fib(μ)`, `U = capFibreIso p q`, for every `μ`. -/
theorem ExteriorSmoothTransfer.R_outside_capFibreIso
    {E : FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A Pt →ₗ[ℝ] CapSec B S P e₁ e₂ he₁ he₂ hcharts A Pc L}
    {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (hS : ExteriorSmoothTransfer B τ S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₁' k₂ k₂'
      E (CapDtN.capFibreIso hp hq).symm) (μ : ℝ) :
    conjL (CapDtN.capFibreIso hp hq)
        ((matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).R μ) =
      (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ :=
  hS.toData.R_outside μ

end Smooth

end ArithCoh.Jorgenson.Gluing.ExteriorIso
