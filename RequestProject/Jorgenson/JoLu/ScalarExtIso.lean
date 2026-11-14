module

public import RequestProject.Jorgenson.JoLu.ScalarExtIsoAbstract
public import RequestProject.Jorgenson.JoLu.ScalarExtIsoEnergy
public import RequestProject.Jorgenson.JoLu.ScalarCmpFrame

/-!
# Scalar exterior isometry, part 5: `X°_fib ≅ X°_cap` at the matched radii, and `hδ`

At the matched radii `ρ₂ = r₀`, `|τ|/ρ₁ = r₀` (the scalar analogue of
`GluingAssembly.matched_IX`):

* `sM τ`: the trace identification of the outside transfer, fibre (twist `0`) → capped
  (twist-`½` normalization of `scalarCapCut`): `ratioMap (½ → 0)⁻¹ ∘ sU⁻¹`, a continuous linear
  equivalence (not unitary);
* **`scalarOutsideTransfer`**: `OutsideTransferM` for the scalar fibre outside piece and the
  twist-`½` capped outside piece `scalarCapOutsideHalf`, parametrized by smooth fibre sections
  (`g₁ = gReal`, `g₂ = gReal ∘ E`); `dense` from the reverse transfer (`E (rev g) = g` off the cap
  disks, `restrOutRestr_eq_zero_of_vanishOff`);
* **`scalarExtIso`**: `KerIso (scalarFibreOutside …) (scalarCapOutside …)` (the bridge to the
  retraced `scalarCapOutside` is `KerIso.retraceRight`: retracing does not change the zero-trace
  part, the form or the mass);
* `MatchedRadii`, `matchedCutData` (a matched-radii constructor);
* **`scalarExteriorIsos_of_isMatched`**, **`scalarExteriorIsos_matched`**: `ScalarExteriorIsos D`;
* **`scalarCutData_hδ_of_isMatched`**, **`scalarCutData_hδ_matched`**: `hδ` with no residual.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold Real
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus
open ArithCoh.Archimedean.HeatZetaBridge
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.ExteriorTransfer
open ArithCoh.Jorgenson.Gluing.ExteriorIso
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarHS
open ArithCoh.Jorgenson.JoLu.ScalarCut ArithCoh.Jorgenson.JoLu.ScalarAssembly
open ArithCoh.Jorgenson.JoLu.ScalarDirichlet

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarExtIso

/-! ### The trace identification -/

section Ratio

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

/-- The trace rescaling between two cuts with the same circles, as an equivalence. -/
def ratioEquiv (T T' : TwoChartCut 𝔛) : TwoCircleTraceSpace ≃L[ℝ] TwoCircleTraceSpace :=
  ContinuousLinearEquiv.equivOfInverse (ratioMap T T') (ratioMap T' T) (ratioMap_comp T' T)
    (ratioMap_comp T T')

theorem ratioEquiv_apply (T T' : TwoChartCut 𝔛) (φ : TwoCircleTraceSpace) :
    ratioEquiv T T' φ = ratioMap T T' φ := rfl

/-- **The trace identification** fibre → capped (`T` the capped cut normalization in use,
`T₀` the twist-`0` capped cut). -/
def sM (τ : Parameter) (T T₀ : TwoChartCut 𝔛) : TwoCircleTraceSpace ≃L[ℝ] TwoCircleTraceSpace :=
  (sU τ).symm.toContinuousLinearEquiv.trans (ratioEquiv T T₀)

theorem sM_apply (τ : Parameter) (T T₀ : TwoChartCut 𝔛) (φ : TwoCircleTraceSpace) :
    sM τ T T₀ φ = ratioMap T T₀ ((sU τ).symm φ) := rfl

end Ratio


/-! ### The trace-intertwining isometry (unitary `U`) -/

section TraceIsoGen

variable {V₁ V₂ B₁ B₂ B₃ H₁ H₂ Va₁ Va₂ W : Type*}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [CompleteSpace V₂]
  [NormedAddCommGroup B₁] [InnerProductSpace ℝ B₁] [CompleteSpace B₁]
  [NormedAddCommGroup B₂] [InnerProductSpace ℝ B₂] [CompleteSpace B₂]
  [NormedAddCommGroup B₃] [InnerProductSpace ℝ B₃] [CompleteSpace B₃]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup Va₁] [InnerProductSpace ℝ Va₁] [CompleteSpace Va₁]
  [NormedAddCommGroup Va₂] [InnerProductSpace ℝ Va₂] [CompleteSpace Va₂]
  [AddCommGroup W] [Module ℝ W]
  {F₁ : ClosedForm V₁ B₁ H₁} {Fa₁ : KerClosedForm Va₁ B₁} {ρa₁ : V₁ →L[ℝ] Va₁}
  {hq₁ : ∀ u, Fa₁.q (ρa₁ u) (ρa₁ u) ≤ F₁.q u u}
  {hm₁ : ∀ u, Fa₁.m (ρa₁ u) (ρa₁ u) ≤ ‖F₁.ι u‖ ^ 2}
  {F₂ : ClosedForm V₂ B₂ H₂} {Fa₂ : KerClosedForm Va₂ B₂} {ρa₂ : V₂ →L[ℝ] Va₂}
  {hq₂ : ∀ u, Fa₂.q (ρa₂ u) (ρa₂ u) ≤ F₂.q u u}
  {hm₂ : ∀ u, Fa₂.m (ρa₂ u) (ρa₂ u) ≤ ‖F₂.ι u‖ ^ 2}
  {g₁ : W →ₗ[ℝ] V₁} {g₂ : W →ₗ[ℝ] V₂} {M : B₁ ≃L[ℝ] B₂}

theorem OutsideTransferM.bwd_fwd
    (hT : OutsideTransferM F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ M)
    (x : OutV F₁ Fa₁ ρa₁ hq₁ hm₁) : hT.bwd (hT.fwd x) = x := by
  refine hT.dense₁.induction_on x
    (isClosed_eq (hT.bwd.continuous.comp hT.fwd.continuous) continuous_id) fun w => ?_
  change hT.bwd (hT.fwd (outRestr F₁ Fa₁ ρa₁ hq₁ hm₁ (g₁ w))) = outRestr F₁ Fa₁ ρa₁ hq₁ hm₁ (g₁ w)
  rw [hT.fwd_apply, hT.bwd_apply]

/-- **A trace-intertwining isometry** from outside transfer data, when the second outside piece is
retraced by `N` and `N ∘ M` is unitary (inverse `V`). -/
def OutsideTransferM.traceIsoRetrace
    (hT : OutsideTransferM F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ M)
    (N : B₂ →L[ℝ] B₂) (hinj : Function.Injective N) (hsurj : Function.Surjective N)
    (V : B₂ ≃ₗᵢ[ℝ] B₁) (hV : ∀ b, V (N (M b)) = b) :
    TraceIso (retraceForm N hinj hsurj (outsideKerClosedForm F₂ Fa₂ ρa₂ hq₂ hm₂))
      (outsideKerClosedForm F₁ Fa₁ ρa₁ hq₁ hm₁) V where
  L := ContinuousLinearEquiv.equivOfInverse hT.bwd hT.fwd hT.fwd_bwd hT.bwd_fwd
  q_L x y := by
    have h := hT.q_fwd (hT.bwd x) (hT.bwd y)
    rw [hT.fwd_bwd, hT.fwd_bwd] at h
    exact h.symm
  m_L x y := by
    have h := hT.m_fwd (hT.bwd x) (hT.bwd y)
    rw [hT.fwd_bwd, hT.fwd_bwd] at h
    exact h.symm
  γ_L u := by
    change outγV F₁ Fa₁ ρa₁ hq₁ hm₁ (hT.bwd u) = V (N (outγV F₂ Fa₂ ρa₂ hq₂ hm₂ u))
    rw [hT.γ_bwd]
    have := hV (M.symm (outγV F₂ Fa₂ ρa₂ hq₂ hm₂ u))
    rw [ContinuousLinearEquiv.apply_symm_apply] at this
    exact this.symm

end TraceIsoGen

/-! ### The outside transfer -/

section Main

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) {τ : Parameter} (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second) (L : ℝ)
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
  {r₀ : ℝ} (hr₁ : Real.sqrt 2 * capRadius L < r₀) (hr₂ : r₀ < 1 / 4)

/-- The reverse transfer of capped energy sections. -/
abbrev revES (g : CapES B S hcharts A e₁ e₂ he₁ he₂ L) : FibES B S hcharts hfirst hsecond A (τ := τ) :=
  (complexFibreLineEnergySectionEquiv _ _ _ _).symm
    (rSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂
      (complexFibreLineEnergySectionEquiv _ _ _ _ g))

set_option maxHeartbeats 1000000 in
theorem vanishOff_revES (e₂' : ρ₂ = r₀) (e₁' : ‖τ.value‖ / ρ₁ = r₀)
    (g : CapES B S hcharts A e₁ e₂ he₁ he₂ L) :
    VanishOff (scalarCapCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)
      (CitedInputs.basePartition S hcharts A)
      (extE₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂
        (revES B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ g) - g) := by
  subst e₂'
  intro i z hz h1 h2
  have h2' : z ∉ CollarDtN.regionPull (CitedInputs.baseLineAtlas S hcharts A) e₂
      (Metric.ball 0 (‖τ.value‖ / ρ₁)) i := by rw [e₁']; exact h2
  have hev := tSec_rSec_ev B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂
    (complexFibreLineEnergySectionEquiv _ _ _ _ g) i hz h1 h2'
  filter_upwards [hev] with w hw
  rw [map_sub, equiv_tLin, LinearEquiv.apply_symm_apply, CollarDtN.coeff_sub', hw, sub_self]

set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The scalar outside transfer data** at the matched radii. -/
theorem scalarOutsideTransfer (e₂' : ρ₂ = r₀) (e₁' : ‖τ.value‖ / ρ₁ = r₀) :
    OutsideTransferM
      (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂)
      (scalarFibreAnnCut B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).ann
      ((scalarFibreAnnCut B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).ρa
        (plumbingPartition B τ S hcharts hfirst hsecond A))
      ((scalarFibreAnnCut B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).ρa_q_le
        (plumbingPartition B τ S hcharts hfirst hsecond A))
      ((scalarFibreAnnCut B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).ρa_m_le
        (plumbingPartition B τ S hcharts hfirst hsecond A))
      (twoChartClosedForm (CitedInputs.basePartition S hcharts A)
        (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L) (CitedInputs.baseUnitMetric S hcharts A)
        (matchedScalarCutHalf B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂))
      (capCutKerForm (scalarCapCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)
        (CitedInputs.basePartition S hcharts A) continuous_scalarWq scalarWq_nonneg
        (continuous_capProfile' L) (capProfile'_nonneg L) (cap_pos_r₀ hr₁) (cap_pos_r₀ hr₁))
      (capCutRestr (scalarCapCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)
        (CitedInputs.basePartition S hcharts A) continuous_scalarWq scalarWq_nonneg
        (continuous_capProfile' L) (capProfile'_nonneg L) (cap_pos_r₀ hr₁) (cap_pos_r₀ hr₁))
      (restrKerForm_q_le (capRestrData (scalarCapCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)
        (CitedInputs.basePartition S hcharts A) continuous_scalarWq scalarWq_nonneg
        (continuous_capProfile' L) (capProfile'_nonneg L) (cap_pos_r₀ hr₁) (cap_pos_r₀ hr₁)))
      (restrKerForm_m_le (capRestrData (scalarCapCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)
        (CitedInputs.basePartition S hcharts A) continuous_scalarWq scalarWq_nonneg
        (continuous_capProfile' L) (capProfile'_nonneg L) (cap_pos_r₀ hr₁) (cap_pos_r₀ hr₁)))
      (gReal (plumbingPartition B τ S hcharts hfirst hsecond A))
      (gReal (CitedInputs.basePartition S hcharts A) ∘ₗ
        extE₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂)
      (sM τ (matchedScalarCutHalf B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)
        (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)) where
  dense₁ := denseRange_outRestr_comp _ _ _ _ _ (gReal_denseRange _)
  dense₂ := by
    refine Dense.mono ?_ (denseRange_outRestr_comp _ _ _ _ _ (gReal_denseRange _))
    rintro _ ⟨g, rfl⟩
    refine ⟨revES B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ g, ?_⟩
    have h0 := restrOutRestr_eq_zero_of_vanishOff continuous_scalarWq scalarWq_nonneg
      (continuous_capProfile' L) (capProfile'_nonneg L) (cap_pos_r₀ hr₁) (cap_pos_r₀ hr₁)
      (vanishOff_revES B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ hr₁ hr₂ e₂' e₁' g)
    rw [map_sub, map_sub] at h0
    exact sub_eq_zero.mp h0
  q_eq f := by
    subst e₂'
    have hc := capOut_q_smooth (scalarCapCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)
      (CitedInputs.basePartition S hcharts A) continuous_scalarWq scalarWq_nonneg
      (continuous_capProfile' L) (capProfile'_nonneg L) (cap_pos_r₀ hr₁) (cap_pos_r₀ hr₁)
      (extE₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ f)
    have hf1 : (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).q
        (gReal (plumbingPartition B τ S hcharts hfirst hsecond A) f)
        (gReal (plumbingPartition B τ S hcharts hfirst hsecond A) f) =
        complexFibreIntegratedDbarEnergy _ (plumbingPartition B τ S hcharts hfirst hsecond A)
          (plumbingUnitMetric B τ S hcharts hfirst hsecond A)
          (complexFibreLineEnergySectionEquiv _ _ _ _ f) :=
      atlasClosedForm_q_ofSmooth _ _ _ _ _ _ f
    have hf2 : (scalarFibreAnnCut B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).ann.q
        ((scalarFibreAnnCut B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).ρa
          (plumbingPartition B τ S hcharts hfirst hsecond A)
          (gReal (plumbingPartition B τ S hcharts hfirst hsecond A) f))
        ((scalarFibreAnnCut B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).ρa
          (plumbingPartition B τ S hcharts hfirst hsecond A)
          (gReal (plumbingPartition B τ S hcharts hfirst hsecond A) f)) =
        ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineDbarEnergyDensity _
          (plumbingUnitMetric B τ S hcharts hfirst hsecond A)
          (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ())) z :=
      twRestr_graph_q_eq _ _ h₁ h₁₂ h₂ f
    have hk₂ : Real.sqrt 2 * capRadius L < ‖τ.value‖ / ρ₁ := by rw [e₁']; exact hr₁
    have hq := transfer_q_eq₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ hr₁ hk₂ f
    rw [e₁'] at hq
    simp only [LinearMap.comp_apply]
    refine Eq.trans hc ?_
    rw [hf1, hf2]
    exact hq
  m_eq f := by
    subst e₂'
    have hc := capOut_m_smooth (scalarCapCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)
      (CitedInputs.basePartition S hcharts A) continuous_scalarWq scalarWq_nonneg
      (continuous_capProfile' L) (capProfile'_nonneg L) (cap_pos_r₀ hr₁) (cap_pos_r₀ hr₁)
      (extE₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ f)
    have hf1 : ‖(scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).ι
        (gReal (plumbingPartition B τ S hcharts hfirst hsecond A) f)‖ ^ 2 =
        complexFibreIntegratedScalarEnergy _ (plumbingPartition B τ S hcharts hfirst hsecond A)
          (flatScalarArea B τ S hcharts hfirst hsecond A)
          (plumbingUnitMetric B τ S hcharts hfirst hsecond A)
          (complexFibreLineEnergySectionEquiv _ _ _ _ f) :=
      atlasClosedForm_ι_ofSmooth _ _ _ _ _ _ f
    have hf2 : (scalarFibreAnnCut B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).ann.m
        ((scalarFibreAnnCut B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).ρa
          (plumbingPartition B τ S hcharts hfirst hsecond A)
          (gReal (plumbingPartition B τ S hcharts hfirst hsecond A) f))
        ((scalarFibreAnnCut B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).ρa
          (plumbingPartition B τ S hcharts hfirst hsecond A)
          (gReal (plumbingPartition B τ S hcharts hfirst hsecond A) f)) =
        ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineScalarEnergyDensity _
          (flatScalarArea B τ S hcharts hfirst hsecond A)
          (plumbingUnitMetric B τ S hcharts hfirst hsecond A)
          (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ())) z :=
      twRestr_graph_m_eq _ _ h₁ h₁₂ h₂ f
    have hk₂ : Real.sqrt 2 * capRadius L < ‖τ.value‖ / ρ₁ := by rw [e₁']; exact hr₁
    have hm := transfer_m_eq₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ hr₁ hk₂ f
    rw [e₁'] at hm
    simp only [LinearMap.comp_apply]
    refine Eq.trans hc ?_
    rw [hf1, hf2]
    exact hm
  γ_eq f := by
    simp only [LinearMap.comp_apply]
    rw [sM_apply]
    change tcTrace _ _ _ (matchedScalarCutHalf B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂) _ = _
    rw [tcTrace_eq_ratioMap (CitedInputs.basePartition S hcharts A) _ _
      (matchedScalarCutHalf B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)
      (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂) rfl rfl rfl rfl]
    congr 1
    exact transfer_γ_eq₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ hr₁ hr₂ e₂' e₁' f

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The scalar exterior isometry `X°_fib ≅ X°_cap`** at the matched radii. -/
def scalarExtIso (e₂' : ρ₂ = r₀) (e₁' : ‖τ.value‖ / ρ₁ = r₀) :
    KerIso (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂)
      (scalarCapOutside B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂
        (CitedInputs.basePartition S hcharts A)) :=
  KerIso.retraceRight _ (ratioMap_injective _ _) (ratioMap_surjective _ _)
    (scalarOutsideTransfer B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ hr₁ hr₂ e₂'
      e₁').kerIso

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The scalar exterior trace isometry** `X°_cap ≅ X°_fib` at the matched radii, intertwining the
(twist-`0`) traces by the **unitary** `sU τ`. -/
def scalarExtTraceIso (e₂' : ρ₂ = r₀) (e₁' : ‖τ.value‖ / ρ₁ = r₀) :
    TraceIso (scalarCapOutside B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂
        (CitedInputs.basePartition S hcharts A))
      (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂) (sU τ) :=
  (scalarOutsideTransfer B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ hr₁ hr₂ e₂'
      e₁').traceIsoRetrace _ (ratioMap_injective _ _) (ratioMap_surjective _ _) (sU τ)
    (fun b => by
      rw [sM_apply]
      change sU τ (ratioMap (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)
        (matchedScalarCutHalf B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)
        (ratioMap (matchedScalarCutHalf B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)
          (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂) ((sU τ).symm b))) = b
      rw [ratioMap_comp, LinearIsometryEquiv.apply_symm_apply])

end Main

/-- **The unitary `sU τ` preserves the constant-mode projection.** -/
theorem conjL_sU_proj_constFrame (τ : Parameter) :
    Convergence.conjL (sU τ) (ScalarSchurOp.proj ScalarCmp.constFrame) =
      ScalarSchurOp.proj ScalarCmp.constFrame :=
  ScalarCmp.conjL_proj_constFrame (Equiv.refl ℤ) (Equiv.neg ℤ) rfl neg_zero norm_one_phase
    (norm_phase₀ τ)

/-! ### Matched cut data and `hδ` -/

section Pair

open ArithCoh.Jorgenson.Degeneration.GeometricPair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀}

/-- **Matched radii**: `ρ₂ m = r₀` and `|τ_m|/ρ₁ m = r₀` for every `m`. -/
def MatchedRadii (D : ScalarCutData p) : Prop :=
  ∀ m, D.ρ₂ m = D.r₀ ∧ ‖(p.τ m).value‖ / D.ρ₁ m = D.r₀

/-- **The matched-radii constructor of `ScalarCutData`**: `ρ₂ m = r₀`, `ρ₁ m = |τ_m|/r₀`. -/
def matchedCutData (Lcap : ℕ → ℝ) (r₀ : ℝ)
    (hr₁ : ∀ m, Real.sqrt 2 * capRadius (Lcap m) < r₀) (hr₂ : r₀ < 1 / 4)
    (hτ : ∀ m, 4 * ‖(p.τ m).value‖ < ‖(p.τ m).value‖ / r₀)
    (hlt : ∀ m, ‖(p.τ m).value‖ / r₀ < r₀) : ScalarCutData p where
  Lcap := Lcap
  ρ₁ m := ‖(p.τ m).value‖ / r₀
  ρ₂ _ := r₀
  hρ₁ := hτ
  hρ₁₂ := hlt
  hρ₂ _ := hr₂
  r₀ := r₀
  hr₁ := hr₁
  hr₂ := hr₂

theorem matchedCutData_matchedRadii (Lcap : ℕ → ℝ) (r₀ : ℝ)
    (hr₁ : ∀ m, Real.sqrt 2 * capRadius (Lcap m) < r₀) (hr₂ : r₀ < 1 / 4)
    (hτ : ∀ m, 4 * ‖(p.τ m).value‖ < ‖(p.τ m).value‖ / r₀)
    (hlt : ∀ m, ‖(p.τ m).value‖ / r₀ < r₀) :
    MatchedRadii (matchedCutData (p := p) Lcap r₀ hr₁ hr₂ hτ hlt) := fun m =>
  ⟨rfl, GluingAssembly.matched_radius (p.τ m) (cap_pos_r₀ (hr₁ m))⟩

set_option maxHeartbeats 4000000 in
/-- **The exterior isometries of a scalar pair at matched radii.** -/
def scalarExteriorIsos_of_isMatched (D : ScalarCutData p) (hD : MatchedRadii D) :
    ScalarExteriorIsos D where
  IX₁ m := scalarExtIso p.B₁ p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁
    (D.Lcap m) (D.hρ₁ m) (D.hρ₁₂ m) (D.hρ₂ m) (D.hr₁ m) D.hr₂ (hD m).1 (hD m).2
  IX₀ m := scalarExtIso p.B₀ p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀
    (D.Lcap m) (D.hρ₁ m) (D.hρ₁₂ m) (D.hρ₂ m) (D.hr₁ m) D.hr₂ (hD m).1 (hD m).2

/-- **`ScalarExteriorIsos` for the matched-radii cut data.** -/
def scalarExteriorIsos_matched (Lcap : ℕ → ℝ) (r₀ : ℝ)
    (hr₁ : ∀ m, Real.sqrt 2 * capRadius (Lcap m) < r₀) (hr₂ : r₀ < 1 / 4)
    (hτ : ∀ m, 4 * ‖(p.τ m).value‖ < ‖(p.τ m).value‖ / r₀)
    (hlt : ∀ m, ‖(p.τ m).value‖ / r₀ < r₀) :
    ScalarExteriorIsos (matchedCutData (p := p) Lcap r₀ hr₁ hr₂ hτ hlt) :=
  scalarExteriorIsos_of_isMatched _ (matchedCutData_matchedRadii Lcap r₀ hr₁ hr₂ hτ hlt)

set_option maxHeartbeats 4000000 in
/-- **R3c at matched radii, no residual**: the `hδ` field of `ScalarKreinCore`. -/
theorem scalarCutData_hδ_of_isMatched (D : ScalarCutData p) (hD : MatchedRadii D) :
    ∀ m lam (hlam : 0 < lam) (T₁ : KreinSpectralInputs (D.F₁ m) lam hlam)
      (T₀ : KreinSpectralInputs (D.F₀ m) lam hlam)
      (T₁' : KreinSpectralInputs (D.C₁ m) lam hlam)
      (T₀' : KreinSpectralInputs (D.C₀ m) lam hlam),
      ∀ t, 0 < t → spectralTrace T₁.m t - spectralTrace T₀.m t - spectralTrace T₁'.m t +
        spectralTrace T₀'.m t = 0 :=
  scalarCutData_hδ D (scalarExteriorIsos_of_isMatched D hD)

set_option maxHeartbeats 4000000 in
/-- **R3c for the matched-radii cut data, no residual.** -/
theorem scalarCutData_hδ_matched (Lcap : ℕ → ℝ) (r₀ : ℝ)
    (hr₁ : ∀ m, Real.sqrt 2 * capRadius (Lcap m) < r₀) (hr₂ : r₀ < 1 / 4)
    (hτ : ∀ m, 4 * ‖(p.τ m).value‖ < ‖(p.τ m).value‖ / r₀)
    (hlt : ∀ m, ‖(p.τ m).value‖ / r₀ < r₀) :
    ∀ m lam (hlam : 0 < lam)
      (T₁ : KreinSpectralInputs ((matchedCutData (p := p) Lcap r₀ hr₁ hr₂ hτ hlt).F₁ m)
        lam hlam)
      (T₀ : KreinSpectralInputs ((matchedCutData (p := p) Lcap r₀ hr₁ hr₂ hτ hlt).F₀ m)
        lam hlam)
      (T₁' : KreinSpectralInputs ((matchedCutData (p := p) Lcap r₀ hr₁ hr₂ hτ hlt).C₁ m)
        lam hlam)
      (T₀' : KreinSpectralInputs ((matchedCutData (p := p) Lcap r₀ hr₁ hr₂ hτ hlt).C₀ m)
        lam hlam),
      ∀ t, 0 < t → spectralTrace T₁.m t - spectralTrace T₀.m t - spectralTrace T₁'.m t +
        spectralTrace T₀'.m t = 0 :=
  scalarCutData_hδ _ (scalarExteriorIsos_matched Lcap r₀ hr₁ hr₂ hτ hlt)

end Pair

end ArithCoh.Jorgenson.JoLu.ScalarExtIso
