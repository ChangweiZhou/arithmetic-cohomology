module

public import RequestProject.Jorgenson.Surface.AtlasScalar
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Polyakov
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedDbarSmoothRegularity
public import Mathlib.Geometry.Manifold.Complex
public import RequestProject.Archimedean.ChartDbarKernel

/-!
# Polyakov's formula for the scalar Laplacian on an abstract scalar atlas

On a line atlas whose cocycle is trivial (`IsScalarAtlas`, e.g. `scalarLineAtlas`) with the unit
metric, the zero modes of the ported `∂̄*∂̄` are exactly the constants when the surface is
connected:
* the constant section `scalarOneSection` is `∂̄`-closed;
* a graph point with zero `∂̄` component is a smooth section (`complexFibreIntegratedGlobalGraph_
  exists_smooth_input`, ported), whose chart pieces are holomorphic, hence glue to an
  `MDifferentiable` function on the complex manifold defined by the charts, hence a constant
  (`MDifferentiable.isLocallyConstant` on a compact space).
Together with the ported curvature-form Polyakov formula (`polyakov_surface_scalar`) and the
ported uniform Seeley bound, this gives `polyakov_scalar_atlas`:
`log det Δ_{e^Φ A} - log det Δ_A = log vol(e^Φ A) - log vol(A)
  - (1/12π)(∫ΦK₀dµ₀ - ¼ ∑_i∫Φ_iρ_iΔ_euclΦ_i)`.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter TopologicalSpace
open scoped InnerProductSpace Topology ContDiff Manifold

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]

set_option linter.unusedSectionVars false

/-- The cocycle is trivial on overlaps. -/
def IsScalarAtlas (𝔛 : LineAtlas 𝔐) : Prop :=
  ∀ i j z, z ∈ ((𝔛.chart i).symm.trans (𝔛.chart j)).source → 𝔛.coeff i j z = 1

theorem scalarLineAtlas_isScalar {ι : Type} (c : ι → OpenPartialHomeomorph 𝔐 ℂ)
    (hcover : ∀ p : 𝔐, ∃ i, p ∈ (c i).source)
    (hholo : ∀ i j, Jorgenson.Degeneration.Conformal.transition c i j ∈
      Jorgenson.Degeneration.Plumbing.complexGroupoid) :
    IsScalarAtlas (scalarLineAtlas c hcover hholo) :=
  fun _ _ _ hz => scalarCoeff_of_mem c hz

variable {𝔛 : LineAtlas 𝔐} (h𝔛 : IsScalarAtlas 𝔛)

theorem IsScalarAtlas.coeff_open (h𝔛 : IsScalarAtlas 𝔛) (i j : 𝔛.ι) {z : ℂ}
    (hz : z ∈ ((complexFibreOpenLineFrameChart 𝔛 ⊤ i).symm.trans
      (complexFibreOpenLineFrameChart 𝔛 ⊤ j)).source) :
    complexFibreLineFrameCoefficient 𝔛 i j z = 1 :=
  h𝔛 i j z ⟨hz.1.1, hz.2.1⟩

/-- The constant section `1` of the trivial line. -/
def scalarOneSection : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ :=
  ⟨fun _ _ => 1, fun _ => ⟨fun _ => 1, contDiffOn_const, fun _ => rfl⟩, fun i j z hz => by
    change (1 : ℂ) = complexFibreLineFrameCoefficient 𝔛 i j z * 1
    rw [h𝔛.coeff_open i j hz, one_mul]⟩

theorem scalarOneSection_val (i : 𝔛.ι) (z) : (scalarOneSection h𝔛).val i z = 1 := rfl

/-- The representative of a section is locally its value on the open chart target. -/
theorem openRepresentative_eventuallyEq (s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) {z : ℂ} (hz : z ∈ (complexFibreOpenLineFrameChart 𝔛 ⊤ i).target) :
    ∀ᶠ w in 𝓝 z, ∃ hw : w ∈ (complexFibreOpenLineFrameChart 𝔛 ⊤ i).target,
      complexFibreOpenLineZeroRepresentative 𝔛 ⊤ s i w = s.val i ⟨w, hw⟩ := by
  filter_upwards [(complexFibreOpenLineFrameChart 𝔛 ⊤ i).open_target.mem_nhds hz] with w hw
  exact ⟨hw, (complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ s i).2 ⟨w, hw⟩⟩

theorem scalarOneSection_dbar : complexFibreOpenLineDbar 𝔛 ⊤ (scalarOneSection h𝔛) = 0 := by
  apply Subtype.ext
  funext i z
  change localDbarForm (complexFibreOpenLineZeroRepresentative 𝔛 ⊤ (scalarOneSection h𝔛) i)
    z.val = 0
  have hev : complexFibreOpenLineZeroRepresentative 𝔛 ⊤ (scalarOneSection h𝔛) i =ᶠ[𝓝 z.val]
      fun _ => (1 : ℂ) :=
    (openRepresentative_eventuallyEq (scalarOneSection h𝔛) i z.2).mono fun w ⟨_, hw⟩ => hw
  rw [localDbarForm, localDbar, hev.fderiv_eq, fderiv_const_apply]
  simp only [dbarCoefficient, form01, map_zero]
  ext v
  simp

/-- Holomorphic chart pieces of a `∂̄`-closed smooth section. -/
theorem openRepresentative_differentiableAt (s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (hs : complexFibreOpenLineDbar 𝔛 ⊤ s = 0) (i : 𝔛.ι) {z : ℂ}
    (hz : z ∈ (complexFibreOpenLineFrameChart 𝔛 ⊤ i).target) :
    DifferentiableAt ℂ (complexFibreOpenLineZeroRepresentative 𝔛 ⊤ s i) z := by
  have hr : DifferentiableAt ℝ (complexFibreOpenLineZeroRepresentative 𝔛 ⊤ s i) z :=
    (complexFibreOpenLineZeroRepresentative_contDiffAt 𝔛 ⊤ s i z hz).differentiableAt (by simp)
  have h0 : localDbarForm (complexFibreOpenLineZeroRepresentative 𝔛 ⊤ s i) z = 0 :=
    congrArg (fun η : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤ => η.val i ⟨z, hz⟩) hs
  exact (localDbarForm_eq_zero_iff_differentiableAt hr).mp h0

theorem chart_mem_openTarget (i : 𝔛.ι) {q : 𝔐} (hq : q ∈ (𝔛.chart i).source) :
    𝔛.chart i q ∈ (complexFibreOpenLineFrameChart 𝔛 ⊤ i).target :=
  ⟨(𝔛.chart i).map_source hq, by
    change (𝔛.chart i).symm (𝔛.chart i q) ∈ (⊤ : Opens 𝔐)
    trivial⟩

/-- The chart pieces of a section of the trivial line agree at every common point. -/
theorem scalarSection_compat (h𝔛 : IsScalarAtlas 𝔛) (s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i j : 𝔛.ι)
    {q : 𝔐} (hi : q ∈ (𝔛.chart i).source) (hj : q ∈ (𝔛.chart j).source) :
    s.val i ⟨𝔛.chart i q, chart_mem_openTarget i hi⟩ =
      s.val j ⟨𝔛.chart j q, chart_mem_openTarget j hj⟩ := by
  have hz : 𝔛.chart i q ∈ ((complexFibreOpenLineFrameChart 𝔛 ⊤ i).symm.trans
      (complexFibreOpenLineFrameChart 𝔛 ⊤ j)).source := by
    refine ⟨chart_mem_openTarget i hi, ?_⟩
    change (𝔛.chart i).symm (𝔛.chart i q) ∈ (𝔛.chart j).source ∩ (⊤ : Opens 𝔐)
    rw [(𝔛.chart i).left_inv hi]
    exact ⟨hj, trivial⟩
  have h := s.property.2 i j (𝔛.chart i q) hz
  rw [h𝔛.coeff_open i j hz, one_mul] at h
  refine h.trans ?_
  have e : ((complexFibreOpenLineFrameChart 𝔛 ⊤ i).symm.trans
      (complexFibreOpenLineFrameChart 𝔛 ⊤ j)) (𝔛.chart i q) = 𝔛.chart j q := by
    change 𝔛.chart j ((𝔛.chart i).symm (𝔛.chart i q)) = 𝔛.chart j q
    rw [(𝔛.chart i).left_inv hi]
  exact congrArg (s.val j) (Subtype.ext e)

/-- On a preconnected surface, a `∂̄`-closed section of the trivial line is constant. -/
theorem scalarSection_const_of_dbar (hconn : PreconnectedSpace 𝔐)
    (s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (hs : complexFibreOpenLineDbar 𝔛 ⊤ s = 0) :
    ∃ c : ℂ, s = c • scalarOneSection h𝔛 := by
  classical
  letI : ChartedSpace ℂ 𝔐 := scalarChartedSpace 𝔛.chart 𝔛.cover
  haveI : IsManifold (modelWithCornersSelf ℂ ℂ) 1 𝔐 := by
    apply isManifold_of_contDiffOn (modelWithCornersSelf ℂ ℂ) 1 𝔐
    rintro e e' ⟨i, rfl⟩ ⟨j, rfl⟩
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, Set.preimage_id_eq, Set.range_id,
      Set.inter_univ, id_eq] using
      (𝔛.transition_analytic i j).contDiffOn_of_completeSpace (n := 1)
  let idx : 𝔐 → 𝔛.ι := fun p => (𝔛.cover p).choose
  have hidx : ∀ p, p ∈ (𝔛.chart (idx p)).source := fun p => (𝔛.cover p).choose_spec
  let R := fun i => complexFibreOpenLineZeroRepresentative 𝔛 ⊤ s i
  have hR : ∀ i q (hq : q ∈ (𝔛.chart i).source),
      R i (𝔛.chart i q) = s.val i ⟨𝔛.chart i q, chart_mem_openTarget i hq⟩ := fun i q hq =>
    (complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ s i).2 ⟨_, chart_mem_openTarget i hq⟩
  let f : 𝔐 → ℂ := fun p => R (idx p) (𝔛.chart (idx p) p)
  have key : ∀ i q, q ∈ (𝔛.chart i).source → f q = R i (𝔛.chart i q) := by
    intro i q hq
    change R (idx q) (𝔛.chart (idx q) q) = _
    rw [hR _ _ (hidx q), hR i q hq]
    exact (scalarSection_compat h𝔛 s i (idx q) hq (hidx q)).symm
  have hf : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f := by
    intro p
    let φ := 𝔛.chart (idx p)
    have hp : p ∈ φ.source := hidx p
    have hdiff : DifferentiableAt ℂ (R (idx p)) (φ p) :=
      openRepresentative_differentiableAt s hs (idx p) (chart_mem_openTarget _ hp)
    have hev : (fun w => f (φ.symm w)) =ᶠ[𝓝 (φ p)] R (idx p) := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hp)] with w hw
      rw [key (idx p) (φ.symm w) (φ.map_target hw), φ.right_inv hw]
    have hcont : ContinuousAt f p := by
      have h1 : ContinuousAt (fun q => R (idx p) (φ q)) p :=
        hdiff.continuousAt.comp (φ.continuousAt hp)
      refine h1.congr ?_
      filter_upwards [φ.open_source.mem_nhds hp] with q hq
      exact (key (idx p) q hq).symm
    refine (mdifferentiableAt_iff (I := modelWithCornersSelf ℂ ℂ)
      (I' := modelWithCornersSelf ℂ ℂ) f p).mpr ⟨hcont, ?_⟩
    change DifferentiableWithinAt ℂ (fun w => f (φ.symm w)) (Set.range (id : ℂ → ℂ)) (φ p)
    exact (hdiff.congr_of_eventuallyEq hev).differentiableWithinAt
  obtain ⟨c, hc⟩ := hf.exists_eq_const_of_compactSpace
  refine ⟨c, ?_⟩
  apply Subtype.ext
  funext i z
  have hq : (𝔛.chart i).symm z.val ∈ (𝔛.chart i).source := (𝔛.chart i).map_target z.2.1
  have hz' : 𝔛.chart i ((𝔛.chart i).symm z.val) = z.val := (𝔛.chart i).right_inv z.2.1
  have h1 := key i _ hq
  rw [hc, hR i _ hq] at h1
  change s.val i z = c * 1
  rw [mul_one]
  have : z = ⟨𝔛.chart i ((𝔛.chart i).symm z.val), chart_mem_openTarget i hq⟩ :=
    Subtype.ext hz'.symm
  rw [this]
  exact h1.symm

section ZeroModes

variable (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- The constant `1` in the completed `L²` space of the trivial line. -/
def scalarOneL2 : ComplexFibreLineL2 𝔛 P A H :=
  complexFibreLineL2Embedding 𝔛 P A H
    ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm (scalarOneSection h𝔛))

/-- Constants are zero modes. -/
theorem scalarOneL2_mem : scalarOneL2 h𝔛 P A H ∈ complexFibreZeroModeSpace P H A := by
  refine ⟨complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H
    ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm (scalarOneSection h𝔛)), ?_, rfl⟩
  apply LinearMap.mem_ker.mpr
  change complexFibreSmoothFormToL2 𝔛 P H
    (complexFibreOpenLineDbar 𝔛 ⊤ (scalarOneSection h𝔛)) = 0
  rw [scalarOneSection_dbar, map_zero]

/-- On a preconnected surface every zero mode is constant. -/
theorem zeroMode_le_span (hconn : PreconnectedSpace 𝔐) :
    complexFibreZeroModeSpace P H A ≤ ℂ ∙ scalarOneL2 h𝔛 P A H := by
  rintro x ⟨g, hg, rfl⟩
  have hg' : complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H g = 0 := LinearMap.mem_ker.mp hg
  obtain ⟨s, hs⟩ := complexFibreIntegratedGlobalGraph_exists_smooth_input 𝔛 P A H g 0
    (by rw [map_zero]; exact hg')
  have hgs : complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H
      ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm s) = g :=
    complexFibreIntegratedGlobalGraphInput_injective 𝔛 P A H hs
  have hd : complexFibreOpenLineDbar 𝔛 ⊤ s = 0 := by
    apply complexFibreSmoothFormToL2_injective 𝔛 P H
    have he := congrArg (complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H) hgs
    rw [hg'] at he
    rw [map_zero]
    exact he
  obtain ⟨c, rfl⟩ := scalarSection_const_of_dbar h𝔛 hconn s hd
  rw [Submodule.mem_span_singleton]
  refine ⟨c, ?_⟩
  change c • scalarOneL2 h𝔛 P A H = complexFibreIntegratedGlobalGraphInput 𝔛 P A H g
  rw [← hs, scalarOneL2, map_smul, map_smul]

theorem scalarOneL2_ne_zero [Nonempty 𝔐] : scalarOneL2 h𝔛 P A H ≠ 0 := by
  intro h
  have h2 : (complexFibreLineEnergySectionEquiv 𝔛 P A H).symm (scalarOneSection h𝔛) = 0 :=
    (complexFibreLineL2Embedding_injective 𝔛 P A H) (by rw [map_zero]; exact h)
  have h3 : scalarOneSection h𝔛 = 0 := by
    simpa using congrArg (complexFibreLineEnergySectionEquiv 𝔛 P A H) h2
  obtain ⟨p⟩ := ‹Nonempty 𝔐›
  obtain ⟨i, hi⟩ := 𝔛.cover p
  have h4 := congrArg (fun s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ =>
    s.val i ⟨𝔛.chart i p, chart_mem_openTarget i hi⟩) h3
  exact one_ne_zero h4

/-- The zero-mode space of the scalar Laplacian is exactly the constants. -/
theorem zeroMode_eq_span (hconn : PreconnectedSpace 𝔐) :
    complexFibreZeroModeSpace P H A = ℂ ∙ scalarOneL2 h𝔛 P A H :=
  le_antisymm (zeroMode_le_span h𝔛 P A H hconn)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (scalarOneL2_mem h𝔛 P A H))

include h𝔛 in
theorem zeroMode_finrank (hconn : ConnectedSpace 𝔐) :
    Module.finrank ℂ (complexFibreZeroModeSpace P H A) = 1 := by
  haveI := hconn.toNonempty
  rw [zeroMode_eq_span h𝔛 P A H hconn.toPreconnectedSpace]
  exact finrank_span_singleton (scalarOneL2_ne_zero h𝔛 P A H)

/-- `‖1‖² = vol(A)` for the unit metric. -/
theorem scalarOneL2_norm_sq (hH : ∀ i z, H.weight i z = 1) :
    ‖scalarOneL2 h𝔛 P A H‖ ^ 2 = (complexFibrePartitionHeatAreaIntegral 𝔛 P A).re := by
  rw [scalarOneL2, complexFibreLineL2Embedding_norm_sq, LinearEquiv.apply_symm_apply]
  simp only [complexFibreIntegratedScalarEnergy, complexFibrePartitionHeatAreaIntegral,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpt : ∀ z, complexFibrePartitionComplexWeightTest 𝔛 P i z * (A.weight i.val z : ℂ) =
      ((complexFibreSupportedScalarEnergyDensity 𝔛 P A H (scalarOneSection h𝔛) i z : ℝ) : ℂ) := by
    intro z
    change ((complexFibrePartitionChartWeight 𝔛 P i z : ℝ) : ℂ) * _ = _
    by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
    · simp only [complexFibreSupportedScalarEnergyDensity, complexFibreLineScalarEnergyDensity,
        complexFibreOriginalLineCoefficient, dif_pos hz, hH]
      change _ = ((complexFibrePartitionChartWeight 𝔛 P i z *
        (A.weight i.val z * (1 * Complex.normSq 1)) : ℝ) : ℂ)
      rw [map_one]
      push_cast
      ring
    · simp [complexFibreSupportedScalarEnergyDensity, complexFibrePartitionChartWeight, hz]
  have hint : (∫ z, complexFibrePartitionComplexWeightTest 𝔛 P i z * (A.weight i.val z : ℂ)) =
      ((∫ z, complexFibreSupportedScalarEnergyDensity 𝔛 P A H (scalarOneSection h𝔛) i z : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [hint, Complex.ofReal_re]

theorem transport_scalarOneL2 (W : ComplexFibreSmoothWeight 𝔛) (u : ℝ) :
    W.conformalTransport P A H u (scalarOneL2 h𝔛 P A H) =
      scalarOneL2 h𝔛 P (W.conformalArea A u) H := by
  rw [scalarOneL2, ComplexFibreSmoothWeight.conformalTransport_coe]
  rfl

include h𝔛 in
/-- **Polyakov's formula for the scalar Laplacian on a connected scalar atlas**, with the unit
metric on the trivial line, for the conformal change `A ↦ e^Φ A`:
`log det Δ_{e^Φ A} - log det Δ_A = log vol(e^Φ A) - log vol(A)
  - (1/12π)(∫ΦK₀dµ₀ - ¼ ∑_i∫Φ_iρ_iΔ_euclΦ_i)`. -/
theorem polyakov_scalar_atlas (hconn : ConnectedSpace 𝔐) (hH : ∀ i z, H.weight i z = 1)
    (W : ComplexFibreSmoothWeight 𝔛) :
    Real.log (complexFibreIntegratedZetaDeterminant 𝔛 P (W.conformalArea A 1) H) -
      Real.log (complexFibreIntegratedZetaDeterminant 𝔛 P A H) =
      Real.log (complexFibrePartitionHeatAreaIntegral 𝔛 P (W.conformalArea A 1)).re -
        Real.log (complexFibrePartitionHeatAreaIntegral 𝔛 P A).re -
        (1 / (12 * Real.pi)) *
          ((complexFibreWeightedCurvatureIntegral 𝔛 P A (W.charts P)).re -
            (W.weightedLaplacianIntegral P (W.charts P)).re / 4) := by
  haveI := hconn.toNonempty
  have hflat : ∀ i : P.frames, ∀ z ∈ (complexFibreLineFrameTarget 𝔛 i.val : Set ℂ),
      chartHeatMetricJetLaplacian (fun w => Real.log (H.weight i.val w)) z = 0 := by
    intro i z _
    simp only [hH, Real.log_one]
    simp [chartHeatMetricJetLaplacian]
  have h := W.polyakov_surface_scalar P A H (W.uniformSeeley P A H) hflat
    (zeroMode_finrank h𝔛 P A H hconn) (scalarOneL2_mem h𝔛 P A H) (scalarOneL2_ne_zero h𝔛 P A H)
  rw [h, transport_scalarOneL2, scalarOneL2_norm_sq h𝔛 P _ H hH, scalarOneL2_norm_sq h𝔛 P A H hH]

include h𝔛 in
theorem scalar_vol_pos [Nonempty 𝔐] (hH : ∀ i z, H.weight i z = 1) :
    0 < (complexFibrePartitionHeatAreaIntegral 𝔛 P A).re := by
  rw [← scalarOneL2_norm_sq h𝔛 P A H hH]
  exact pow_pos (norm_pos_iff.mpr (scalarOneL2_ne_zero h𝔛 P A H)) 2

end ZeroModes

end ArithCoh.Archimedean.AtlasPort
