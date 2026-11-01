module

public import RequestProject.Jorgenson.Surface.AtlasIndependenceRestrict

/-!
# Atlas independence, biholomorphism invariance

For a homeomorphism `Φ : M ≃ₜ N` and a line atlas `𝔜` on `N`, `pullbackAtlas Φ 𝔜` is the line
atlas on `M` with charts `Φ ≫ φᵢ` and the same cocycle. A biholomorphism `M ≅ N` carrying a line
atlas of `M` to one of `N` is exactly this situation, up to a change of atlas on `M`
(`spectralInvariants_of_common_atlas`).

Its transitions are literally those of `𝔜` (`pullback_transition_coe`, `pullback_transition_source`)
and its chart targets are those of `𝔜` (`pullback_target`). Hence:
* the smooth sections of `pullbackAtlas Φ 𝔜` and of `𝔜` are the same chart data
  (`pullbackSectionEquiv`);
* the pulled back area density / line metric (`pullbackArea`, `pullbackMetric`) have the same
  chart weights;
* the pulled back partition weights `ρₖ ∘ Φ` form a weight family on `M` reading, in every chart,
  exactly as `ρₖ` (`pullbackFamily`).

**`spectralInvariants_pullback`.** For any partition `P'` of `pullbackAtlas Φ 𝔜`, and densities on
it agreeing with those of `𝔜` on chart targets, the ζ-determinant, `ζ(0)`, volume, zero modes,
`log det (4Δ)` and structure constant equal those of `(N, 𝔜, P, A, H)`.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory

open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.AtlasIndependence

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {N : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N] (Φ : M ≃ₜ N)

section Charts

variable (φ ψ : OpenPartialHomeomorph N ℂ)

theorem pullback_target : (Φ.transOpenPartialHomeomorph φ).target = φ.target := rfl

theorem pullback_symm_apply (z : ℂ) :
    (Φ.transOpenPartialHomeomorph φ).symm z = Φ.symm (φ.symm z) := rfl

theorem pullback_source : (Φ.transOpenPartialHomeomorph φ).source = Φ ⁻¹' φ.source := rfl

theorem pullback_transition_coe :
    ⇑((Φ.transOpenPartialHomeomorph φ).symm.trans (Φ.transOpenPartialHomeomorph ψ)) =
      ⇑(φ.symm.trans ψ) := by
  funext z
  change ψ (Φ (Φ.symm (φ.symm z))) = ψ (φ.symm z)
  rw [Homeomorph.apply_symm_apply]

theorem pullback_transition_source :
    ((Φ.transOpenPartialHomeomorph φ).symm.trans (Φ.transOpenPartialHomeomorph ψ)).source =
      (φ.symm.trans ψ).source := by
  ext z
  change (z ∈ φ.target ∧ Φ (Φ.symm (φ.symm z)) ∈ ψ.source) ↔ (z ∈ φ.target ∧ φ.symm z ∈ ψ.source)
  rw [Homeomorph.apply_symm_apply]

end Charts

variable (𝔜 : LineAtlas N)

/-- The pull back of a line atlas along a homeomorphism. -/
def pullbackAtlas : LineAtlas M where
  ι := 𝔜.ι
  chart i := Φ.transOpenPartialHomeomorph (𝔜.chart i)
  cover p := by
    obtain ⟨i, hi⟩ := 𝔜.cover (Φ p)
    exact ⟨i, by rw [pullback_source]; exact hi⟩
  transition_analytic i j := by
    rw [pullback_transition_coe, pullback_transition_source]
    exact 𝔜.transition_analytic i j
  coeff := 𝔜.coeff
  coeff_zero i j z hz := 𝔜.coeff_zero i j z (by rwa [pullback_transition_source] at hz)
  coeff_analytic i j := by
    rw [pullback_transition_source]
    exact 𝔜.coeff_analytic i j
  coeff_self i z hz := 𝔜.coeff_self i z (by rwa [pullback_target] at hz)
  coeff_comp i j k z hz hk := by
    rw [pullback_transition_coe]
    rw [pullback_transition_source] at hz
    rw [pullback_symm_apply, pullback_source, mem_preimage, Homeomorph.apply_symm_apply] at hk
    exact 𝔜.coeff_comp i j k z hz hk
  compact := inferInstance
  t2 := inferInstance

variable {Φ 𝔜}

theorem pullbackAtlas_target (i : 𝔜.ι) :
    (complexFibreLineFrameChart (pullbackAtlas Φ 𝔜) i).target =
      (complexFibreLineFrameChart 𝔜 i).target :=
  pullback_target Φ (𝔜.chart i)

theorem pullbackAtlas_transition_coe (i j : 𝔜.ι) :
    ⇑((complexFibreLineFrameChart (pullbackAtlas Φ 𝔜) i).symm.trans
        (complexFibreLineFrameChart (pullbackAtlas Φ 𝔜) j)) =
      ⇑((complexFibreLineFrameChart 𝔜 i).symm.trans (complexFibreLineFrameChart 𝔜 j)) :=
  pullback_transition_coe Φ (𝔜.chart i) (𝔜.chart j)

theorem pullbackAtlas_transition_source (i j : 𝔜.ι) :
    ((complexFibreLineFrameChart (pullbackAtlas Φ 𝔜) i).symm.trans
        (complexFibreLineFrameChart (pullbackAtlas Φ 𝔜) j)).source =
      ((complexFibreLineFrameChart 𝔜 i).symm.trans (complexFibreLineFrameChart 𝔜 j)).source :=
  pullback_transition_source Φ (𝔜.chart i) (𝔜.chart j)

theorem pullbackAtlas_symm_apply (i : 𝔜.ι) (z : ℂ) :
    (complexFibreLineFrameChart (pullbackAtlas Φ 𝔜) i).symm z =
      Φ.symm ((complexFibreLineFrameChart 𝔜 i).symm z) :=
  pullback_symm_apply Φ (𝔜.chart i) z

theorem pullbackAtlas_mem_target {i : 𝔜.ι} {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔜 i).target) :
    z ∈ (complexFibreLineFrameChart (pullbackAtlas Φ 𝔜) i).target := by
  rwa [pullbackAtlas_target]

theorem pullbackAtlas_mem_target' {i : 𝔜.ι} {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart (pullbackAtlas Φ 𝔜) i).target) :
    z ∈ (complexFibreLineFrameChart 𝔜 i).target := by
  rwa [pullbackAtlas_target] at hz

/-! ### Sections -/

/-- A pulled back section, read on `𝔜`. -/
def pushSection : SmoothSection (pullbackAtlas Φ 𝔜) →ₗ[ℂ] SmoothSection 𝔜 where
  toFun g := ⟨fun i z => g.val i ⟨z.val, z.property.1, mem_univ _⟩,
    ⟨fun i => by
      obtain ⟨F, hF, hFg⟩ := g.property.1 i
      exact ⟨F, hF.mono (fun z hz => ⟨hz.1, mem_univ _⟩),
        fun z => hFg ⟨z.val, z.property.1, mem_univ _⟩⟩,
    fun i j z hz => by
      have hz' : z ∈ ((complexFibreOpenLineFrameChart (pullbackAtlas Φ 𝔜) ⊤ i).symm.trans
          (complexFibreOpenLineFrameChart (pullbackAtlas Φ 𝔜) ⊤ j)).source := by
        have h2 : z ∈ ((complexFibreLineFrameChart (pullbackAtlas Φ 𝔜) i).symm.trans
            (complexFibreLineFrameChart (pullbackAtlas Φ 𝔜) j)).source := by
          rw [pullbackAtlas_transition_source]
          exact ⟨hz.1.1, hz.2.1⟩
        exact ⟨⟨h2.1, mem_univ _⟩, ⟨h2.2, mem_univ _⟩⟩
      refine (g.property.2 i j z hz').trans
        (congrArg (fun w => _ * g.val j w) (Subtype.ext ?_))
      exact congrFun (pullbackAtlas_transition_coe (Φ := Φ) i j) z⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A section on `𝔜`, read on the pulled back atlas. -/
def pullSection : SmoothSection 𝔜 →ₗ[ℂ] SmoothSection (pullbackAtlas Φ 𝔜) where
  toFun f := ⟨fun i z => f.val i ⟨z.val, z.property.1, mem_univ _⟩,
    ⟨fun i => by
      obtain ⟨F, hF, hFf⟩ := f.property.1 i
      exact ⟨F, hF.mono (fun z hz => ⟨hz.1, mem_univ _⟩),
        fun z => hFf ⟨z.val, z.property.1, mem_univ _⟩⟩,
    fun i j z hz => by
      have hz' : z ∈ ((complexFibreOpenLineFrameChart 𝔜 ⊤ i).symm.trans
          (complexFibreOpenLineFrameChart 𝔜 ⊤ j)).source := by
        have h2 : z ∈ ((complexFibreLineFrameChart (pullbackAtlas Φ 𝔜) i).symm.trans
            (complexFibreLineFrameChart (pullbackAtlas Φ 𝔜) j)).source := ⟨hz.1.1, hz.2.1⟩
        rw [pullbackAtlas_transition_source] at h2
        exact ⟨⟨h2.1, mem_univ _⟩, ⟨h2.2, mem_univ _⟩⟩
      refine (f.property.2 i j z hz').trans
        (congrArg (fun w => _ * f.val j w) (Subtype.ext ?_))
      exact (congrFun (pullbackAtlas_transition_coe (Φ := Φ) i j) z).symm⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (Φ 𝔜)

/-- Sections of the pulled back atlas are sections of `𝔜`. -/
def pullbackSectionEquiv : SmoothSection (pullbackAtlas Φ 𝔜) ≃ₗ[ℂ] SmoothSection 𝔜 :=
  LinearEquiv.ofLinear pushSection pullSection (by ext; rfl) (by ext; rfl)

/-! ### Densities and partitions -/

/-- The pulled back area density (same chart weights). -/
def pullbackArea (A : ComplexFibreSmoothAreaDensity 𝔜) :
    ComplexFibreSmoothAreaDensity (pullbackAtlas Φ 𝔜) where
  weight := A.weight
  smooth i := by rw [pullbackAtlas_target]; exact A.smooth i
  positive i z hz := A.positive i z (pullbackAtlas_mem_target' hz)
  transition i j z hz := by
    rw [pullbackAtlas_transition_coe]
    rw [pullbackAtlas_transition_source] at hz
    exact A.transition i j z hz

/-- The pulled back line metric (same chart weights). -/
def pullbackMetric (H : ComplexFibreSmoothLineCoefficientMetric 𝔜) :
    ComplexFibreSmoothLineCoefficientMetric (pullbackAtlas Φ 𝔜) where
  weight := H.weight
  smooth i := by rw [pullbackAtlas_target]; exact H.smooth i
  positive i z hz := H.positive i z (pullbackAtlas_mem_target' hz)
  transition i j z hz := by
    rw [pullbackAtlas_transition_coe]
    rw [pullbackAtlas_transition_source] at hz
    exact H.transition i j z hz

theorem tsupport_comp_homeomorph_subset (ρ : N → ℝ) :
    tsupport (ρ ∘ Φ) ⊆ Φ ⁻¹' tsupport ρ :=
  closure_minimal (fun _ hp => subset_tsupport ρ hp)
    ((isClosed_tsupport ρ).preimage Φ.continuous)

/-- The pulled back partition weights, as a weight family on `M`. -/
def pullbackFamily (P : ComplexFibreFiniteFramePartition 𝔜) :
    ChartWeightFamily (pullbackAtlas Φ 𝔜) where
  K := P.frames
  chart k := k.val
  weight k := P.weight k ∘ Φ
  continuous k := (partitionWeight_continuous 𝔜 P k).comp Φ.continuous
  sum_one p := P.sum_one (Φ p)
  support k := by
    refine (tsupport_comp_homeomorph_subset Φ (P.weight k)).trans ?_
    intro p hp
    change p ∈ (Φ.transOpenPartialHomeomorph (𝔜.chart k.val)).source
    rw [pullback_source]
    exact P.support k hp

variable {Φ 𝔜}

theorem pullbackFamily_chartWeight (P : ComplexFibreFiniteFramePartition 𝔜) (k : P.frames)
    (z : ℂ) :
    (pullbackFamily Φ 𝔜 P).chartWeight k z = complexFibrePartitionChartWeight 𝔜 P k z := by
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔜 k.val).target
  · rw [(pullbackFamily Φ 𝔜 P).chartWeight_apply (pullbackAtlas_mem_target hz),
      complexFibrePartitionChartWeight_apply 𝔜 P k hz]
    change P.weight k (Φ ((complexFibreLineFrameChart (pullbackAtlas Φ 𝔜) k.val).symm z)) = _
    rw [pullbackAtlas_symm_apply, Homeomorph.apply_symm_apply]
  · rw [(pullbackFamily Φ 𝔜 P).chartWeight_of_not_mem
      (fun h => hz (pullbackAtlas_mem_target' h))]
    classical
    simp only [complexFibrePartitionChartWeight, if_neg hz]

theorem pull_lineCoefficient (f : SmoothSection 𝔜) (i : 𝔜.ι) (z : ℂ) :
    complexFibreOriginalLineCoefficient (pullbackAtlas Φ 𝔜) (pullSection (Φ := Φ) f) i z =
      complexFibreOriginalLineCoefficient 𝔜 f i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔜 i).target
  · rw [complexFibreOriginalLineCoefficient, dif_pos (pullbackAtlas_mem_target hz),
      complexFibreOriginalLineCoefficient, dif_pos hz]
    rfl
  · rw [complexFibreOriginalLineCoefficient,
      dif_neg (fun h => hz (pullbackAtlas_mem_target' h)),
      complexFibreOriginalLineCoefficient, dif_neg hz]

theorem pull_lineDbarCoefficient (f : SmoothSection 𝔜) (i : 𝔜.ι) (z : ℂ) :
    complexFibreOriginalLineDbarCoefficient (pullbackAtlas Φ 𝔜) (pullSection (Φ := Φ) f) i z =
      complexFibreOriginalLineDbarCoefficient 𝔜 f i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔜 i).target
  · rw [complexFibreOriginalLineDbarCoefficient, dif_pos (pullbackAtlas_mem_target hz),
      complexFibreOriginalLineDbarCoefficient, dif_pos hz]
    have h1 := complexFibreOpenLineDbar_apply 𝔜 ⊤ f i z ⟨hz, mem_univ _⟩
    have h2 := complexFibreOpenLineDbar_apply_of_representative (pullbackAtlas Φ 𝔜) ⊤
      (pullSection (Φ := Φ) f) i (complexFibreOpenLineZeroRepresentative 𝔜 ⊤ f i) z
      (fun w => (complexFibreOpenLineZeroRepresentative_spec 𝔜 ⊤ f i).2
        ⟨w.val, w.property.1, mem_univ _⟩)
      ⟨pullbackAtlas_mem_target hz, mem_univ _⟩
    exact congrArg (fun F : ℂ →L[ℝ] ℂ => F 1) (h2.trans h1.symm)
  · rw [complexFibreOriginalLineDbarCoefficient,
      dif_neg (fun h => hz (pullbackAtlas_mem_target' h)),
      complexFibreOriginalLineDbarCoefficient, dif_neg hz]

section Energy

variable (P : ComplexFibreFiniteFramePartition 𝔜) (A : ComplexFibreSmoothAreaDensity 𝔜)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔜)

theorem pull_scalarEnergy (f : SmoothSection 𝔜) :
    (pullbackFamily Φ 𝔜 P).familyIntegral (complexFibreLineScalarEnergyDensity (pullbackAtlas Φ 𝔜)
        (pullbackArea Φ 𝔜 A) (pullbackMetric Φ 𝔜 H) (pullSection (Φ := Φ) f)) =
      complexFibreIntegratedScalarEnergy 𝔜 P A H f := by
  unfold ChartWeightFamily.familyIntegral complexFibreIntegratedScalarEnergy
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  funext z
  rw [pullbackFamily_chartWeight]
  unfold complexFibreSupportedScalarEnergyDensity complexFibreLineScalarEnergyDensity
  rw [pull_lineCoefficient]
  rfl

theorem pull_dbarEnergy (f : SmoothSection 𝔜) :
    (pullbackFamily Φ 𝔜 P).familyIntegral (complexFibreLineDbarEnergyDensity (pullbackAtlas Φ 𝔜)
        (pullbackMetric Φ 𝔜 H) (pullSection (Φ := Φ) f)) =
      complexFibreIntegratedDbarEnergy 𝔜 P H f := by
  unfold ChartWeightFamily.familyIntegral complexFibreIntegratedDbarEnergy
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  funext z
  rw [pullbackFamily_chartWeight]
  unfold complexFibreSupportedDbarEnergyDensity complexFibreLineDbarEnergyDensity
  rw [pull_lineDbarCoefficient]
  rfl

variable (P' : ComplexFibreFiniteFramePartition (pullbackAtlas Φ 𝔜))
  {A' : ComplexFibreSmoothAreaDensity (pullbackAtlas Φ 𝔜)}
  {H' : ComplexFibreSmoothLineCoefficientMetric (pullbackAtlas Φ 𝔜)}
  (hA : AreaAgree _ (pullbackArea Φ 𝔜 A) A') (hH : MetricAgree _ (pullbackMetric Φ 𝔜 H) H')

include hA hH in
/-- **The pull back along a homeomorphism is an energy equivalence.** -/
def pullbackEnergySectionEquiv :
    EnergySectionEquiv (pullbackAtlas Φ 𝔜) P' A' H' 𝔜 P A H where
  toEquiv := pullbackSectionEquiv Φ 𝔜
  scalarEnergy g := by
    obtain ⟨f, rfl⟩ := (pullbackSectionEquiv Φ 𝔜).symm.surjective g
    rw [LinearEquiv.apply_symm_apply]
    change complexFibreIntegratedScalarEnergy 𝔜 P A H f =
      complexFibreIntegratedScalarEnergy (pullbackAtlas Φ 𝔜) P' A' H' (pullSection (Φ := Φ) f)
    rw [← pull_scalarEnergy (Φ := Φ) P A H f, scalarEnergy_indep (pullbackFamily Φ 𝔜 P)
      (fun i z hz => (hA i z hz).symm) (fun i z hz => (hH i z hz).symm) P' (pullSection (Φ := Φ) f)]
  dbarEnergy g := by
    obtain ⟨f, rfl⟩ := (pullbackSectionEquiv Φ 𝔜).symm.surjective g
    rw [LinearEquiv.apply_symm_apply]
    change complexFibreIntegratedDbarEnergy 𝔜 P H f =
      complexFibreIntegratedDbarEnergy (pullbackAtlas Φ 𝔜) P' H' (pullSection (Φ := Φ) f)
    rw [← pull_dbarEnergy (Φ := Φ) P H f, dbarEnergy_indep (pullbackFamily Φ 𝔜 P)
      (fun i z hz => (hH i z hz).symm) P' (pullSection (Φ := Φ) f)]

include hA hH in
/-- **Biholomorphism invariance of all AtlasPort spectral invariants.** -/
theorem spectralInvariants_pullback :
    complexFibreIntegratedZetaDeterminant (pullbackAtlas Φ 𝔜) P' A' H' =
        complexFibreIntegratedZetaDeterminant 𝔜 P A H ∧
      Lemma62Surface.zetaZero (pullbackAtlas Φ 𝔜) P' A' H' = Lemma62Surface.zetaZero 𝔜 P A H ∧
      Lemma62Surface.vol (pullbackAtlas Φ 𝔜) P' A' = Lemma62Surface.vol 𝔜 P A ∧
      Nat.card (HeatZetaBridge.ZeroIndex
          (complexFibreIntegratedResolventBasisLaplacianEigenvalue (pullbackAtlas Φ 𝔜) P' A' H')) =
        Nat.card (HeatZetaBridge.ZeroIndex
          (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔜 P A H)) ∧
      PaperJ.paperLogDet (pullbackAtlas Φ 𝔜) P' A' H' = PaperJ.paperLogDet 𝔜 P A H ∧
      PaperJ.paperStructureConst (pullbackAtlas Φ 𝔜) P' A' H' =
        PaperJ.paperStructureConst 𝔜 P A H :=
  spectralInvariants_of_sectionEquiv (pullbackEnergySectionEquiv P A H P' hA hH)

end Energy

end ArithCoh.Archimedean.AtlasPort.AtlasIndependence
