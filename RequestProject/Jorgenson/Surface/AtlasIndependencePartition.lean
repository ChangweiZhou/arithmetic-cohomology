module

public import RequestProject.Jorgenson.Surface.AtlasIndependenceTransport

/-!
# Atlas independence, analytic layer: partition independence of the AtlasPort energies

A `ChartWeightFamily 𝔛` is a finite family of continuous weights on the surface, each supported
in the source of one chart of `𝔛`, summing to `1`; every `ComplexFibreFiniteFramePartition` is
one (`ChartWeightFamily.ofPartition`), and a partition of a sub-atlas is one too (see
`AtlasIndependenceRestrict`).

For a chart density `D` obeying the Jacobian law of an area density (`DensityLaw`),
`familyIntegral F D = ∑ₖ ∫ ψₖ · D_{c k}` does **not** depend on the family
(`familyIntegral_eq`): insert `∑ₗ ρ'ₗ = 1`, change variables on each overlap
(`complexFibreFrameTransition_integral_image`) and swap the finite sums. It only depends on `D`
on the chart targets (`familyIntegral_congr`).

Both AtlasPort energies are family integrals of such densities (`scalarEnergy_eq_familyIntegral`,
`dbarEnergy_eq_familyIntegral`). Consequently (`partitionEnergySectionEquiv`) the identity of the
smooth sections is an energy equivalence between `(𝔛, P, A, H)` and `(𝔛, P', A', H')` for any two
partitions, whenever `A = A'`, `H = H'` on the chart targets; so the ζ-determinant, ζ(0), the
volume and the zero modes do not depend on the partition (`spectralInvariants_partition_indep`).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.AtlasIndependence

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

/-- A finite family of continuous weights, each supported in a chart source, summing to one. -/
structure ChartWeightFamily where
  K : Type
  [fintype : Fintype K]
  chart : K → 𝔛.ι
  weight : K → 𝔐 → ℝ
  continuous : ∀ k, Continuous (weight k)
  sum_one : ∀ p, ∑ k, weight k p = 1
  support : ∀ k, tsupport (weight k) ⊆ (complexFibreLineFrameChart 𝔛 (chart k)).source

attribute [instance] ChartWeightFamily.fintype

/-- The Jacobian law of an area-type chart density, with continuity on each chart target. -/
structure DensityLaw (D : 𝔛.ι → ℂ → ℝ) : Prop where
  continuousOn : ∀ i, ContinuousOn (D i) (complexFibreLineFrameChart 𝔛 i).target
  transition : ∀ i j z, z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source →
    D i z = Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)) z) *
      D j (((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)) z)

namespace ChartWeightFamily

variable {𝔛} (F G : ChartWeightFamily 𝔛)

/-- The weight read in its chart, extended by zero. -/
def chartWeight (k : F.K) (z : ℂ) : ℝ := by
  classical
  exact if z ∈ (complexFibreLineFrameChart 𝔛 (F.chart k)).target then
    F.weight k ((complexFibreLineFrameChart 𝔛 (F.chart k)).symm z) else 0

theorem chartWeight_apply {k : F.K} {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 (F.chart k)).target) :
    F.chartWeight k z = F.weight k ((complexFibreLineFrameChart 𝔛 (F.chart k)).symm z) := by
  classical
  exact if_pos hz

theorem chartWeight_of_not_mem {k : F.K} {z : ℂ}
    (hz : z ∉ (complexFibreLineFrameChart 𝔛 (F.chart k)).target) : F.chartWeight k z = 0 := by
  classical
  exact if_neg hz

/-- The compact chart image of the closed support. -/
def chartCompact (k : F.K) : Set ℂ :=
  (complexFibreLineFrameChart 𝔛 (F.chart k)) '' tsupport (F.weight k)

theorem chartCompact_isCompact (k : F.K) : IsCompact (F.chartCompact k) :=
  (isClosed_tsupport _).isCompact.image_of_continuousOn
    ((complexFibreLineFrameChart 𝔛 (F.chart k)).continuousOn.mono (F.support k))

theorem chartCompact_subset (k : F.K) :
    F.chartCompact k ⊆ (complexFibreLineFrameChart 𝔛 (F.chart k)).target := by
  rintro _ ⟨p, hp, rfl⟩
  exact (complexFibreLineFrameChart 𝔛 (F.chart k)).map_source (F.support k hp)

theorem chartWeight_eq_zero_of_not_mem {k : F.K} {z : ℂ} (hz : z ∉ F.chartCompact k) :
    F.chartWeight k z = 0 := by
  by_cases ht : z ∈ (complexFibreLineFrameChart 𝔛 (F.chart k)).target
  · rw [F.chartWeight_apply ht]
    by_contra hne
    exact hz ⟨_, subset_tsupport _ hne, (complexFibreLineFrameChart 𝔛 (F.chart k)).right_inv ht⟩
  · exact F.chartWeight_of_not_mem ht

theorem chartWeight_continuous (k : F.K) : Continuous (F.chartWeight k) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ F.chartCompact k
  · have ht := F.chartCompact_subset k hz
    have hc : ContinuousAt
        (fun y => F.weight k ((complexFibreLineFrameChart 𝔛 (F.chart k)).symm y)) z :=
      (F.continuous k).continuousAt.comp
        ((complexFibreLineFrameChart 𝔛 (F.chart k)).continuousAt_symm ht)
    apply hc.congr_of_eventuallyEq
    filter_upwards [(complexFibreLineFrameChart 𝔛 (F.chart k)).open_target.mem_nhds ht]
      with y hy
    exact F.chartWeight_apply hy
  · have hopen : IsOpen (F.chartCompact k)ᶜ :=
      (F.chartCompact_isCompact k).isClosed.isOpen_compl
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hz] with y hy
    exact F.chartWeight_eq_zero_of_not_mem hy

theorem chartWeight_tsupport (k : F.K) : tsupport (F.chartWeight k) ⊆ F.chartCompact k :=
  closure_minimal (fun z hz => by
    by_contra h
    exact hz (F.chartWeight_eq_zero_of_not_mem h)) (F.chartCompact_isCompact k).isClosed

theorem chartWeight_hasCompactSupport (k : F.K) : HasCompactSupport (F.chartWeight k) :=
  (F.chartCompact_isCompact k).of_isClosed_subset (isClosed_tsupport _) (F.chartWeight_tsupport k)

/-- The integral of a chart density against the family. -/
def familyIntegral (D : 𝔛.ι → ℂ → ℝ) : ℝ :=
  ∑ k, ∫ z, F.chartWeight k z * D (F.chart k) z

/-- The cross terms `∫ ψₖ (ρ'ₗ ∘ φ⁻¹) D`. -/
def cross (D : 𝔛.ι → ℂ → ℝ) (k : F.K) (l : G.K) : ℝ :=
  ∫ z, F.chartWeight k z *
    (G.weight l ((complexFibreLineFrameChart 𝔛 (F.chart k)).symm z) * D (F.chart k) z)

variable {D : 𝔛.ι → ℂ → ℝ}

theorem cross_integrable (hD : DensityLaw 𝔛 D) (k : F.K) (l : G.K) :
    Integrable (fun z => F.chartWeight k z *
      (G.weight l ((complexFibreLineFrameChart 𝔛 (F.chart k)).symm z) * D (F.chart k) z)) := by
  have hc : Continuous (fun z => F.chartWeight k z *
      (G.weight l ((complexFibreLineFrameChart 𝔛 (F.chart k)).symm z) * D (F.chart k) z)) :=
    chartSupportedRealProduct_continuous (Ω := complexFibreLineFrameTarget 𝔛 (F.chart k))
      (F.chartWeight_continuous k) ((F.chartWeight_tsupport k).trans (F.chartCompact_subset k))
      (((G.continuous l).comp_continuousOn
        (complexFibreLineFrameChart 𝔛 (F.chart k)).continuousOn_symm).mul
        (hD.continuousOn _))
  exact hc.integrable_of_hasCompactSupport (F.chartWeight_hasCompactSupport k).mul_right

theorem familyIntegral_eq_sum_cross (hD : DensityLaw 𝔛 D) :
    F.familyIntegral D = ∑ k, ∑ l, F.cross G D k l := by
  unfold familyIntegral cross
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_finset_sum _ (fun l _ => F.cross_integrable G hD k l)]
  congr 1
  funext z
  rw [← Finset.mul_sum, ← Finset.sum_mul, G.sum_one, one_mul]

theorem cross_symm (hD : DensityLaw 𝔛 D) (k : F.K) (l : G.K) :
    F.cross G D k l = G.cross F D l k := by
  let φi := complexFibreLineFrameChart 𝔛 (F.chart k)
  let φj := complexFibreLineFrameChart 𝔛 (G.chart l)
  let T := φi.symm.trans φj
  have h1 : F.cross G D k l =
      ∫ z in T.source, F.chartWeight k z * (G.weight l (φi.symm z) * D (F.chart k) z) := by
    unfold cross
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro z hz
    by_cases ht : z ∈ φi.target
    · have hns : φi.symm z ∉ φj.source := fun h => hz ⟨ht, h⟩
      have h0 : G.weight l (φi.symm z) = 0 := by
        by_contra hne
        exact hns (G.support l (subset_tsupport _ hne))
      change F.chartWeight k z * (G.weight l (φi.symm z) * D (F.chart k) z) = 0
      rw [h0, zero_mul, mul_zero]
    · change F.chartWeight k z * (G.weight l (φi.symm z) * D (F.chart k) z) = 0
      rw [F.chartWeight_of_not_mem ht, zero_mul]
  have h2 : G.cross F D l k =
      ∫ y in T.target, G.chartWeight l y * (F.weight k (φj.symm y) * D (G.chart l) y) := by
    unfold cross
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    by_cases ht : y ∈ φj.target
    · have hns : φj.symm y ∉ φi.source := fun h => hy ⟨ht, h⟩
      have h0 : F.weight k (φj.symm y) = 0 := by
        by_contra hne
        exact hns (F.support k (subset_tsupport _ hne))
      change G.chartWeight l y * (F.weight k (φj.symm y) * D (G.chart l) y) = 0
      rw [h0, zero_mul, mul_zero]
    · change G.chartWeight l y * (F.weight k (φj.symm y) * D (G.chart l) y) = 0
      rw [G.chartWeight_of_not_mem ht, zero_mul]
  rw [h1, h2, ← T.image_source_eq_target,
    complexFibreFrameTransition_integral_image 𝔛 (F.chart k) (G.chart l) T.source
      T.open_source.measurableSet subset_rfl]
  apply setIntegral_congr_fun T.open_source.measurableSet
  intro z hz
  have hTz : T z ∈ φj.target := φj.map_source hz.2
  have hback : φj.symm (T z) = φi.symm z := φj.left_inv hz.2
  change F.chartWeight k z * (G.weight l (φi.symm z) * D (F.chart k) z) =
    Complex.normSq (deriv T z) *
      (G.chartWeight l (T z) * (F.weight k (φj.symm (T z)) * D (G.chart l) (T z)))
  rw [F.chartWeight_apply hz.1, G.chartWeight_apply hTz, hback,
    hD.transition (F.chart k) (G.chart l) z hz]
  ring

/-- **Independence of the weight family.** -/
theorem familyIntegral_eq (hD : DensityLaw 𝔛 D) : F.familyIntegral D = G.familyIntegral D := by
  rw [F.familyIntegral_eq_sum_cross G hD, G.familyIntegral_eq_sum_cross F hD, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  exact F.cross_symm G hD k l

/-- Only the values on the chart targets matter. -/
theorem familyIntegral_congr {D' : 𝔛.ι → ℂ → ℝ}
    (h : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target → D i z = D' i z) :
    F.familyIntegral D = F.familyIntegral D' := by
  unfold familyIntegral
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  funext z
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 (F.chart k)).target
  · rw [h _ z hz]
  · rw [F.chartWeight_of_not_mem hz, zero_mul, zero_mul]

end ChartWeightFamily

open ChartWeightFamily

/-- The weights of a frame partition are continuous on the surface. -/
theorem partitionWeight_continuous (P : ComplexFibreFiniteFramePartition 𝔛) (k : P.frames) :
    Continuous (P.weight k) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i, hi⟩ := complexFibreLineFrameChart_exists_at 𝔛 p
  let φ := complexFibreLineFrameChart 𝔛 i
  have hs : ContinuousAt (fun z => P.weight k (φ.symm z)) (φ p) :=
    (P.smooth k i).continuousOn.continuousAt (φ.open_target.mem_nhds (φ.map_source hi))
  have hc := hs.comp (φ.continuousAt hi)
  apply hc.congr_of_eventuallyEq
  filter_upwards [φ.open_source.mem_nhds hi] with q hq
  change P.weight k q = P.weight k (φ.symm (φ q))
  rw [φ.left_inv hq]

/-- A frame partition as a weight family. -/
def ChartWeightFamily.ofPartition (P : ComplexFibreFiniteFramePartition 𝔛) :
    ChartWeightFamily 𝔛 where
  K := P.frames
  chart := Subtype.val
  weight := P.weight
  continuous := partitionWeight_continuous 𝔛 P
  sum_one := P.sum_one
  support := P.support

theorem scalarDensityLaw (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (f : SmoothSection 𝔛) :
    DensityLaw 𝔛 (complexFibreLineScalarEnergyDensity 𝔛 A H f) :=
  ⟨complexFibreLineScalarEnergyDensity_continuousOn 𝔛 A H f,
    fun i j _ hz => complexFibreLineScalarEnergyDensity_transition 𝔛 A H f i j hz⟩

theorem dbarDensityLaw (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (f : SmoothSection 𝔛) :
    DensityLaw 𝔛 (complexFibreLineDbarEnergyDensity 𝔛 H f) :=
  ⟨complexFibreLineDbarEnergyDensity_continuousOn 𝔛 H f,
    fun i j _ hz => complexFibreLineDbarEnergyDensity_transition 𝔛 H f i j hz⟩

theorem scalarEnergy_eq_familyIntegral (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : SmoothSection 𝔛) :
    complexFibreIntegratedScalarEnergy 𝔛 P A H f =
      (ChartWeightFamily.ofPartition 𝔛 P).familyIntegral
        (complexFibreLineScalarEnergyDensity 𝔛 A H f) := rfl

theorem dbarEnergy_eq_familyIntegral (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (f : SmoothSection 𝔛) :
    complexFibreIntegratedDbarEnergy 𝔛 P H f =
      (ChartWeightFamily.ofPartition 𝔛 P).familyIntegral
        (complexFibreLineDbarEnergyDensity 𝔛 H f) := rfl

/-- Two area densities agreeing on every chart target. -/
def AreaAgree (A A' : ComplexFibreSmoothAreaDensity 𝔛) : Prop :=
  ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target → A.weight i z = A'.weight i z

/-- Two line metrics agreeing on every chart target. -/
def MetricAgree (H H' : ComplexFibreSmoothLineCoefficientMetric 𝔛) : Prop :=
  ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target → H.weight i z = H'.weight i z

variable {𝔛}

theorem scalarEnergy_indep (F : ChartWeightFamily 𝔛) {A A' : ComplexFibreSmoothAreaDensity 𝔛}
    {H H' : ComplexFibreSmoothLineCoefficientMetric 𝔛} (hA : AreaAgree 𝔛 A A')
    (hH : MetricAgree 𝔛 H H') (P : ComplexFibreFiniteFramePartition 𝔛) (f : SmoothSection 𝔛) :
    complexFibreIntegratedScalarEnergy 𝔛 P A H f =
      F.familyIntegral (complexFibreLineScalarEnergyDensity 𝔛 A' H' f) := by
  rw [scalarEnergy_eq_familyIntegral, (ChartWeightFamily.ofPartition 𝔛 P).familyIntegral_eq F
    (scalarDensityLaw 𝔛 A H f)]
  apply F.familyIntegral_congr
  intro i z hz
  unfold complexFibreLineScalarEnergyDensity
  rw [hA i z hz, hH i z hz]

theorem dbarEnergy_indep (F : ChartWeightFamily 𝔛)
    {H H' : ComplexFibreSmoothLineCoefficientMetric 𝔛}
    (hH : MetricAgree 𝔛 H H') (P : ComplexFibreFiniteFramePartition 𝔛) (f : SmoothSection 𝔛) :
    complexFibreIntegratedDbarEnergy 𝔛 P H f =
      F.familyIntegral (complexFibreLineDbarEnergyDensity 𝔛 H' f) := by
  rw [dbarEnergy_eq_familyIntegral, (ChartWeightFamily.ofPartition 𝔛 P).familyIntegral_eq F
    (dbarDensityLaw 𝔛 H f)]
  apply F.familyIntegral_congr
  intro i z hz
  unfold complexFibreLineDbarEnergyDensity
  rw [hH i z hz]

/-- **Partition independence.** The identity of smooth sections is an energy equivalence between
`(𝔛, P, A, H)` and `(𝔛, P', A', H')` for any two partitions, when the densities agree on the
chart targets. -/
def partitionEnergySectionEquiv (P P' : ComplexFibreFiniteFramePartition 𝔛)
    {A A' : ComplexFibreSmoothAreaDensity 𝔛} {H H' : ComplexFibreSmoothLineCoefficientMetric 𝔛}
    (hA : AreaAgree 𝔛 A A') (hH : MetricAgree 𝔛 H H') :
    EnergySectionEquiv 𝔛 P A H 𝔛 P' A' H' where
  toEquiv := LinearEquiv.refl ℂ _
  scalarEnergy f := by
    change complexFibreIntegratedScalarEnergy 𝔛 P' A' H' f =
      complexFibreIntegratedScalarEnergy 𝔛 P A H f
    rw [scalarEnergy_indep (ChartWeightFamily.ofPartition 𝔛 P) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) P' f, scalarEnergy_indep (ChartWeightFamily.ofPartition 𝔛 P) hA hH P f]
  dbarEnergy f := by
    change complexFibreIntegratedDbarEnergy 𝔛 P' H' f = complexFibreIntegratedDbarEnergy 𝔛 P H f
    rw [dbarEnergy_indep (ChartWeightFamily.ofPartition 𝔛 P) (fun _ _ _ => rfl) P' f,
      dbarEnergy_indep (ChartWeightFamily.ofPartition 𝔛 P) hH P f]

/-- **The spectral invariants do not depend on the partition** (nor on the values of the
densities off the chart targets). -/
theorem spectralInvariants_partition_indep (P P' : ComplexFibreFiniteFramePartition 𝔛)
    {A A' : ComplexFibreSmoothAreaDensity 𝔛} {H H' : ComplexFibreSmoothLineCoefficientMetric 𝔛}
    (hA : AreaAgree 𝔛 A A') (hH : MetricAgree 𝔛 H H') :
    complexFibreIntegratedZetaDeterminant 𝔛 P A H =
        complexFibreIntegratedZetaDeterminant 𝔛 P' A' H' ∧
      Lemma62Surface.zetaZero 𝔛 P A H = Lemma62Surface.zetaZero 𝔛 P' A' H' ∧
      Lemma62Surface.vol 𝔛 P A = Lemma62Surface.vol 𝔛 P' A' ∧
      Nat.card (HeatZetaBridge.ZeroIndex
          (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)) =
        Nat.card (HeatZetaBridge.ZeroIndex
          (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P' A' H')) ∧
      PaperJ.paperLogDet 𝔛 P A H = PaperJ.paperLogDet 𝔛 P' A' H' ∧
      PaperJ.paperStructureConst 𝔛 P A H = PaperJ.paperStructureConst 𝔛 P' A' H' :=
  spectralInvariants_of_sectionEquiv (partitionEnergySectionEquiv P P' hA hH)

theorem zetaDeterminant_partition_indep (P P' : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) :
    complexFibreIntegratedZetaDeterminant 𝔛 P A H =
      complexFibreIntegratedZetaDeterminant 𝔛 P' A H :=
  (spectralInvariants_partition_indep P P' (fun _ _ _ => rfl) (fun _ _ _ => rfl)).1

end ArithCoh.Archimedean.AtlasPort.AtlasIndependence
