module

public import RequestProject.Archimedean.ComplexFibreLineL2OverlapCompatibility
public import RequestProject.Archimedean.ComplexFibreLineDescentSheaves
public import RequestProject.Archimedean.ChartL2Support
public import RequestProject.Archimedean.ChartSmoothRepresentativeGluing
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Smooth reconstruction in the original line-section space

The positive sets of the actual finite partition cover the curve. A smooth
representative of each completed weighted coordinate on its positive set
therefore supplies a local original line section. The overlap law is proved
for the completed coordinates, and almost-everywhere equality of continuous
functions supplies pointwise compatibility. The existing smooth sheaf gluing
then gives a section whose actual integrated L2 embedding is the given vector.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineL2SmoothReconstructionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

/-- The actual framewise smooth partition weight is continuous on the curve. -/
theorem complexFibrePartitionWeight_continuous (i : P.frames) : Continuous (P.weight i) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨j, _, hp⟩ := P.cover p
  let φ := complexFibreLineFrameChart C σ hSmooth L j
  have hc : ContinuousAt (fun q => P.weight i (φ.symm (φ q))) p :=
    ((P.smooth i j).continuousOn.continuousAt
      (φ.open_target.mem_nhds (φ.map_source hp))).comp (φ.continuousAt hp)
  apply hc.congr_of_eventuallyEq
  filter_upwards [φ.open_source.mem_nhds hp] with q hq
  exact (congrArg (P.weight i) (φ.left_inv hq)).symm

/-- The actual positive-weight open of a selected frame. -/
def complexFibrePartitionPositiveOpen (i : P.frames) : ComplexFibreAnalyticOpen C σ :=
  ⟨{p | 0 < P.weight i p}, isOpen_lt continuous_const
    (complexFibrePartitionWeight_continuous C σ hSmooth L P i)⟩

theorem complexFibrePartitionPositiveOpen_subset (i : P.frames) :
    (complexFibrePartitionPositiveOpen C σ hSmooth L P i : Set _) ⊆
      (complexFibreLineFrameChart C σ hSmooth L i.val).source := by
  intro p hp
  exact P.support i (subset_tsupport _ (Function.mem_support.mpr hp.ne'))

theorem complexFibrePartitionPositiveOpen_cover :
    (⨆ i, complexFibrePartitionPositiveOpen C σ hSmooth L P i) = ⊤ := by
  apply top_unique
  intro p _
  obtain ⟨i, hi⟩ := complexFibrePartition_exists_pos C σ hSmooth L P p
  exact Opens.mem_iSup.mpr ⟨i, hi⟩

/-- The coordinate open where division by the original partition weight is valid. -/
def complexFibrePartitionPositiveTarget (i : P.frames) : Opens ℂ :=
  ⟨(complexFibreOpenLineFrameChart C σ hSmooth L
      (complexFibrePartitionPositiveOpen C σ hSmooth L P i) i.val).target,
    (complexFibreOpenLineFrameChart C σ hSmooth L
      (complexFibrePartitionPositiveOpen C σ hSmooth L P i) i.val).open_target⟩

/-- A coefficient smooth on the relevant open target defines an original local
line section. Smoothness outside that target is unnecessary. -/
def complexFibreOpenLineZeroFromFrameOn
    (V : ComplexFibreAnalyticOpen C σ) (i : ComplexFibreLineFrameChartIndex C σ L)
    (hV : (V : Set _) ⊆ (complexFibreLineFrameChart C σ hSmooth L i).source)
    (u : ℂ → ℂ)
    (hu : ContDiffOn ℝ ∞ u (complexFibreOpenLineFrameChart C σ hSmooth L V i).target) :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L V := by
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let ψ := complexFibreOpenLineFrameChart C σ hSmooth L V
  let g := complexFibreLineFrameCoefficient C σ hSmooth L
  let F : ∀ j : ComplexFibreLineFrameChartIndex C σ L, ℂ → ℂ :=
    fun j z => g j i z * u (((φ j).symm.trans (φ i)) z)
  refine ⟨fun j z => F j z.val, ?_, ?_⟩
  · intro j
    refine ⟨F j, ?_, fun _ => rfl⟩
    intro z hz
    have hzji : z ∈ ((φ j).symm.trans (φ i)).source := ⟨hz.1, hV hz.2⟩
    have hg : ContDiffAt ℝ ∞ (g j i) z :=
      (((complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L j i)
        z hzji).restrictScalars (𝕜 := ℝ)).contDiffAt
    have hT : ContDiffAt ℝ ∞ ((φ j).symm.trans (φ i) : ℂ → ℂ) z :=
      (((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L j i)
        z hzji).restrictScalars (𝕜 := ℝ)).contDiffAt
    have hui : ContDiffAt ℝ ∞ u (((φ j).symm.trans (φ i)) z) :=
      hu.contDiffAt ((ψ i).open_target.mem_nhds ((ψ i).map_source ⟨hV hz.2, hz.2⟩))
    exact (hg.mul (hui.comp z hT)).contDiffWithinAt
  · intro j k z hz
    have hjk : z ∈ ((φ j).symm.trans (φ k)).source := ⟨hz.1.1, hz.2.1⟩
    have hi : (φ j).symm z ∈ (φ i).source := hV hz.1.2
    have hc := complexFibreLineFrameCoefficient_comp_transport C σ hSmooth L j k i z hjk hi
    change g j i z * u ((φ i) ((φ j).symm z)) =
      g j k z * (g k i ((φ k) ((φ j).symm z)) *
        u ((φ i) ((φ k).symm ((φ k) ((φ j).symm z)))))
    have hinv : (φ k).symm ((φ k) ((φ j).symm z)) = (φ j).symm z :=
      (φ k).left_inv hjk.2
    rw [hinv, ← mul_assoc]
    exact congrArg (fun a : ℂ => a * u ((φ i) ((φ j).symm z))) hc.symm

theorem complexFibreOpenLineZeroFromFrameOn_self
    (V : ComplexFibreAnalyticOpen C σ) (i : ComplexFibreLineFrameChartIndex C σ L)
    (hV : (V : Set _) ⊆ (complexFibreLineFrameChart C σ hSmooth L i).source)
    (u : ℂ → ℂ)
    (hu : ContDiffOn ℝ ∞ u (complexFibreOpenLineFrameChart C σ hSmooth L V i).target)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L V i).target}) :
    (complexFibreOpenLineZeroFromFrameOn C σ hSmooth L V i hV u hu).val i z = u z.val := by
  change complexFibreLineFrameCoefficient C σ hSmooth L i i z.val *
    u ((complexFibreLineFrameChart C σ hSmooth L i)
      ((complexFibreLineFrameChart C σ hSmooth L i).symm z.val)) = _
  rw [complexFibreLineFrameCoefficient_self C σ hSmooth L i z.val z.property.1,
    (complexFibreLineFrameChart C σ hSmooth L i).right_inv z.property.1, one_mul]

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- Completion preserves the exact measurable zero locus of a partition
coordinate, not just its larger compact topological support. -/
theorem complexFibreLineL2FiniteCoordinates_zero_off_positive
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) (i : P.frames) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionPositiveTarget C σ hSmooth L P i →
      complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f i z = 0 := by
  apply (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H).induction_on
    (p := fun f => ∀ᵐ z ∂volume,
      z ∉ complexFibrePartitionPositiveTarget C σ hSmooth L P i →
      complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f i z = 0) f
  · exact (isClosed_chartL2_supported _
      (complexFibrePartitionPositiveTarget C σ hSmooth L P i).isOpen.measurableSet).preimage
        ((ContinuousLinearMap.proj i).comp
          (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H)).continuous
  · intro s
    rw [complexFibreLineL2FiniteCoordinates_coe]
    change ∀ᵐ z ∂volume, z ∉ complexFibrePartitionPositiveTarget C σ hSmooth L P i →
      chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P i
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H s)) z = 0
    filter_upwards [coeFn_chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P i
      (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H s))] with z hz hnot
    rw [hz]
    by_cases ht : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
    · have hw : P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) = 0 :=
        le_antisymm (not_lt.mp (fun hp => hnot ⟨ht, hp⟩)) (P.nonneg i _)
      rw [complexFibrePartitionCoefficientTest_apply C σ hSmooth L P i _ ht, hw, zero_smul]
    · exact complexFibrePartitionCoefficientTest_apply_of_notMem C σ hSmooth L P i _ ht

/-- Local smooth representatives need no compatibility hypothesis. Their
pointwise transition law follows from the completed weighted overlap identity. -/
theorem complexFibreLineL2_smoothRepresentatives_transition
    (f : ComplexFibreLineL2 C σ hSmooth L P A H)
    (u : P.frames → ℂ → ℂ)
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i)
      (complexFibrePartitionPositiveTarget C σ hSmooth L P i))
    (heq : ∀ i,
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f i : ℂ → ℂ)
        =ᵐ[volume.restrict (complexFibrePartitionPositiveTarget C σ hSmooth L P i)]
      fun z => (P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) : ℂ) * u i z)
    (i j : P.frames) (z : ℂ)
    (hz : z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L
      (complexFibrePartitionPositiveOpen C σ hSmooth L P i ⊓
        complexFibrePartitionPositiveOpen C σ hSmooth L P j) i.val).target) :
    u i z = complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val z *
      u j (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j.val)) z) := by
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let T := (φ i.val).symm.trans (φ j.val)
  let V := (complexFibreOpenLineFrameChart C σ hSmooth L
    (complexFibrePartitionPositiveOpen C σ hSmooth L P i ⊓
      complexFibrePartitionPositiveOpen C σ hSmooth L P j) i.val)
  have hsub : V.target ⊆ T.source := fun w hw =>
    ⟨hw.1, complexFibrePartitionPositiveOpen_subset C σ hSmooth L P j hw.2.2⟩
  have hsubi : V.target ⊆ complexFibrePartitionPositiveTarget C σ hSmooth L P i :=
    fun w hw => ⟨hw.1, hw.2.1⟩
  have hmap : MapsTo T V.target (complexFibrePartitionPositiveTarget C σ hSmooth L P j) := by
    intro w hw
    have hpj : (φ i.val).symm w ∈ (φ j.val).source := (hsub hw).2
    refine ⟨(φ j.val).map_source hpj, ?_⟩
    change 0 < P.weight j ((φ j.val).symm ((φ j.val) ((φ i.val).symm w)))
    rw [(φ j.val).left_inv hpj]
    exact hw.2.2
  have hqi := ae_restrict_of_ae_restrict_of_subset hsubi (heq i)
  have hqj := complexFibreFrameTransition_ae_pullback_mapsTo C σ hSmooth L i.val j.val
    V.open_target.measurableSet hsub hmap (heq j)
  have hov := ae_restrict_of_ae_restrict_of_subset hsub
    (complexFibreLineL2FiniteCoordinates_weighted_overlap C σ hSmooth L P A H f i j)
  have hae : u i =ᵐ[volume.restrict V.target] fun w =>
      complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val w * u j (T w) := by
    filter_upwards [hqi, hqj, hov, ae_restrict_mem V.open_target.measurableSet]
      with w hi hj hw hmem
    have hpj : (φ i.val).symm w ∈ (φ j.val).source := (hsub hmem).2
    change _ = (P.weight j ((φ j.val).symm ((φ j.val) ((φ i.val).symm w))) : ℂ) *
      u j (T w) at hj
    rw [(φ j.val).left_inv hpj] at hj
    rw [hi, hj] at hw
    have hwi : (P.weight i ((φ i.val).symm w) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hmem.2.1.ne'
    have hwj : (P.weight j ((φ i.val).symm w) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hmem.2.2.ne'
    apply mul_left_cancel₀ (mul_ne_zero hwj hwi)
    calc
      _ = (P.weight j ((φ i.val).symm w) : ℂ) *
          ((P.weight i ((φ i.val).symm w) : ℂ) * u i w) := by ring
      _ = (P.weight i ((φ i.val).symm w) : ℂ) *
          (complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val w *
            ((P.weight j ((φ i.val).symm w) : ℂ) * u j (T w))) := hw
      _ = _ := by ring
  have hconti : ContinuousOn (u i) V.target := (hu i).continuousOn.mono hsubi
  have hcontg :=
    (complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L i.val j.val).continuousOn.mono hsub
  have hcontj : ContinuousOn (fun w => u j (T w)) V.target :=
    (hu j).continuousOn.comp (T.continuousOn.mono hsub) hmap
  exact Measure.eqOn_open_of_ae_eq hae V.open_target hconti (hcontg.mul hcontj) hz

/-- Smooth local representatives of the actual completed coefficients glue to
an original global smooth section with exactly the prescribed L2 embedding. -/
theorem complexFibreLineL2_exists_smooth_of_positive_representatives
    (f : ComplexFibreLineL2 C σ hSmooth L P A H)
    (u : P.frames → ℂ → ℂ)
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i)
      (complexFibrePartitionPositiveTarget C σ hSmooth L P i))
    (heq : ∀ i,
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f i : ℂ → ℂ)
        =ᵐ[volume.restrict (complexFibrePartitionPositiveTarget C σ hSmooth L P i)]
      fun z => (P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) : ℂ) * u i z) :
    ∃ s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤,
      complexFibreLineL2Embedding C σ hSmooth L P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm s) = f := by
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let U := complexFibrePartitionPositiveOpen C σ hSmooth L P
  let sf : ∀ i : P.frames, complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L (U i) :=
    fun i => complexFibreOpenLineZeroFromFrameOn C σ hSmooth L (U i) i.val
      (complexFibrePartitionPositiveOpen_subset C σ hSmooth L P i) (u i) (hu i)
  have hvalues : ComplexFibreLineValuesCompatible C σ hSmooth L U (fun i => (sf i).val) := by
    intro i j k z hi hj
    let p := (φ k).symm z
    have hpi : p ∈ (φ i.val).source :=
      complexFibrePartitionPositiveOpen_subset C σ hSmooth L P i hi.2
    have hzi : (φ i.val) p ∈ (φ i.val).target := (φ i.val).map_source hpi
    have hleft : (φ i.val).symm ((φ i.val) p) = p := (φ i.val).left_inv hpi
    have hzij : (φ i.val) p ∈ (complexFibreOpenLineFrameChart C σ hSmooth L
        (U i ⊓ U j) i.val).target := by
      refine ⟨hzi, ?_⟩
      change (φ i.val).symm ((φ i.val) p) ∈ (U i ⊓ U j : ComplexFibreAnalyticOpen C σ)
      rw [hleft]
      exact ⟨hi.2, hj.2⟩
    have hlocal := complexFibreLineL2_smoothRepresentatives_transition C σ hSmooth L P A H
      f u hu heq i j ((φ i.val) p) hzij
    change (sf i).val k ⟨z, hi⟩ = (sf j).val k ⟨z, hj⟩
    rw [(sf i).property.2 k i.val z ⟨hi, hpi, hi.2⟩,
      (sf j).property.2 k i.val z ⟨hj, hpi, hj.2⟩]
    apply congrArg (fun a : ℂ => complexFibreLineFrameCoefficient C σ hSmooth L k i.val z * a)
    change (sf i).val i.val ⟨(φ i.val) p, _⟩ = (sf j).val i.val ⟨(φ i.val) p, _⟩
    rw [complexFibreOpenLineZeroFromFrameOn_self]
    exact hlocal
  have hc : TopCat.Presheaf.IsCompatible
      (complexFibreSmoothLineZeroPresheaf C σ hSmooth L) U sf := by
    intro i j
    apply Subtype.ext
    funext k z
    exact hvalues i j k z.val ⟨z.property.1, z.property.2.1⟩
      ⟨z.property.1, z.property.2.2⟩
  let g := complexFibreLineZeroGlue C σ hSmooth L U sf hc
  have htop : (⊤ : ComplexFibreAnalyticOpen C σ) ≤ iSup U := by
    rw [complexFibrePartitionPositiveOpen_cover]
  let s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤ :=
    complexFibreOpenLineZeroRestrict C σ hSmooth L htop g
  have hs (i : P.frames) (z : ℂ)
      (hz : z ∈ complexFibrePartitionPositiveTarget C σ hSmooth L P i) :
      s.val i.val ⟨z, hz.1, mem_univ _⟩ = u i z := by
    have hzi : z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L (iSup U) i.val).target :=
      ⟨hz.1, (le_iSup U i) hz.2⟩
    change complexFibreLineValuesGlue C σ hSmooth L U (fun i => (sf i).val)
      i.val ⟨z, hzi⟩ = _
    exact (complexFibreLineValuesGlue_eq C σ hSmooth L U (fun i => (sf i).val)
      hvalues i i.val ⟨z, hzi⟩ hz).trans
      (complexFibreOpenLineZeroFromFrameOn_self C σ hSmooth L (U i) i.val
        (complexFibrePartitionPositiveOpen_subset C σ hSmooth L P i) (u i) (hu i) ⟨z, hz⟩)
  refine ⟨s, ?_⟩
  apply complexFibreLineL2FiniteCoordinates_injective C σ hSmooth L P A H
  rw [complexFibreLineL2FiniteCoordinates_coe]
  funext i
  change chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P i s) =
    complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f i
  apply Lp.ext
  filter_upwards [coeFn_chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P i s),
    ae_imp_of_ae_restrict (heq i),
    complexFibreLineL2FiniteCoordinates_zero_off_positive C σ hSmooth L P A H f i]
    with z htest hrep hzero
  rw [htest]
  by_cases hz : z ∈ complexFibrePartitionPositiveTarget C σ hSmooth L P i
  · rw [complexFibrePartitionCoefficientTest_apply C σ hSmooth L P i s hz.1, hs i z hz]
    simpa only [Complex.real_smul] using (hrep hz).symm
  · rw [hzero hz]
    by_cases ht : z ∈ (φ i.val).target
    · have hw : P.weight i ((φ i.val).symm z) = 0 :=
        le_antisymm (not_lt.mp (fun hp => hz ⟨ht, hp⟩)) (P.nonneg i _)
      rw [complexFibrePartitionCoefficientTest_apply C σ hSmooth L P i s ht, hw, zero_smul]
    · exact complexFibrePartitionCoefficientTest_apply_of_notMem C σ hSmooth L P i s ht

/-- A directly usable regularity interface: only the actual weighted scalar
coordinates need smooth representatives on their positive-weight domains.
Division by the nowhere-zero original weight is constructed in the proof. -/
theorem complexFibreLineL2_exists_smooth_of_smooth_coordinates
    (f : ComplexFibreLineL2 C σ hSmooth L P A H)
    (v : P.frames → ℂ → ℂ)
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i)
      (complexFibrePartitionPositiveTarget C σ hSmooth L P i))
    (heq : ∀ i,
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f i : ℂ → ℂ)
        =ᵐ[volume.restrict (complexFibrePartitionPositiveTarget C σ hSmooth L P i)] v i) :
    ∃ s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤,
      complexFibreLineL2Embedding C σ hSmooth L P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm s) = f := by
  let χ := fun i => complexFibrePartitionComplexWeightTest C σ hSmooth L P i
  have hχ (i : P.frames) (z : ℂ)
      (hz : z ∈ complexFibrePartitionPositiveTarget C σ hSmooth L P i) : χ i z ≠ 0 := by
    change (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) ≠ 0
    rw [complexFibrePartitionChartWeight_apply C σ hSmooth L P i hz.1]
    exact Complex.ofReal_ne_zero.mpr hz.2.ne'
  let u := fun i z => (χ i z)⁻¹ * v i z
  apply complexFibreLineL2_exists_smooth_of_positive_representatives C σ hSmooth L P A H f u
  · intro i
    exact ((χ i).contDiff.contDiffOn.inv (hχ i)).mul (hv i)
  · intro i
    filter_upwards [heq i, ae_restrict_mem
      (complexFibrePartitionPositiveTarget C σ hSmooth L P i).isOpen.measurableSet]
      with z he hz
    rw [he]
    have hweight : (P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) : ℂ) =
        χ i z := by
      change _ = (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ)
      rw [complexFibrePartitionChartWeight_apply C σ hSmooth L P i hz.1]
    change v i z = _ * ((χ i z)⁻¹ * v i z)
    rw [hweight, ← mul_assoc, mul_inv_cancel₀ (hχ i z hz), one_mul]

/-- Fully local scalar regularity suffices. Both scalar patch compatibility
and line-frame compatibility are consequences, not hypotheses. -/
theorem complexFibreLineL2_exists_smooth_of_locally_smooth_coordinates
    (f : ComplexFibreLineL2 C σ hSmooth L P A H)
    (hloc : ∀ (i : P.frames) (z : ℂ),
      z ∈ complexFibrePartitionPositiveTarget C σ hSmooth L P i →
      ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧
        V ⊆ complexFibrePartitionPositiveTarget C σ hSmooth L P i ∧
        ∃ g : ℂ → ℂ, ContDiffOn ℝ ∞ g V ∧
          g =ᵐ[volume.restrict V]
            (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f i : ℂ → ℂ)) :
    ∃ s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤,
      complexFibreLineL2Embedding C σ hSmooth L P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm s) = f := by
  choose v hv heq using (fun i => exists_contDiffOn_ae_eq_of_local
    (complexFibrePartitionPositiveTarget C σ hSmooth L P i).isOpen (hloc i))
  exact complexFibreLineL2_exists_smooth_of_smooth_coordinates C σ hSmooth L P A H
    f v hv (fun i => (heq i).symm)

end ArithCoh.Archimedean
