module

public import RequestProject.Archimedean.ComplexFibreLineOneFromFrame
public import RequestProject.Archimedean.ComplexFibreFormL2OverlapCompatibility
public import RequestProject.Archimedean.ComplexFibreLineL2SmoothReconstruction

/-!
# Smooth reconstruction in the original one-form space

Smooth representatives of the actual completed partition coordinates determine
original local one-forms on the positive cover. Their compatibility follows
from the proved completed form overlap law. The existing original degree-one
sheaf gluing then constructs a global smooth form, and injectivity of the
actual finite coordinate map proves equality in the integrated completion.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance formL2SmoothReconstructionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- Completion preserves the exact measurable zero locus of a partition
coordinate, not just its larger compact topological support. -/
theorem complexFibreFormL2FiniteCoordinates_zero_off_positive
    (f : ComplexFibreFormL2 C σ hSmooth L P H) (i : P.frames) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionPositiveTarget C σ hSmooth L P i →
      complexFibreFormL2FiniteCoordinates C σ hSmooth L P H f i z = 0 := by
  apply (complexFibreFormL2Embedding_denseRange C σ hSmooth L P H).induction_on
    (p := fun f => ∀ᵐ z ∂volume,
      z ∉ complexFibrePartitionPositiveTarget C σ hSmooth L P i →
      complexFibreFormL2FiniteCoordinates C σ hSmooth L P H f i z = 0) f
  · exact (isClosed_chartL2_supported _
      (complexFibrePartitionPositiveTarget C σ hSmooth L P i).isOpen.measurableSet).preimage
        ((ContinuousLinearMap.proj i).comp
          (complexFibreFormL2FiniteCoordinates C σ hSmooth L P H)).continuous
  · intro s
    rw [complexFibreFormL2FiniteCoordinates_coe]
    change ∀ᵐ z ∂volume, z ∉ complexFibrePartitionPositiveTarget C σ hSmooth L P i →
      chartTestL2 (complexFibrePartitionFormTest C σ hSmooth L P i
        (complexFibreFormEnergySectionEquiv C σ hSmooth L P H s)) z = 0
    filter_upwards [coeFn_chartTestL2 (complexFibrePartitionFormTest C σ hSmooth L P i
      (complexFibreFormEnergySectionEquiv C σ hSmooth L P H s))] with z hz hnot
    rw [hz]
    by_cases ht : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
    · have hw : P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) = 0 :=
        le_antisymm (not_lt.mp (fun hp => hnot ⟨ht, hp⟩)) (P.nonneg i _)
      rw [complexFibrePartitionFormTest_apply C σ hSmooth L P i _ ht, hw, zero_smul]
    · exact complexFibrePartitionFormTest_apply_of_notMem C σ hSmooth L P i _ ht

/-- Local smooth representatives need no compatibility hypothesis. Their
pointwise transition law follows from the completed weighted overlap identity. -/
theorem complexFibreFormL2_smoothRepresentatives_transition
    (f : ComplexFibreFormL2 C σ hSmooth L P H)
    (u : P.frames → ℂ → ℂ)
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i)
      (complexFibrePartitionPositiveTarget C σ hSmooth L P i))
    (heq : ∀ i,
      (complexFibreFormL2FiniteCoordinates C σ hSmooth L P H f i : ℂ → ℂ)
        =ᵐ[volume.restrict (complexFibrePartitionPositiveTarget C σ hSmooth L P i)]
      fun z => (P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) : ℂ) * u i z)
    (i j : P.frames) (z : ℂ)
    (hz : z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L
      (complexFibrePartitionPositiveOpen C σ hSmooth L P i ⊓
        complexFibrePartitionPositiveOpen C σ hSmooth L P j) i.val).target) :
    u i z = complexFibreFormFrameCoefficient C σ hSmooth L i.val j.val z *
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
    (complexFibreFormL2FiniteCoordinates_weighted_overlap C σ hSmooth L P H f i j)
  have hae : u i =ᵐ[volume.restrict V.target] fun w =>
      complexFibreFormFrameCoefficient C σ hSmooth L i.val j.val w * u j (T w) := by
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
          (complexFibreFormFrameCoefficient C σ hSmooth L i.val j.val w *
            ((P.weight j ((φ i.val).symm w) : ℂ) * u j (T w))) := hw
      _ = _ := by ring
  have hconti : ContinuousOn (u i) V.target := (hu i).continuousOn.mono hsubi
  have hcontg :=
    (complexFibreFormFrameCoefficient_continuousOn C σ hSmooth L i.val j.val).mono hsub
  have hcontj : ContinuousOn (fun w => u j (T w)) V.target :=
    (hu j).continuousOn.comp (T.continuousOn.mono hsub) hmap
  exact Measure.eqOn_open_of_ae_eq hae V.open_target hconti (hcontg.mul hcontj) hz

/-- Smooth local representatives of the actual completed coefficients glue to
an original global smooth section with exactly the prescribed L2 embedding. -/
theorem complexFibreFormL2_exists_smooth_of_positive_representatives
    (f : ComplexFibreFormL2 C σ hSmooth L P H)
    (u : P.frames → ℂ → ℂ)
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i)
      (complexFibrePartitionPositiveTarget C σ hSmooth L P i))
    (heq : ∀ i,
      (complexFibreFormL2FiniteCoordinates C σ hSmooth L P H f i : ℂ → ℂ)
        =ᵐ[volume.restrict (complexFibrePartitionPositiveTarget C σ hSmooth L P i)]
      fun z => (P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) : ℂ) * u i z) :
    ∃ s : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤,
      complexFibreFormL2Embedding C σ hSmooth L P H
        ((complexFibreFormEnergySectionEquiv C σ hSmooth L P H).symm s) = f := by
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let U := complexFibrePartitionPositiveOpen C σ hSmooth L P
  let sf : ∀ i : P.frames, complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L (U i) :=
    fun i => complexFibreOpenLineOneFromFrameOn C σ hSmooth L (U i) i.val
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
    have hlocal := complexFibreFormL2_smoothRepresentatives_transition C σ hSmooth L P H
      f u hu heq i j ((φ i.val) p) hzij
    have hpj : p ∈ (φ j.val).source :=
      complexFibrePartitionPositiveOpen_subset C σ hSmooth L P j hj.2
    change form01 (complexFibreFormFrameCoefficient C σ hSmooth L k i.val z *
        u i ((φ i.val) p)) =
      form01 (complexFibreFormFrameCoefficient C σ hSmooth L k j.val z * u j ((φ j.val) p))
    change u i ((φ i.val) p) =
      complexFibreFormFrameCoefficient C σ hSmooth L i.val j.val ((φ i.val) p) *
        u j ((φ j.val) ((φ i.val).symm ((φ i.val) p))) at hlocal
    rw [hleft] at hlocal
    have hframe : complexFibreFormFrameCoefficient C σ hSmooth L k i.val z *
        complexFibreFormFrameCoefficient C σ hSmooth L i.val j.val ((φ i.val) p) =
        complexFibreFormFrameCoefficient C σ hSmooth L k j.val z :=
      complexFibreFormFrameCoefficient_comp_transport C σ hSmooth L k i.val j.val
        (z := z) ⟨hi.1, hpi⟩ hpj
    rw [hlocal, ← mul_assoc, hframe]
  have hc : TopCat.Presheaf.IsCompatible
      (complexFibreSmoothLineOnePresheaf C σ hSmooth L) U sf := by
    intro i j
    apply Subtype.ext
    funext k z
    exact hvalues i j k z.val ⟨z.property.1, z.property.2.1⟩
      ⟨z.property.1, z.property.2.2⟩
  let g := complexFibreLineOneGlue C σ hSmooth L U sf hc
  have htop : (⊤ : ComplexFibreAnalyticOpen C σ) ≤ iSup U := by
    rw [complexFibrePartitionPositiveOpen_cover]
  let s : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ :=
    complexFibreOpenLineOneRestrict C σ hSmooth L htop g
  have hs (i : P.frames) (z : ℂ)
      (hz : z ∈ complexFibrePartitionPositiveTarget C σ hSmooth L P i) :
      s.val i.val ⟨z, hz.1, mem_univ _⟩ 1 = u i z := by
    have hzi : z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L (iSup U) i.val).target :=
      ⟨hz.1, (le_iSup U i) hz.2⟩
    have heq : s.val i.val ⟨z, hz.1, mem_univ _⟩ = form01 (u i z) := by
      change complexFibreLineValuesGlue C σ hSmooth L U (fun i => (sf i).val)
        i.val ⟨z, hzi⟩ = _
      exact (complexFibreLineValuesGlue_eq C σ hSmooth L U (fun i => (sf i).val)
        hvalues i i.val ⟨z, hzi⟩ hz).trans
        (complexFibreOpenLineOneFromFrameOn_self C σ hSmooth L (U i) i.val
          (complexFibrePartitionPositiveOpen_subset C σ hSmooth L P i) (u i) (hu i) ⟨z, hz⟩)
    simpa only [form01, ContinuousLinearMap.smul_apply, dbarz_apply, star_one, smul_eq_mul,
      mul_one] using congrArg (fun F : ℂ →L[ℝ] ℂ => F 1) heq
  refine ⟨s, ?_⟩
  apply complexFibreFormL2FiniteCoordinates_injective C σ hSmooth L P H
  rw [complexFibreFormL2FiniteCoordinates_coe]
  funext i
  change chartTestL2 (complexFibrePartitionFormTest C σ hSmooth L P i s) =
    complexFibreFormL2FiniteCoordinates C σ hSmooth L P H f i
  apply Lp.ext
  filter_upwards [coeFn_chartTestL2 (complexFibrePartitionFormTest C σ hSmooth L P i s),
    ae_imp_of_ae_restrict (heq i),
    complexFibreFormL2FiniteCoordinates_zero_off_positive C σ hSmooth L P H f i]
    with z htest hrep hzero
  rw [htest]
  by_cases hz : z ∈ complexFibrePartitionPositiveTarget C σ hSmooth L P i
  · rw [complexFibrePartitionFormTest_apply C σ hSmooth L P i s hz.1, hs i z hz]
    simpa only [Complex.real_smul] using (hrep hz).symm
  · rw [hzero hz]
    by_cases ht : z ∈ (φ i.val).target
    · have hw : P.weight i ((φ i.val).symm z) = 0 :=
        le_antisymm (not_lt.mp (fun hp => hz ⟨ht, hp⟩)) (P.nonneg i _)
      rw [complexFibrePartitionFormTest_apply C σ hSmooth L P i s ht, hw, zero_smul]
    · exact complexFibrePartitionFormTest_apply_of_notMem C σ hSmooth L P i s ht

/-- A directly usable regularity interface: only the actual weighted scalar
coordinates need smooth representatives on their positive-weight domains.
Division by the nowhere-zero original weight is constructed in the proof. -/
theorem complexFibreFormL2_exists_smooth_of_smooth_coordinates
    (f : ComplexFibreFormL2 C σ hSmooth L P H)
    (v : P.frames → ℂ → ℂ)
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i)
      (complexFibrePartitionPositiveTarget C σ hSmooth L P i))
    (heq : ∀ i,
      (complexFibreFormL2FiniteCoordinates C σ hSmooth L P H f i : ℂ → ℂ)
        =ᵐ[volume.restrict (complexFibrePartitionPositiveTarget C σ hSmooth L P i)] v i) :
    ∃ s : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤,
      complexFibreFormL2Embedding C σ hSmooth L P H
        ((complexFibreFormEnergySectionEquiv C σ hSmooth L P H).symm s) = f := by
  let χ := fun i => complexFibrePartitionComplexWeightTest C σ hSmooth L P i
  have hχ (i : P.frames) (z : ℂ)
      (hz : z ∈ complexFibrePartitionPositiveTarget C σ hSmooth L P i) : χ i z ≠ 0 := by
    change (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) ≠ 0
    rw [complexFibrePartitionChartWeight_apply C σ hSmooth L P i hz.1]
    exact Complex.ofReal_ne_zero.mpr hz.2.ne'
  let u := fun i z => (χ i z)⁻¹ * v i z
  apply complexFibreFormL2_exists_smooth_of_positive_representatives C σ hSmooth L P H f u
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
theorem complexFibreFormL2_exists_smooth_of_locally_smooth_coordinates
    (f : ComplexFibreFormL2 C σ hSmooth L P H)
    (hloc : ∀ (i : P.frames) (z : ℂ),
      z ∈ complexFibrePartitionPositiveTarget C σ hSmooth L P i →
      ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧
        V ⊆ complexFibrePartitionPositiveTarget C σ hSmooth L P i ∧
        ∃ g : ℂ → ℂ, ContDiffOn ℝ ∞ g V ∧
          g =ᵐ[volume.restrict V]
            (complexFibreFormL2FiniteCoordinates C σ hSmooth L P H f i : ℂ → ℂ)) :
    ∃ s : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤,
      complexFibreFormL2Embedding C σ hSmooth L P H
        ((complexFibreFormEnergySectionEquiv C σ hSmooth L P H).symm s) = f := by
  choose v hv heq using (fun i => exists_contDiffOn_ae_eq_of_local
    (complexFibrePartitionPositiveTarget C σ hSmooth L P i).isOpen (hloc i))
  exact complexFibreFormL2_exists_smooth_of_smooth_coordinates C σ hSmooth L P H
    f v hv (fun i => (heq i).symm)

end ArithCoh.Archimedean
