module

public import RequestProject.Jorgenson.Surface.HodgeStarLineOneFromFrame
public import RequestProject.Jorgenson.Surface.HodgeStarFormL2OverlapCompatibility
public import RequestProject.Jorgenson.Surface.AtlasPort.LineL2SmoothReconstruction

/-!
# Smooth reconstruction in the original one-form space

Smooth representatives of the actual completed partition coordinates determine
original local one-forms on the positive cover. Their compatibility follows
from the proved completed form overlap law. The existing original degree-one
sheaf gluing then constructs a global smooth form, and injectivity of the
actual finite coordinate map proves equality in the integrated completion.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort.HodgeStar

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- Completion preserves the exact measurable zero locus of a partition
coordinate, not just its larger compact topological support. -/
theorem complexFibreFormL2FiniteCoordinates_zero_off_positive
    (f : ComplexFibreFormL2 𝔛 P H) (i : P.frames) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionPositiveTarget 𝔛 P i →
      complexFibreFormL2FiniteCoordinates 𝔛 P H f i z = 0 := by
  apply (complexFibreFormL2Embedding_denseRange 𝔛 P H).induction_on
    (p := fun f => ∀ᵐ z ∂volume,
      z ∉ complexFibrePartitionPositiveTarget 𝔛 P i →
      complexFibreFormL2FiniteCoordinates 𝔛 P H f i z = 0) f
  · exact (isClosed_chartL2_supported _
      (complexFibrePartitionPositiveTarget 𝔛 P i).isOpen.measurableSet).preimage
        ((ContinuousLinearMap.proj i).comp
          (complexFibreFormL2FiniteCoordinates 𝔛 P H)).continuous
  · intro s
    rw [complexFibreFormL2FiniteCoordinates_coe]
    change ∀ᵐ z ∂volume, z ∉ complexFibrePartitionPositiveTarget 𝔛 P i →
      chartTestL2 (complexFibrePartitionFormTest 𝔛 P i
        (complexFibreFormEnergySectionEquiv 𝔛 P H s)) z = 0
    filter_upwards [coeFn_chartTestL2 (complexFibrePartitionFormTest 𝔛 P i
      (complexFibreFormEnergySectionEquiv 𝔛 P H s))] with z hz hnot
    rw [hz]
    by_cases ht : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
    · have hw : P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) = 0 :=
        le_antisymm (not_lt.mp (fun hp => hnot ⟨ht, hp⟩)) (P.nonneg i _)
      rw [complexFibrePartitionFormTest_apply 𝔛 P i _ ht, hw, zero_smul]
    · exact complexFibrePartitionFormTest_apply_of_notMem 𝔛 P i _ ht

/-- Local smooth representatives need no compatibility hypothesis. Their
pointwise transition law follows from the completed weighted overlap identity. -/
theorem complexFibreFormL2_smoothRepresentatives_transition
    (f : ComplexFibreFormL2 𝔛 P H)
    (u : P.frames → ℂ → ℂ)
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i)
      (complexFibrePartitionPositiveTarget 𝔛 P i))
    (heq : ∀ i,
      (complexFibreFormL2FiniteCoordinates 𝔛 P H f i : ℂ → ℂ)
        =ᵐ[volume.restrict (complexFibrePartitionPositiveTarget 𝔛 P i)]
      fun z => (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) * u i z)
    (i j : P.frames) (z : ℂ)
    (hz : z ∈ (complexFibreOpenLineFrameChart 𝔛
      (complexFibrePartitionPositiveOpen 𝔛 P i ⊓
        complexFibrePartitionPositiveOpen 𝔛 P j) i.val).target) :
    u i z = complexFibreFormFrameCoefficient 𝔛 i.val j.val z *
      u j (((complexFibreLineFrameChart 𝔛 i.val).symm.trans
        (complexFibreLineFrameChart 𝔛 j.val)) z) := by
  let φ := complexFibreLineFrameChart 𝔛
  let T := (φ i.val).symm.trans (φ j.val)
  let V := (complexFibreOpenLineFrameChart 𝔛
    (complexFibrePartitionPositiveOpen 𝔛 P i ⊓
      complexFibrePartitionPositiveOpen 𝔛 P j) i.val)
  have hsub : V.target ⊆ T.source := fun w hw =>
    ⟨hw.1, complexFibrePartitionPositiveOpen_subset 𝔛 P j hw.2.2⟩
  have hsubi : V.target ⊆ complexFibrePartitionPositiveTarget 𝔛 P i :=
    fun w hw => ⟨hw.1, hw.2.1⟩
  have hmap : MapsTo T V.target (complexFibrePartitionPositiveTarget 𝔛 P j) := by
    intro w hw
    have hpj : (φ i.val).symm w ∈ (φ j.val).source := (hsub hw).2
    refine ⟨(φ j.val).map_source hpj, ?_⟩
    change 0 < P.weight j ((φ j.val).symm ((φ j.val) ((φ i.val).symm w)))
    rw [(φ j.val).left_inv hpj]
    exact hw.2.2
  have hqi := ae_restrict_of_ae_restrict_of_subset hsubi (heq i)
  have hqj := complexFibreFrameTransition_ae_pullback_mapsTo 𝔛 i.val j.val
    V.open_target.measurableSet hsub hmap (heq j)
  have hov := ae_restrict_of_ae_restrict_of_subset hsub
    (complexFibreFormL2FiniteCoordinates_weighted_overlap 𝔛 P H f i j)
  have hae : u i =ᵐ[volume.restrict V.target] fun w =>
      complexFibreFormFrameCoefficient 𝔛 i.val j.val w * u j (T w) := by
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
          (complexFibreFormFrameCoefficient 𝔛 i.val j.val w *
            ((P.weight j ((φ i.val).symm w) : ℂ) * u j (T w))) := hw
      _ = _ := by ring
  have hconti : ContinuousOn (u i) V.target := (hu i).continuousOn.mono hsubi
  have hcontg :=
    (complexFibreFormFrameCoefficient_continuousOn 𝔛 i.val j.val).mono hsub
  have hcontj : ContinuousOn (fun w => u j (T w)) V.target :=
    (hu j).continuousOn.comp (T.continuousOn.mono hsub) hmap
  exact Measure.eqOn_open_of_ae_eq hae V.open_target hconti (hcontg.mul hcontj) hz

/-- Smooth local representatives of the actual completed coefficients glue to
an original global smooth section with exactly the prescribed L2 embedding. -/
theorem complexFibreFormL2_exists_smooth_of_positive_representatives
    (f : ComplexFibreFormL2 𝔛 P H)
    (u : P.frames → ℂ → ℂ)
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i)
      (complexFibrePartitionPositiveTarget 𝔛 P i))
    (heq : ∀ i,
      (complexFibreFormL2FiniteCoordinates 𝔛 P H f i : ℂ → ℂ)
        =ᵐ[volume.restrict (complexFibrePartitionPositiveTarget 𝔛 P i)]
      fun z => (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) * u i z) :
    ∃ s : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤,
      complexFibreFormL2Embedding 𝔛 P H
        ((complexFibreFormEnergySectionEquiv 𝔛 P H).symm s) = f := by
  let φ := complexFibreLineFrameChart 𝔛
  let U := complexFibrePartitionPositiveOpen 𝔛 P
  let sf : ∀ i : P.frames, complexFibreOpenSmoothLineOneSubmodule 𝔛 (U i) :=
    fun i => complexFibreOpenLineOneFromFrameOn 𝔛 (U i) i.val
      (complexFibrePartitionPositiveOpen_subset 𝔛 P i) (u i) (hu i)
  have hvalues : ComplexFibreLineValuesCompatible 𝔛 U (fun i => (sf i).val) := by
    intro i j k z hi hj
    let p := (φ k).symm z
    have hpi : p ∈ (φ i.val).source :=
      complexFibrePartitionPositiveOpen_subset 𝔛 P i hi.2
    have hzi : (φ i.val) p ∈ (φ i.val).target := (φ i.val).map_source hpi
    have hleft : (φ i.val).symm ((φ i.val) p) = p := (φ i.val).left_inv hpi
    have hzij : (φ i.val) p ∈ (complexFibreOpenLineFrameChart 𝔛
        (U i ⊓ U j) i.val).target := by
      refine ⟨hzi, ?_⟩
      change (φ i.val).symm ((φ i.val) p) ∈ (U i ⊓ U j : (TopologicalSpace.Opens 𝔐))
      rw [hleft]
      exact ⟨hi.2, hj.2⟩
    have hlocal := complexFibreFormL2_smoothRepresentatives_transition 𝔛 P H
      f u hu heq i j ((φ i.val) p) hzij
    have hpj : p ∈ (φ j.val).source :=
      complexFibrePartitionPositiveOpen_subset 𝔛 P j hj.2
    change form01 (complexFibreFormFrameCoefficient 𝔛 k i.val z *
        u i ((φ i.val) p)) =
      form01 (complexFibreFormFrameCoefficient 𝔛 k j.val z * u j ((φ j.val) p))
    change u i ((φ i.val) p) =
      complexFibreFormFrameCoefficient 𝔛 i.val j.val ((φ i.val) p) *
        u j ((φ j.val) ((φ i.val).symm ((φ i.val) p))) at hlocal
    rw [hleft] at hlocal
    have hframe : complexFibreFormFrameCoefficient 𝔛 k i.val z *
        complexFibreFormFrameCoefficient 𝔛 i.val j.val ((φ i.val) p) =
        complexFibreFormFrameCoefficient 𝔛 k j.val z :=
      complexFibreFormFrameCoefficient_comp_transport 𝔛 k i.val j.val
        (z := z) ⟨hi.1, hpi⟩ hpj
    rw [hlocal, ← mul_assoc, hframe]
  have hc : TopCat.Presheaf.IsCompatible
      (complexFibreSmoothLineOnePresheaf 𝔛) U sf := by
    intro i j
    apply Subtype.ext
    funext k z
    exact hvalues i j k z.val ⟨z.property.1, z.property.2.1⟩
      ⟨z.property.1, z.property.2.2⟩
  let g := complexFibreLineOneGlue 𝔛 U sf hc
  have htop : (⊤ : (TopologicalSpace.Opens 𝔐)) ≤ iSup U := by
    rw [complexFibrePartitionPositiveOpen_cover]
  let s : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤ :=
    complexFibreOpenLineOneRestrict 𝔛 htop g
  have hs (i : P.frames) (z : ℂ)
      (hz : z ∈ complexFibrePartitionPositiveTarget 𝔛 P i) :
      s.val i.val ⟨z, hz.1, mem_univ _⟩ 1 = u i z := by
    have hzi : z ∈ (complexFibreOpenLineFrameChart 𝔛 (iSup U) i.val).target :=
      ⟨hz.1, (le_iSup U i) hz.2⟩
    have heq : s.val i.val ⟨z, hz.1, mem_univ _⟩ = form01 (u i z) := by
      change complexFibreLineValuesGlue 𝔛 U (fun i => (sf i).val)
        i.val ⟨z, hzi⟩ = _
      exact (complexFibreLineValuesGlue_eq 𝔛 U (fun i => (sf i).val)
        hvalues i i.val ⟨z, hzi⟩ hz).trans
        (complexFibreOpenLineOneFromFrameOn_self 𝔛 (U i) i.val
          (complexFibrePartitionPositiveOpen_subset 𝔛 P i) (u i) (hu i) ⟨z, hz⟩)
    simpa only [form01, ContinuousLinearMap.smul_apply, dbarz_apply, star_one, smul_eq_mul,
      mul_one] using congrArg (fun F : ℂ →L[ℝ] ℂ => F 1) heq
  refine ⟨s, ?_⟩
  apply complexFibreFormL2FiniteCoordinates_injective 𝔛 P H
  rw [complexFibreFormL2FiniteCoordinates_coe]
  funext i
  change chartTestL2 (complexFibrePartitionFormTest 𝔛 P i s) =
    complexFibreFormL2FiniteCoordinates 𝔛 P H f i
  apply Lp.ext
  filter_upwards [coeFn_chartTestL2 (complexFibrePartitionFormTest 𝔛 P i s),
    ae_imp_of_ae_restrict (heq i),
    complexFibreFormL2FiniteCoordinates_zero_off_positive 𝔛 P H f i]
    with z htest hrep hzero
  rw [htest]
  by_cases hz : z ∈ complexFibrePartitionPositiveTarget 𝔛 P i
  · rw [complexFibrePartitionFormTest_apply 𝔛 P i s hz.1, hs i z hz]
    simpa only [Complex.real_smul] using (hrep hz).symm
  · rw [hzero hz]
    by_cases ht : z ∈ (φ i.val).target
    · have hw : P.weight i ((φ i.val).symm z) = 0 :=
        le_antisymm (not_lt.mp (fun hp => hz ⟨ht, hp⟩)) (P.nonneg i _)
      rw [complexFibrePartitionFormTest_apply 𝔛 P i s ht, hw, zero_smul]
    · exact complexFibrePartitionFormTest_apply_of_notMem 𝔛 P i s ht

/-- A directly usable regularity interface: only the actual weighted scalar
coordinates need smooth representatives on their positive-weight domains.
Division by the nowhere-zero original weight is constructed in the proof. -/
theorem complexFibreFormL2_exists_smooth_of_smooth_coordinates
    (f : ComplexFibreFormL2 𝔛 P H)
    (v : P.frames → ℂ → ℂ)
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i)
      (complexFibrePartitionPositiveTarget 𝔛 P i))
    (heq : ∀ i,
      (complexFibreFormL2FiniteCoordinates 𝔛 P H f i : ℂ → ℂ)
        =ᵐ[volume.restrict (complexFibrePartitionPositiveTarget 𝔛 P i)] v i) :
    ∃ s : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤,
      complexFibreFormL2Embedding 𝔛 P H
        ((complexFibreFormEnergySectionEquiv 𝔛 P H).symm s) = f := by
  let χ := fun i => complexFibrePartitionComplexWeightTest 𝔛 P i
  have hχ (i : P.frames) (z : ℂ)
      (hz : z ∈ complexFibrePartitionPositiveTarget 𝔛 P i) : χ i z ≠ 0 := by
    change (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) ≠ 0
    rw [complexFibrePartitionChartWeight_apply 𝔛 P i hz.1]
    exact Complex.ofReal_ne_zero.mpr hz.2.ne'
  let u := fun i z => (χ i z)⁻¹ * v i z
  apply complexFibreFormL2_exists_smooth_of_positive_representatives 𝔛 P H f u
  · intro i
    exact ((χ i).contDiff.contDiffOn.inv (hχ i)).mul (hv i)
  · intro i
    filter_upwards [heq i, ae_restrict_mem
      (complexFibrePartitionPositiveTarget 𝔛 P i).isOpen.measurableSet]
      with z he hz
    rw [he]
    have hweight : (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) =
        χ i z := by
      change _ = (complexFibrePartitionChartWeight 𝔛 P i z : ℂ)
      rw [complexFibrePartitionChartWeight_apply 𝔛 P i hz.1]
    change v i z = _ * ((χ i z)⁻¹ * v i z)
    rw [hweight, ← mul_assoc, mul_inv_cancel₀ (hχ i z hz), one_mul]

/-- Fully local scalar regularity suffices. Both scalar patch compatibility
and line-frame compatibility are consequences, not hypotheses. -/
theorem complexFibreFormL2_exists_smooth_of_locally_smooth_coordinates
    (f : ComplexFibreFormL2 𝔛 P H)
    (hloc : ∀ (i : P.frames) (z : ℂ),
      z ∈ complexFibrePartitionPositiveTarget 𝔛 P i →
      ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧
        V ⊆ complexFibrePartitionPositiveTarget 𝔛 P i ∧
        ∃ g : ℂ → ℂ, ContDiffOn ℝ ∞ g V ∧
          g =ᵐ[volume.restrict V]
            (complexFibreFormL2FiniteCoordinates 𝔛 P H f i : ℂ → ℂ)) :
    ∃ s : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤,
      complexFibreFormL2Embedding 𝔛 P H
        ((complexFibreFormEnergySectionEquiv 𝔛 P H).symm s) = f := by
  choose v hv heq using (fun i => exists_contDiffOn_ae_eq_of_local
    (complexFibrePartitionPositiveTarget 𝔛 P i).isOpen (hloc i))
  exact complexFibreFormL2_exists_smooth_of_smooth_coordinates 𝔛 P H
    f v hv (fun i => (heq i).symm)

end ArithCoh.Archimedean.AtlasPort.HodgeStar