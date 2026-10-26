import RequestProject.Faltings.OriginalInsertionFirstMixedImage
import RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
import RequestProject.Faltings.ActualArithmeticChiCochainHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! SOURCE-ONLY literal first-row Haar application. The accepted original
first split and middle-J-compatible coordinates are reused unchanged. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor
open scoped TensorProduct BigOperators Classical
local macro "firstVolumeData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionFirstMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "firstVolumeMiddle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "firstVolumeCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "firstVolumeDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private abbrev originalFirstVolumeLattice :=
  (firstVolumeCoordinates% originalHRMixedLattice) C N hN 0

private instance originalFirstVolumeLattice_discrete :
    DiscreteTopology (originalFirstVolumeLattice C N hN) :=
  (firstVolumeDensity% originalHRMixedLattice_isDiscrete) C N hN 0
private instance originalFirstVolumeLattice_isZLattice :
    IsZLattice ℝ (E := originalHRMixedSpace C N 0) (originalFirstVolumeLattice C N hN) :=
  (firstVolumeDensity% originalHRMixedLattice_isZLattice) C N hN 0

private theorem originalFirstVolumeConcat_volumePreserving :
    MeasurePreserving ((firstVolumeData% originalFirstMixedConcat) C E N hN) := by
  let e : (Fin (originalHRRank C (twistDown E.ι N) 0) ⊕
      Fin ((firstVolumeMiddle% originalMiddleJrank) C E N)) ≃ Fin (originalHRRank C N 0) :=
    finSumFinEquiv.trans (finCongr ((firstVolumeData% originalFirst_rank) C E N hN))
  let X := fun _ : Fin (originalHRRank C N 0) => mixedEmbedding.mixedSpace K
  have hp := (volume_measurePreserving_piCongrLeft X e).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun j => X (e j)))
  have hfun : (MeasurableEquiv.piCongrLeft X e) ∘
      (MeasurableEquiv.sumPiEquivProdPi (fun j => X (e j))).symm =
      ⇑((firstVolumeData% originalFirstMixedConcat) C E N hN) := by
    funext x i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    change Sum.rec x.1 x.2 j = Sum.elim x.1 x.2 (e.symm (e j))
    rw [e.symm_apply_apply]
    cases j <;> rfl
  rw [hfun] at hp
  exact hp

private theorem originalFirstVolumeConcat_bijective :
    Function.Bijective ((firstVolumeData% originalFirstMixedConcat) C E N hN) := by
  let e : (Fin (originalHRRank C (twistDown E.ι N) 0) ⊕
      Fin ((firstVolumeMiddle% originalMiddleJrank) C E N)) ≃ Fin (originalHRRank C N 0) :=
    finSumFinEquiv.trans (finCongr ((firstVolumeData% originalFirst_rank) C E N hN))
  let X := fun _ : Fin (originalHRRank C N 0) => mixedEmbedding.mixedSpace K
  have hp := (MeasurableEquiv.piCongrLeft X e).bijective.comp
    (MeasurableEquiv.sumPiEquivProdPi (fun j => X (e j))).symm.bijective
  have hfun : (MeasurableEquiv.piCongrLeft X e) ∘
      (MeasurableEquiv.sumPiEquivProdPi (fun j => X (e j))).symm =
      ⇑((firstVolumeData% originalFirstMixedConcat) C E N hN) := by
    funext x i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    change Sum.rec x.1 x.2 j = Sum.elim x.1 x.2 (e.symm (e j))
    rw [e.symm_apply_apply]
    cases j <;> rfl
  rw [hfun] at hp
  exact hp

/-- Nonvanishing of the SAME generic row-splitting matrix. -/
private theorem originalFirstVolumeMatrix_det_ne_zero :
    ((firstVolumeData% originalFirstMatrix) C E N hN).det ≠ 0 :=
  (originalImageFirstGenericSplit C E N hN).isUnit_det
    ((firstVolumeData% originalFirstProductBasis) C E N hN)
    ((firstVolumeData% originalFirstB0basis) C N hN) |>.ne_zero

private theorem originalFirstVolumeReal_det_ne_zero :
    LinearMap.det (originalHRMixedCoordinateMap C N 0
      ((firstVolumeData% originalFirstMatrix) C E N hN)) ≠ 0 := by
  have hp : 0 < ∏ w : InfinitePlace K,
      (w ((firstVolumeData% originalFirstMatrix) C E N hN).det) ^ w.mult := by
    apply Finset.prod_pos
    intro w _
    exact pow_pos (InfinitePlace.pos_iff.mpr (originalFirstVolumeMatrix_det_ne_zero C E N hN)) _
  rw [← originalFirst_matrix_jacobian C E N hN] at hp
  exact abs_pos.mp hp

/-- The real linear equivalence is forced by the checked actual matrix. -/
private def originalFirstVolumeMatrixEquiv :
    originalHRMixedSpace C N 0 ≃L[ℝ]
      originalHRMixedSpace C N 0 :=
  ((originalHRMixedCoordinateMap C N 0
    ((firstVolumeData% originalFirstMatrix) C E N hN)).equivOfDetNeZero
      (originalFirstVolumeReal_det_ne_zero C E N hN)).toContinuousLinearEquiv

private abbrev originalFirstVolumeJSpace :=
  originalHRMixedSpace C (twistDown E.ι N) 0
private abbrev originalFirstVolumeKSpace :=
  Fin ((firstVolumeMiddle% originalMiddleJrank) C E N) → mixedEmbedding.mixedSpace K
private def originalFirstVolumeJ : Submodule ℤ (originalFirstVolumeJSpace C E N) :=
  LinearMap.range ((firstVolumeData% originalFirstMixedA0) C E N hN)
private def originalFirstVolumeK : Submodule ℤ (originalFirstVolumeKSpace C E N) :=
  LinearMap.range ((firstVolumeData% originalFirstMixedJ) C E N hN)

private instance originalFirstVolumeQ_Haar :
    Measure.IsAddHaarMeasure (volume : Measure (originalHRMixedSpace C N 0)) := by
  exact @Measure.pi.isAddHaarMeasure
    (Fin (originalHRRank C N 0)) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance)
    (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private instance originalFirstVolumeJ_Haar :
    Measure.IsAddHaarMeasure (volume : Measure (originalFirstVolumeJSpace C E N)) := by
  exact @Measure.pi.isAddHaarMeasure
    (Fin (originalHRRank C (twistDown E.ι N) 0)) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance)
    (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private instance originalFirstVolumeK_Haar :
    Measure.IsAddHaarMeasure (volume : Measure (originalFirstVolumeKSpace C E N)) := by
  exact @Measure.pi.isAddHaarMeasure
    (Fin ((firstVolumeMiddle% originalMiddleJrank) C E N)) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance)
    (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private instance originalFirstVolumeJ_Borel :
    BorelSpace (originalFirstVolumeJSpace C E N) := by
  exact @Pi.borelSpace (Fin (originalHRRank C (twistDown E.ι N) 0)) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private instance originalFirstVolumeK_Borel :
    BorelSpace (originalFirstVolumeKSpace C E N) := by
  exact @Pi.borelSpace (Fin (((firstVolumeMiddle% originalMiddleJrank) C E N))) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private instance originalFirstVolumeProd_Borel :
    BorelSpace (originalFirstVolumeJSpace C E N × originalFirstVolumeKSpace C E N) :=
  Prod.borelSpace

private instance originalFirstVolumeProd_Haar :
    Measure.IsAddHaarMeasure
      (volume : Measure (originalFirstVolumeJSpace C E N × originalFirstVolumeKSpace C E N)) :=
  Measure.prod.instIsAddHaarMeasure volume volume

private def originalFirstVolumeConcatEquiv :
    (originalFirstVolumeJSpace C E N × originalFirstVolumeKSpace C E N) ≃L[ℝ]
      originalHRMixedSpace C N 0 :=
  (LinearEquiv.ofBijective ((firstVolumeData% originalFirstMixedConcat) C E N hN)
    (originalFirstVolumeConcat_bijective C E N hN)).toContinuousLinearEquiv

private def originalFirstVolumeSplitEquiv :=
  (originalFirstVolumeConcatEquiv C E N hN).trans (originalFirstVolumeMatrixEquiv C E N hN)

private theorem originalFirstVolume_comap :
    ZLattice.comap ℝ (originalFirstVolumeLattice C N hN)
      (originalFirstVolumeSplitEquiv C E N hN).toLinearMap =
        (originalFirstVolumeJ C E N hN).prod (originalFirstVolumeK C E N hN) := by
  ext x
  change (firstVolumeData% originalFirstMixedSplit) C E N hN x ∈
      Set.range ((firstVolumeData% originalFirstMixedB0) C N hN) ↔ _
  rw [originalFirst_mixed_lattice_image C E N hN]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have he : y = x := (originalFirstVolumeSplitEquiv C E N hN).injective hxy
    simpa only [he] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

private instance originalFirstVolumeProd_discrete :
    DiscreteTopology ((originalFirstVolumeJ C E N hN).prod (originalFirstVolumeK C E N hN)) := by
  rw [← originalFirstVolume_comap C E N hN]
  infer_instance

private instance originalFirstVolumeProd_isZLattice :
    IsZLattice ℝ (E := originalFirstVolumeJSpace C E N × originalFirstVolumeKSpace C E N)
      ((originalFirstVolumeJ C E N hN).prod (originalFirstVolumeK C E N hN)) := by
  constructor
  have hs := IsZLattice.span_top (K := ℝ)
    (L := ZLattice.comap ℝ (originalFirstVolumeLattice C N hN)
      (originalFirstVolumeSplitEquiv C E N hN).toLinearMap)
  rwa [originalFirstVolume_comap C E N hN] at hs

private theorem originalFirstVolumeSplit_measurePreserving :
    MeasurePreserving (originalFirstVolumeSplitEquiv C E N hN)
      (ENNReal.ofReal |LinearMap.det (originalHRMixedCoordinateMap C N 0
        ((firstVolumeData% originalFirstMatrix) C E N hN))| • volume) volume := by
  let f := originalHRMixedCoordinateMap C N 0
    ((firstVolumeData% originalFirstMatrix) C E N hN)
  have hf : LinearMap.det f ≠ 0 := originalFirstVolumeReal_det_ne_zero C E N hN
  have hm : MeasurePreserving (originalFirstVolumeMatrixEquiv C E N hN)
      (ENNReal.ofReal |LinearMap.det f| • volume) volume := by
    refine ⟨(originalFirstVolumeMatrixEquiv C E N hN).continuous.measurable, ?_⟩
    change Measure.map f (ENNReal.ofReal |LinearMap.det f| • volume) = volume
    rw [Measure.map_smul, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hf,
      smul_smul, abs_inv, ← ENNReal.ofReal_mul (abs_nonneg _),
      mul_inv_cancel₀ (abs_ne_zero.mpr hf), ENNReal.ofReal_one, one_smul]
  have hc : MeasurePreserving (originalFirstVolumeConcatEquiv C E N hN) :=
    originalFirstVolumeConcat_volumePreserving C E N hN
  have hc' : MeasurePreserving (originalFirstVolumeConcatEquiv C E N hN)
      (ENNReal.ofReal |LinearMap.det f| • volume)
      (ENNReal.ofReal |LinearMap.det f| • volume) := by
    refine ⟨hc.measurable, ?_⟩
    rw [Measure.map_smul, hc.map_eq]
  exact hm.comp hc'

/-- Actual quotient volume under the very same checked row matrix. -/
private theorem originalFirstVolume_covolume_prod :
    ZLattice.covolume (E := originalHRMixedSpace C N 0)
      (originalFirstVolumeLattice C N hN) volume =
      |LinearMap.det (originalHRMixedCoordinateMap C N 0
        ((firstVolumeData% originalFirstMatrix) C E N hN))| *
      ZLattice.covolume (E := originalFirstVolumeJSpace C E N × originalFirstVolumeKSpace C E N)
        ((originalFirstVolumeJ C E N hN).prod (originalFirstVolumeK C E N hN)) volume := by
  letI : Measure.IsAddHaarMeasure
      (ENNReal.ofReal |LinearMap.det (originalHRMixedCoordinateMap C N 0
        ((firstVolumeData% originalFirstMatrix) C E N hN))| •
          (volume : Measure (originalFirstVolumeJSpace C E N × originalFirstVolumeKSpace C E N))) :=
    Measure.IsAddHaarMeasure.smul volume
      (ENNReal.ofReal_ne_zero_iff.mpr
        (abs_pos.mpr (originalFirstVolumeReal_det_ne_zero C E N hN)))
      ENNReal.ofReal_ne_top
  have hc := ZLattice.covolume_comap (originalFirstVolumeLattice C N hN) volume
    (ENNReal.ofReal |LinearMap.det (originalHRMixedCoordinateMap C N 0
      ((firstVolumeData% originalFirstMatrix) C E N hN))| • volume)
    (originalFirstVolumeSplit_measurePreserving C E N hN)
  rw [originalFirstVolume_comap] at hc
  rw [ActualRR.actualHaarCovolume_smul _ _ _
    (abs_pos.mpr (originalFirstVolumeReal_det_ne_zero C E N hN))] at hc
  exact hc.symm

private instance originalFirstVolumeJ_discrete : DiscreteTopology (originalFirstVolumeJ C E N hN) := by
  let f : originalFirstVolumeJ C E N hN →
      (originalFirstVolumeJ C E N hN).prod (originalFirstVolumeK C E N hN) :=
    fun x => ⟨(x.val, 0), ⟨x.2, (originalFirstVolumeK C E N hN).zero_mem⟩⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  · intro x y h
    exact Subtype.ext (congrArg (fun z => z.val.1) h)

private instance originalFirstVolumeK_discrete : DiscreteTopology (originalFirstVolumeK C E N hN) := by
  let f : originalFirstVolumeK C E N hN →
      (originalFirstVolumeJ C E N hN).prod (originalFirstVolumeK C E N hN) :=
    fun x => ⟨(0, x.val), ⟨(originalFirstVolumeJ C E N hN).zero_mem, x.2⟩⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · exact (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  · intro x y h
    exact Subtype.ext (congrArg (fun z => z.val.2) h)

private instance originalFirstVolumeJ_isZLattice :
    IsZLattice ℝ (E := originalFirstVolumeJSpace C E N) (originalFirstVolumeJ C E N hN) where
  span_top := by
    have h := congrArg (Submodule.map (LinearMap.fst ℝ
      (originalFirstVolumeJSpace C E N) (originalFirstVolumeKSpace C E N)))
      (IsZLattice.span_top (K := ℝ) (L := (originalFirstVolumeJ C E N hN).prod (originalFirstVolumeK C E N hN)))
    have hi : (LinearMap.fst ℝ (originalFirstVolumeJSpace C E N) (originalFirstVolumeKSpace C E N)) ''
        (SetLike.coe ((originalFirstVolumeJ C E N hN).prod (originalFirstVolumeK C E N hN))) =
        (SetLike.coe (originalFirstVolumeJ C E N hN)) := by
      ext x
      constructor
      · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩; exact ha
      · intro hx; exact ⟨(x,0), ⟨hx, (originalFirstVolumeK C E N hN).zero_mem⟩, rfl⟩
    have hr : LinearMap.range (LinearMap.fst ℝ (originalFirstVolumeJSpace C E N) (originalFirstVolumeKSpace C E N)) = ⊤ :=
      LinearMap.range_eq_top.mpr (LinearMap.fst_surjective
        (R := ℝ) (M := originalFirstVolumeJSpace C E N) (M₂ := originalFirstVolumeKSpace C E N))
    simpa only [Submodule.map_span, hi, Submodule.map_top, hr] using h

private instance originalFirstVolumeK_isZLattice :
    IsZLattice ℝ (E := originalFirstVolumeKSpace C E N) (originalFirstVolumeK C E N hN) where
  span_top := by
    have h := congrArg (Submodule.map (LinearMap.snd ℝ
      (originalFirstVolumeJSpace C E N) (originalFirstVolumeKSpace C E N)))
      (IsZLattice.span_top (K := ℝ) (L := (originalFirstVolumeJ C E N hN).prod (originalFirstVolumeK C E N hN)))
    have hi : (LinearMap.snd ℝ (originalFirstVolumeJSpace C E N) (originalFirstVolumeKSpace C E N)) ''
        (SetLike.coe ((originalFirstVolumeJ C E N hN).prod (originalFirstVolumeK C E N hN))) =
        (SetLike.coe (originalFirstVolumeK C E N hN)) := by
      ext x
      constructor
      · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩; exact hb
      · intro hx; exact ⟨(0,x), ⟨(originalFirstVolumeJ C E N hN).zero_mem, hx⟩, rfl⟩
    have hr : LinearMap.range (LinearMap.snd ℝ (originalFirstVolumeJSpace C E N) (originalFirstVolumeKSpace C E N)) = ⊤ :=
      LinearMap.range_eq_top.mpr (LinearMap.snd_surjective
        (R := ℝ) (M := originalFirstVolumeJSpace C E N) (M₂ := originalFirstVolumeKSpace C E N))
    simpa only [Submodule.map_span, hi, Submodule.map_top, hr] using h

/- This is only the already-checked product-domain volume theorem; no cochain
map, determinant contraction or integral lambda construction is used. -/
local macro "originalVolumeProduct%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.ActualArithmeticChiCochainHaar
    `ArithCoh.Faltings.ActualRR.cochain_covolume_prod)

/-- The literal first row volume, in the original H0 frames and retained middle J frame. -/
theorem originalFirstHaarVolume :
    ZLattice.covolume (E := originalHRMixedSpace C N 0)
      (originalFirstVolumeLattice C N hN) volume =
      (∏ w : InfinitePlace K,
        (w ((firstVolumeData% originalFirstMatrix) C E N hN).det) ^ w.mult) *
      ZLattice.covolume (E := originalFirstVolumeJSpace C E N) (originalFirstVolumeJ C E N hN) volume *
      ZLattice.covolume (E := originalFirstVolumeKSpace C E N) (originalFirstVolumeK C E N hN) volume := by
  have hp : ZLattice.covolume (E := originalFirstVolumeJSpace C E N × originalFirstVolumeKSpace C E N)
      ((originalFirstVolumeJ C E N hN).prod (originalFirstVolumeK C E N hN)) volume =
      ZLattice.covolume (originalFirstVolumeJ C E N hN) volume * ZLattice.covolume (originalFirstVolumeK C E N hN) volume := by
    change ZLattice.covolume ((originalFirstVolumeJ C E N hN).prod (originalFirstVolumeK C E N hN))
      ((volume : Measure (originalFirstVolumeJSpace C E N)).prod (volume : Measure (originalFirstVolumeKSpace C E N))) = _
    exact (originalVolumeProduct%) (originalFirstVolumeJ C E N hN) (originalFirstVolumeK C E N hN) volume volume
  rw [originalFirstVolume_covolume_prod C E N hN, hp,
    originalFirst_matrix_jacobian C E N hN]
  ring

#print axioms originalFirstHaarVolume
end ArithCoh.Faltings.RiemannRochConstruction
