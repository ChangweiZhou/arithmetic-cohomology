import RequestProject.Faltings.OriginalInsertionLastMixedImage
import RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
import RequestProject.Faltings.ActualArithmeticChiCochainHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! SOURCE-ONLY literal last-row Haar application. The accepted original
last split and middle-Kfree-compatible coordinates are retained literally.
The required last-row imports are still uncompiled; no acceptance is claimed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor
open scoped TensorProduct BigOperators Classical
local macro "lastVolumeData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionLastMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "lastVolumeMiddle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "lastVolumeCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "lastVolumeDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private abbrev originalLastVolumeLattice :=
  LinearMap.range ((lastVolumeData% originalLastMixedAf) C E N hN)

private theorem originalLastVolumeLattice_eq : originalLastVolumeLattice C E N hN =
    (lastVolumeCoordinates% originalHRMixedLattice) C (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN) 1 := by
  ext x
  exact Set.ext_iff.mp (originalLastMixedAf_range C E N hN) x

private instance originalLastVolumeLattice_discrete :
    DiscreteTopology (originalLastVolumeLattice C E N hN) := by
  rw [originalLastVolumeLattice_eq C E N hN]
  exact (lastVolumeDensity% originalHRMixedLattice_isDiscrete) C (twistDown E.ι N)
    (locallyRankOne_twistDown E.ι N E.cartier hN) 1

private instance originalLastVolumeLattice_isZLattice :
    IsZLattice ℝ (E := originalHRMixedSpace C (twistDown E.ι N) 1)
      (originalLastVolumeLattice C E N hN) := by
  constructor
  letI := (lastVolumeDensity% originalHRMixedLattice_isDiscrete) C (twistDown E.ι N)
    (locallyRankOne_twistDown E.ι N E.cartier hN) 1
  letI := (lastVolumeDensity% originalHRMixedLattice_isZLattice) C (twistDown E.ι N)
    (locallyRankOne_twistDown E.ι N E.cartier hN) 1
  have hs := IsZLattice.span_top (K := ℝ)
    (L := (lastVolumeCoordinates% originalHRMixedLattice) C (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN) 1)
  simpa only [originalLastVolumeLattice_eq C E N hN] using hs

private theorem originalLastVolumeConcat_volumePreserving :
    MeasurePreserving ((lastVolumeData% originalLastMixedConcat) C E N hN) := by
  let e : (Fin (((lastVolumeMiddle% originalMiddleKrank) C E N)) ⊕
      Fin (originalHRRank C N 1)) ≃ Fin (originalHRRank C (twistDown E.ι N) 1) :=
    finSumFinEquiv.trans (finCongr ((lastVolumeData% originalLast_rank) C E N hN))
  let X := fun _ : Fin (originalHRRank C (twistDown E.ι N) 1) => mixedEmbedding.mixedSpace K
  have hp := (volume_measurePreserving_piCongrLeft X e).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun j => X (e j)))
  have hfun : (MeasurableEquiv.piCongrLeft X e) ∘
      (MeasurableEquiv.sumPiEquivProdPi (fun j => X (e j))).symm =
      ⇑((lastVolumeData% originalLastMixedConcat) C E N hN) := by
    funext x i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    change Sum.rec x.1 x.2 j = Sum.elim x.1 x.2 (e.symm (e j))
    rw [e.symm_apply_apply]
    cases j <;> rfl
  rw [hfun] at hp
  exact hp

private theorem originalLastVolumeConcat_bijective :
    Function.Bijective ((lastVolumeData% originalLastMixedConcat) C E N hN) := by
  let e : (Fin (((lastVolumeMiddle% originalMiddleKrank) C E N)) ⊕
      Fin (originalHRRank C N 1)) ≃ Fin (originalHRRank C (twistDown E.ι N) 1) :=
    finSumFinEquiv.trans (finCongr ((lastVolumeData% originalLast_rank) C E N hN))
  let X := fun _ : Fin (originalHRRank C (twistDown E.ι N) 1) => mixedEmbedding.mixedSpace K
  have hp := (MeasurableEquiv.piCongrLeft X e).bijective.comp
    (MeasurableEquiv.sumPiEquivProdPi (fun j => X (e j))).symm.bijective
  have hfun : (MeasurableEquiv.piCongrLeft X e) ∘
      (MeasurableEquiv.sumPiEquivProdPi (fun j => X (e j))).symm =
      ⇑((lastVolumeData% originalLastMixedConcat) C E N hN) := by
    funext x i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    change Sum.rec x.1 x.2 j = Sum.elim x.1 x.2 (e.symm (e j))
    rw [e.symm_apply_apply]
    cases j <;> rfl
  rw [hfun] at hp
  exact hp

/-- Nonvanishing of the SAME generic row-splitting matrix. -/
private theorem originalLastVolumeMatrix_det_ne_zero :
    ((lastVolumeData% originalLastMatrix) C E N hN).det ≠ 0 :=
  (originalLastGenericSplit C E N hN).isUnit_det
    ((lastVolumeData% originalLastProductBasis) C E N hN)
    ((lastVolumeData% originalLastAfbasis) C E N hN) |>.ne_zero

private theorem originalLastVolumeReal_det_ne_zero :
    LinearMap.det (originalHRMixedCoordinateMap C (twistDown E.ι N) 1
      ((lastVolumeData% originalLastMatrix) C E N hN)) ≠ 0 := by
  have hp : 0 < ∏ w : InfinitePlace K,
      (w ((lastVolumeData% originalLastMatrix) C E N hN).det) ^ w.mult := by
    apply Finset.prod_pos
    intro w _
    exact pow_pos (InfinitePlace.pos_iff.mpr (originalLastVolumeMatrix_det_ne_zero C E N hN)) _
  rw [← originalLast_matrix_jacobian C E N hN] at hp
  exact abs_pos.mp hp

/-- The real linear equivalence is forced by the checked actual matrix. -/
private def originalLastVolumeMatrixEquiv :
    originalHRMixedSpace C (twistDown E.ι N) 1 ≃L[ℝ]
      originalHRMixedSpace C (twistDown E.ι N) 1 :=
  ((originalHRMixedCoordinateMap C (twistDown E.ι N) 1
    ((lastVolumeData% originalLastMatrix) C E N hN)).equivOfDetNeZero
      (originalLastVolumeReal_det_ne_zero C E N hN)).toContinuousLinearEquiv

private abbrev originalLastVolumeJSpace :=
  (Fin ((lastVolumeMiddle% originalMiddleKrank) C E N) → mixedEmbedding.mixedSpace K)
private abbrev originalLastVolumeKSpace :=
  Fin (originalHRRank C N 1) → mixedEmbedding.mixedSpace K
private def originalLastVolumeJ : Submodule ℤ (originalLastVolumeJSpace C E N) :=
  LinearMap.range ((lastVolumeData% originalLastMixedS) C E N hN)
private def originalLastVolumeK : Submodule ℤ (originalLastVolumeKSpace C N) :=
  LinearMap.range ((lastVolumeData% originalLastMixedBf) C N hN)

private instance originalLastVolumeQ_Haar :
    Measure.IsAddHaarMeasure (volume : Measure (originalHRMixedSpace C (twistDown E.ι N) 1)) := by
  exact @Measure.pi.isAddHaarMeasure
    (Fin (originalHRRank C (twistDown E.ι N) 1)) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance)
    (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private instance originalLastVolumeJ_Haar :
    Measure.IsAddHaarMeasure (volume : Measure (originalLastVolumeJSpace C E N)) := by
  exact @Measure.pi.isAddHaarMeasure
    (Fin (((lastVolumeMiddle% originalMiddleKrank) C E N))) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance)
    (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private instance originalLastVolumeK_Haar :
    Measure.IsAddHaarMeasure (volume : Measure (originalLastVolumeKSpace C N)) := by
  exact @Measure.pi.isAddHaarMeasure
    (Fin (originalHRRank C N 1)) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance)
    (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private instance originalLastVolumeJ_Borel :
    BorelSpace (originalLastVolumeJSpace C E N) := by
  exact @Pi.borelSpace (Fin (((lastVolumeMiddle% originalMiddleKrank) C E N))) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private instance originalLastVolumeK_Borel :
    BorelSpace (originalLastVolumeKSpace C N) := by
  exact @Pi.borelSpace (Fin (originalHRRank C N 1)) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private instance originalLastVolumeProd_Borel :
    BorelSpace (originalLastVolumeJSpace C E N × originalLastVolumeKSpace C N) :=
  Prod.borelSpace

private instance originalLastVolumeProd_Haar :
    Measure.IsAddHaarMeasure
      (volume : Measure (originalLastVolumeJSpace C E N × originalLastVolumeKSpace C N)) :=
  Measure.prod.instIsAddHaarMeasure volume volume

private def originalLastVolumeConcatEquiv :
    (originalLastVolumeJSpace C E N × originalLastVolumeKSpace C N) ≃L[ℝ]
      originalHRMixedSpace C (twistDown E.ι N) 1 :=
  (LinearEquiv.ofBijective ((lastVolumeData% originalLastMixedConcat) C E N hN)
    (originalLastVolumeConcat_bijective C E N hN)).toContinuousLinearEquiv

private def originalLastVolumeSplitEquiv :=
  (originalLastVolumeConcatEquiv C E N hN).trans (originalLastVolumeMatrixEquiv C E N hN)

private theorem originalLastVolume_comap :
    ZLattice.comap ℝ (originalLastVolumeLattice C E N hN)
      (originalLastVolumeSplitEquiv C E N hN).toLinearMap =
        (originalLastVolumeJ C E N hN).prod (originalLastVolumeK C N hN) := by
  ext x
  change (lastVolumeData% originalLastMixedSplit) C E N hN x ∈
      Set.range ((lastVolumeData% originalLastMixedAf) C E N hN) ↔ _
  rw [originalLast_mixed_lattice_image C E N hN]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have he : y = x := (originalLastVolumeSplitEquiv C E N hN).injective hxy
    simpa only [he] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

private instance originalLastVolumeProd_discrete :
    DiscreteTopology ((originalLastVolumeJ C E N hN).prod (originalLastVolumeK C N hN)) := by
  rw [← originalLastVolume_comap C E N hN]
  infer_instance

private instance originalLastVolumeProd_isZLattice :
    IsZLattice ℝ (E := originalLastVolumeJSpace C E N × originalLastVolumeKSpace C N)
      ((originalLastVolumeJ C E N hN).prod (originalLastVolumeK C N hN)) := by
  constructor
  have hs := IsZLattice.span_top (K := ℝ)
    (L := ZLattice.comap ℝ (originalLastVolumeLattice C E N hN)
      (originalLastVolumeSplitEquiv C E N hN).toLinearMap)
  rwa [originalLastVolume_comap C E N hN] at hs

private theorem originalLastVolumeSplit_measurePreserving :
    MeasurePreserving (originalLastVolumeSplitEquiv C E N hN)
      (ENNReal.ofReal |LinearMap.det (originalHRMixedCoordinateMap C (twistDown E.ι N) 1
        ((lastVolumeData% originalLastMatrix) C E N hN))| • volume) volume := by
  let f := originalHRMixedCoordinateMap C (twistDown E.ι N) 1
    ((lastVolumeData% originalLastMatrix) C E N hN)
  have hf : LinearMap.det f ≠ 0 := originalLastVolumeReal_det_ne_zero C E N hN
  have hm : MeasurePreserving (originalLastVolumeMatrixEquiv C E N hN)
      (ENNReal.ofReal |LinearMap.det f| • volume) volume := by
    refine ⟨(originalLastVolumeMatrixEquiv C E N hN).continuous.measurable, ?_⟩
    change Measure.map f (ENNReal.ofReal |LinearMap.det f| • volume) = volume
    rw [Measure.map_smul, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hf,
      smul_smul, abs_inv, ← ENNReal.ofReal_mul (abs_nonneg _),
      mul_inv_cancel₀ (abs_ne_zero.mpr hf), ENNReal.ofReal_one, one_smul]
  have hc : MeasurePreserving (originalLastVolumeConcatEquiv C E N hN) :=
    originalLastVolumeConcat_volumePreserving C E N hN
  have hc' : MeasurePreserving (originalLastVolumeConcatEquiv C E N hN)
      (ENNReal.ofReal |LinearMap.det f| • volume)
      (ENNReal.ofReal |LinearMap.det f| • volume) := by
    refine ⟨hc.measurable, ?_⟩
    rw [Measure.map_smul, hc.map_eq]
  exact hm.comp hc'

/-- Actual quotient volume under the very same checked row matrix. -/
private theorem originalLastVolume_covolume_prod :
    ZLattice.covolume (E := originalHRMixedSpace C (twistDown E.ι N) 1)
      (originalLastVolumeLattice C E N hN) volume =
      |LinearMap.det (originalHRMixedCoordinateMap C (twistDown E.ι N) 1
        ((lastVolumeData% originalLastMatrix) C E N hN))| *
      ZLattice.covolume (E := originalLastVolumeJSpace C E N × originalLastVolumeKSpace C N)
        ((originalLastVolumeJ C E N hN).prod (originalLastVolumeK C N hN)) volume := by
  letI : Measure.IsAddHaarMeasure
      (ENNReal.ofReal |LinearMap.det (originalHRMixedCoordinateMap C (twistDown E.ι N) 1
        ((lastVolumeData% originalLastMatrix) C E N hN))| •
          (volume : Measure (originalLastVolumeJSpace C E N × originalLastVolumeKSpace C N))) :=
    Measure.IsAddHaarMeasure.smul volume
      (ENNReal.ofReal_ne_zero_iff.mpr
        (abs_pos.mpr (originalLastVolumeReal_det_ne_zero C E N hN)))
      ENNReal.ofReal_ne_top
  have hc := ZLattice.covolume_comap (originalLastVolumeLattice C E N hN) volume
    (ENNReal.ofReal |LinearMap.det (originalHRMixedCoordinateMap C (twistDown E.ι N) 1
      ((lastVolumeData% originalLastMatrix) C E N hN))| • volume)
    (originalLastVolumeSplit_measurePreserving C E N hN)
  rw [originalLastVolume_comap] at hc
  rw [ActualRR.actualHaarCovolume_smul _ _ _
    (abs_pos.mpr (originalLastVolumeReal_det_ne_zero C E N hN))] at hc
  exact hc.symm

private instance originalLastVolumeJ_discrete : DiscreteTopology (originalLastVolumeJ C E N hN) := by
  let f : originalLastVolumeJ C E N hN →
      (originalLastVolumeJ C E N hN).prod (originalLastVolumeK C N hN) :=
    fun x => ⟨(x.val, 0), ⟨x.2, (originalLastVolumeK C N hN).zero_mem⟩⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  · intro x y h
    exact Subtype.ext (congrArg (fun z => z.val.1) h)

private theorem originalLastVolumeK_eq : originalLastVolumeK C N hN =
    (lastVolumeCoordinates% originalHRMixedLattice) C N hN 1 := by
  ext x
  exact Set.ext_iff.mp (originalLastMixedBf_range C N hN) x

private instance originalLastVolumeK_discrete :
    DiscreteTopology (originalLastVolumeK C N hN) := by
  rw [originalLastVolumeK_eq C N hN]
  exact (lastVolumeDensity% originalHRMixedLattice_isDiscrete) C N hN 1

private instance originalLastVolumeJ_isZLattice :
    IsZLattice ℝ (E := originalLastVolumeJSpace C E N) (originalLastVolumeJ C E N hN) where
  span_top := by
    have h := congrArg (Submodule.map (LinearMap.fst ℝ
      (originalLastVolumeJSpace C E N) (originalLastVolumeKSpace C N)))
      (IsZLattice.span_top (K := ℝ) (L := (originalLastVolumeJ C E N hN).prod (originalLastVolumeK C N hN)))
    have hi : (LinearMap.fst ℝ (originalLastVolumeJSpace C E N) (originalLastVolumeKSpace C N)) ''
        (SetLike.coe ((originalLastVolumeJ C E N hN).prod (originalLastVolumeK C N hN))) =
        (SetLike.coe (originalLastVolumeJ C E N hN)) := by
      ext x
      constructor
      · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩; exact ha
      · intro hx; exact ⟨(x,0), ⟨hx, (originalLastVolumeK C N hN).zero_mem⟩, rfl⟩
    have hr : LinearMap.range (LinearMap.fst ℝ (originalLastVolumeJSpace C E N) (originalLastVolumeKSpace C N)) = ⊤ :=
      LinearMap.range_eq_top.mpr (LinearMap.fst_surjective
        (R := ℝ) (M := originalLastVolumeJSpace C E N) (M₂ := originalLastVolumeKSpace C N))
    simpa only [Submodule.map_span, hi, Submodule.map_top, hr] using h

private instance originalLastVolumeK_isZLattice :
    IsZLattice ℝ (E := originalLastVolumeKSpace C N) (originalLastVolumeK C N hN) := by
  constructor
  letI := (lastVolumeDensity% originalHRMixedLattice_isDiscrete) C N hN 1
  letI := (lastVolumeDensity% originalHRMixedLattice_isZLattice) C N hN 1
  have hs := IsZLattice.span_top (K := ℝ)
    (L := (lastVolumeCoordinates% originalHRMixedLattice) C N hN 1)
  simpa only [originalLastVolumeK_eq C N hN] using hs

/- This is only the already-checked product-domain volume theorem; no cochain
map, determinant contraction or integral lambda construction is used. -/
local macro "originalVolumeProduct%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.ActualArithmeticChiCochainHaar
    `ArithCoh.Faltings.ActualRR.cochain_covolume_prod)

/-- The literal last row volume, in the original H1 frames and retained middle Kfree frame. -/
theorem originalLastHaarVolume :
    ZLattice.covolume (E := originalHRMixedSpace C (twistDown E.ι N) 1)
      (originalLastVolumeLattice C E N hN) volume =
      (∏ w : InfinitePlace K,
        (w ((lastVolumeData% originalLastMatrix) C E N hN).det) ^ w.mult) *
      ZLattice.covolume (E := originalLastVolumeJSpace C E N) (originalLastVolumeJ C E N hN) volume *
      ZLattice.covolume (E := originalLastVolumeKSpace C N) (originalLastVolumeK C N hN) volume := by
  have hp : ZLattice.covolume (E := originalLastVolumeJSpace C E N × originalLastVolumeKSpace C N)
      ((originalLastVolumeJ C E N hN).prod (originalLastVolumeK C N hN)) volume =
      ZLattice.covolume (originalLastVolumeJ C E N hN) volume * ZLattice.covolume (originalLastVolumeK C N hN) volume := by
    change ZLattice.covolume ((originalLastVolumeJ C E N hN).prod (originalLastVolumeK C N hN))
      ((volume : Measure (originalLastVolumeJSpace C E N)).prod (volume : Measure (originalLastVolumeKSpace C N))) = _
    exact (originalVolumeProduct%) (originalLastVolumeJ C E N hN) (originalLastVolumeK C N hN) volume volume
  rw [originalLastVolume_covolume_prod C E N hN, hp,
    originalLast_matrix_jacobian C E N hN]
  ring

#print axioms originalLastHaarVolume
end ArithCoh.Faltings.RiemannRochConstruction
