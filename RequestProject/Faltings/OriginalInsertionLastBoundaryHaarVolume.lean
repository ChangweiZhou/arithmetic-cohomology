import RequestProject.Faltings.OriginalInsertionLastHaarVolume
import RequestProject.Faltings.OriginalInsertionMiddleHaarVolume
import RequestProject.Faltings.ActualArithmeticChiBoundaryIndex

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! SOURCE-ONLY actual V/S covolume comparison in the SAME middle coordinates.
The canonical mixed sup norm is unchanged. Integer basis determinants are used
only to compare two lattices against one common Haar fundamental domain. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor
open scoped TensorProduct BigOperators nonZeroDivisors Classical
local macro "lastBoundaryVolume%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionLastHaarVolume
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "lastBoundaryImage%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionLastMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "lastBoundaryMiddle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleHaarVolume
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "lastBoundaryActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "lastBoundaryDiagnostic%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private abbrev originalLastBoundarySpace :=
  Fin ((lastBoundaryDiagnostic% originalMiddleKrank) C E N) → mixedEmbedding.mixedSpace K
private abbrev originalLastBoundaryLattice :=
  (lastBoundaryMiddle% originalMiddleVolumeK) C E N hN
private abbrev originalLastSaturationLattice :=
  (lastBoundaryVolume% originalLastVolumeJ) C E N hN
private def originalLastSaturationMap :
    ActualRR.saturatedBoundaries (originalLastFreeConnecting C E N hN) →ₗ[ℤ]
      originalLastBoundarySpace C E N := by
  letI := (lastBoundaryActual% actualMiddleQ_finite) C E N hN
  letI := (lastBoundaryActual% actualMiddleQ_projective) C E N hN
  exact (lastBoundaryImage% originalLastMixedS) C E N hN

private theorem originalLastSaturationMap_injective :
    Function.Injective (originalLastSaturationMap C E N hN) := by
  letI := (lastBoundaryActual% actualMiddleQ_finite) C E N hN
  letI := (lastBoundaryActual% actualMiddleQ_projective) C E N hN
  letI : Module.IsTorsionFree (𝓞 K) (originalLastAf C E N) :=
    (Submodule.isTorsionFree_iff_torsion_eq_bot).mpr Submodule.QuotientTorsion.torsion_eq_bot
  let q := originalLastFreeConnecting C E N hN
  let S := ActualRR.saturatedBoundaries q
  let addS : AddCommGroup S := inferInstance
  letI : AddZeroClass S := addS.toAddZeroClass
  let b := (lastBoundaryImage% originalLastSbasis) C E N hN
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  have hg : (1 : K) ⊗ₜ[𝓞 K] x = 0 := by
    apply b.repr.injective
    have hz : b.repr (0 : K ⊗[𝓞 K] S) = 0 := b.repr.map_zero
    rw [hz]
    ext i
    change b.repr ((1 : K) ⊗ₜ[𝓞 K] x) i = 0
    apply mixedEmbedding_injective K
    change originalLastSaturationMap C E N hN x = 0 at hx
    calc
      _ = (originalLastSaturationMap C E N hN x) i := rfl
      _ = 0 := congrFun hx i
      _ = mixedEmbedding K 0 := (mixedEmbedding K).map_zero.symm
  have ht : x ∈ Submodule.torsion (𝓞 K) S := by
    have heq : (TensorProduct.mk (𝓞 K) K S 1) x =
        (TensorProduct.mk (𝓞 K) K S 1) 0 :=
      hg.trans (TensorProduct.tmul_zero (R := 𝓞 K) S (1 : K)).symm
    obtain ⟨r, hr⟩ := (IsLocalizedModule.eq_iff_exists (𝓞 K)⁰
      (TensorProduct.mk (𝓞 K) K S 1) (x₁ := x) (x₂ := 0)).mp heq
    exact (Submodule.mem_torsion_iff x).mpr ⟨r, hr.trans (smul_zero r)⟩
  have hz : Submodule.torsion (𝓞 K) S = ⊥ :=
    (Submodule.isTorsionFree_iff_torsion_eq_bot).mp inferInstance
  rwa [hz] at ht

private theorem originalLastBoundary_embedded :
    ActualRR.embeddedBoundaries (originalLastFreeConnecting C E N hN)
      (originalLastSaturationMap C E N hN) = originalLastBoundaryLattice C E N hN := by
  letI := (lastBoundaryActual% actualMiddleQ_finite) C E N hN
  letI := (lastBoundaryActual% actualMiddleQ_projective) C E N hN
  let e := originalLastKfreeRangeEquiv C E N hN
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    let v : LinearMap.range (originalLastFreeConnecting C E N hN) := ⟨y.val, hy⟩
    refine ⟨e.symm v, ?_⟩
    rw [← originalLastMixedS_eq_middle C E N hN (e.symm v)]
    change (lastBoundaryImage% originalLastMixedS) C E N hN
      (ActualRR.actualBoundaryInclusion (originalLastFreeConnecting C E N hN) (e (e.symm v))) = _
    rw [e.apply_symm_apply]
    rfl
  · rintro ⟨k, rfl⟩
    refine ⟨ActualRR.actualBoundaryInclusion (originalLastFreeConnecting C E N hN) (e k),
      (e k).2, ?_⟩
    exact originalLastMixedS_eq_middle C E N hN k

private theorem originalLastBoundary_le : originalLastBoundaryLattice C E N hN ≤
    originalLastSaturationLattice C E N hN := by
  rw [← originalLastBoundary_embedded]
  exact ActualRR.embeddedBoundaries_le _ _

private theorem originalLastBoundary_index :
    (originalLastBoundaryLattice C E N hN).toAddSubgroup.relIndex
      (originalLastSaturationLattice C E N hN).toAddSubgroup =
        Nat.card (ActualRR.integralH1Torsion (originalLastFreeConnecting C E N hN)) := by
  rw [← originalLastBoundary_embedded]
  exact ActualRR.embeddedBoundary_relIndex _ _ (originalLastSaturationMap_injective C E N hN)

/-- Actual finite-index factor for the original V inside S, in the exact middle Kfree
frame transported through the original free connecting map. No inner-product structure is substituted. -/
theorem originalLastBoundaryHaarVolume :
    ZLattice.covolume (originalLastBoundaryLattice C E N hN) volume =
      (Nat.card (ActualRR.integralH1Torsion (originalLastFreeConnecting C E N hN)) : ℝ) *
        ZLattice.covolume (originalLastSaturationLattice C E N hN) volume := by
  let L₁ := originalLastBoundaryLattice C E N hN
  let L₂ := originalLastSaturationLattice C E N hN
  letI : DiscreteTopology L₁ := (lastBoundaryMiddle% originalMiddleVolumeK_discrete) C E N hN
  letI : IsZLattice ℝ L₁ := (lastBoundaryMiddle% originalMiddleVolumeK_isZLattice) C E N hN
  letI : DiscreteTopology L₂ := (lastBoundaryVolume% originalLastVolumeJ_discrete) C E N hN
  letI : IsZLattice ℝ L₂ := (lastBoundaryVolume% originalLastVolumeJ_isZLattice) C E N hN
  letI : Module.Free ℤ L₁ := ZLattice.module_free ℝ L₁
  letI : Module.Finite ℤ L₁ := ZLattice.module_finite ℝ L₁
  letI : Module.Free ℤ L₂ := ZLattice.module_free ℝ L₂
  letI : Module.Finite ℤ L₂ := ZLattice.module_finite ℝ L₂
  let b₁ := Module.Free.chooseBasis ℤ L₁
  let b₂' := Module.Free.chooseBasis ℤ L₂
  let e := (b₁.ofZLatticeBasis ℝ).indexEquiv (b₂'.ofZLatticeBasis ℝ)
  let b₂ := b₂'.reindex e.symm
  let h : L₁ ≤ L₂ := originalLastBoundary_le C E N hN
  have hd : |(b₂.ofZLatticeBasis ℝ).det ((↑) ∘ b₁)| =
      (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) := by
    rw [AddSubgroup.relIndex_eq_natAbs_det L₁.toAddSubgroup L₂.toAddSubgroup h b₁ b₂,
      Nat.cast_natAbs, Int.cast_abs]
    congr 1
    rw [Basis.det_apply, Basis.det_apply, Int.cast_det]
    congr 1
    ext i j
    rw [Matrix.map_apply, Basis.toMatrix_apply, Basis.toMatrix_apply]
    exact b₂.ofZLatticeBasis_repr_apply ℝ L₂ ⟨b₁ j, h (SetLike.coe_mem _)⟩ i
  letI : BorelSpace (originalLastBoundarySpace C E N) := by
    exact @Pi.borelSpace (Fin ((lastBoundaryDiagnostic% originalMiddleKrank) C E N))
      (fun _ => mixedEmbedding.mixedSpace K) inferInstance (fun _ => inferInstance)
      (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
  letI : Measure.IsAddHaarMeasure (volume : Measure (originalLastBoundarySpace C E N)) := by
    exact @Measure.pi.isAddHaarMeasure
      (Fin ((lastBoundaryDiagnostic% originalMiddleKrank) C E N))
      (fun _ => mixedEmbedding.mixedSpace K) inferInstance (fun _ => inferInstance)
      (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
      (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => inferInstance) (fun _ => inferInstance)
  change ZLattice.covolume L₁ volume = _ * ZLattice.covolume L₂ volume
  rw [ZLattice.covolume_eq_det_mul_measureReal L₁ volume b₁ (b₂.ofZLatticeBasis ℝ), hd,
    originalLastBoundary_index C E N hN,
    ZLattice.covolume_eq_measure_fundamentalDomain L₂ volume
      (ZLattice.isAddFundamentalDomain b₂ volume)]

#print axioms originalLastBoundaryHaarVolume
end ArithCoh.Faltings.RiemannRochConstruction
