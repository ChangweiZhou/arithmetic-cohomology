import RequestProject.Faltings.OriginalInsertionMiddleMixedImage
import FaltingsOriginalMiddleConcatVolume
import RequestProject.Faltings.ActualArithmeticChiCochainHaar
import RequestProject.Faltings.OriginalPointNormHaarCoordinates
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! SOURCE-ONLY actual middle-row Haar application. The original supported
quotient, retained generic frames and checked integral split are used literally.
No finite/full-lattice, Jacobian or volume identity is a supplied premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor
open scoped TensorProduct BigOperators nonZeroDivisors Classical
local macro "volumeMiddleDiagnostic%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "volumeMiddleActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
-- Each application supplies the already-checked actual Q instances locally.
-- They cannot be global instances: hN is geometric data, not an instance premise.
local macro "volumeMiddleData%" n:ident "(" c:term "," e:term "," m:term "," h:term ")" : term => do
  let f := Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    `ArithCoh.Faltings.RiemannRochConstruction.actualMiddleQ_finite)
  let p := Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    `ArithCoh.Faltings.RiemannRochConstruction.actualMiddleQ_projective)
  let d := Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
  `(letI := $f $c $e $m $h
    letI := $p $c $e $m $h
    $d $c $e $m $h)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private def originalMiddleVolumeCoordinate :
    HR (baseHom C.f) (restrictQuot E.ι N) 0 →ₗ[𝓞 K]
      Fin (originalHRRank C (restrictQuot E.ι N) 0) →₀ K :=
  (((volumeMiddleData% originalMiddleQbasis (C, E, N, hN))).repr.toLinearMap.restrictScalars (𝓞 K)) ∘ₗ
    TensorProduct.mk (𝓞 K) K (HR (baseHom C.f) (restrictQuot E.ι N) 0) 1

private def originalMiddleVolumeLattice : Submodule ℤ (originalHRMixedSpace C (restrictQuot E.ι N) 0) :=
  LinearMap.range ((volumeMiddleData% originalMiddleMixedQ (C, E, N, hN)))

private theorem originalMiddleVolumeMixedMap_apply
    (x : HR (baseHom C.f) (restrictQuot E.ι N) 0)
    (i : Fin (originalHRRank C (restrictQuot E.ι N) 0)) :
    (volumeMiddleData% originalMiddleMixedQ (C, E, N, hN)) x i =
      mixedEmbedding K (((volumeMiddleData% originalMiddleQbasis (C, E, N, hN))).repr
        ((1 : K) ⊗ₜ[𝓞 K] x) i) := rfl

private theorem originalMiddleVolumeCoordinate_apply
    (x : HR (baseHom C.f) (restrictQuot E.ι N) 0)
    (i : Fin (originalHRRank C (restrictQuot E.ι N) 0)) :
    originalMiddleVolumeCoordinate C E N hN x i =
      ((volumeMiddleData% originalMiddleQbasis (C, E, N, hN))).repr
        ((1 : K) ⊗ₜ[𝓞 K] x) i := rfl

/-- A common denominator is derived from finite generation of the actual
cohomology module. It is not assumed as part of its real realization. -/
private theorem originalMiddleVolumeDenominator :
    ∃ a : (𝓞 K)⁰, ∀ x i, IsLocalization.IsInteger (𝓞 K)
      ((a : 𝓞 K) • originalMiddleVolumeCoordinate C E N hN x i) := by
  classical
  letI := (volumeMiddleActual% actualMiddleQ_finite) C E N hN
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := 𝓞 K)
    (M := HR (baseHom C.f) (restrictQuot E.ι N) 0)
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰
    (fun p : Fin n × Fin (originalHRRank C (restrictQuot E.ι N) 0) =>
      originalMiddleVolumeCoordinate C E N hN (s p.1) p.2)
  refine ⟨a, fun x i => ?_⟩
  have hx : x ∈ Submodule.span (𝓞 K) (Set.range s) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact ha (j, i)
  | zero => simpa using (IsLocalization.isInteger_zero (R := 𝓞 K) (S := K))
  | add x y _ _ hx hy =>
    simpa only [map_add, Finsupp.add_apply, smul_add] using
      IsLocalization.isInteger_add hx hy
  | smul r x _ hx =>
    simpa only [map_smul, Finsupp.smul_apply, smul_comm (a : 𝓞 K) r] using
      (IsLocalization.isInteger_smul (a := r) hx)

/-- Discreteness of the literal mixed image follows by embedding it into
a finite product of the ordinary integer lattices after clearing that denominator. -/
private theorem originalMiddleVolumeLattice_discrete :
    DiscreteTopology (originalMiddleVolumeLattice C E N hN) := by
  classical
  obtain ⟨a, ha⟩ := originalMiddleVolumeDenominator C E N hN
  have haK : algebraMap (𝓞 K) K (a : 𝓞 K) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors a.2
  let u : (mixedEmbedding.mixedSpace K)ˣ :=
    Units.map (mixedEmbedding K).toMonoidHom
      (Units.mk0 (algebraMap (𝓞 K) K (a : 𝓞 K)) haK)
  have hmem (x : originalMiddleVolumeLattice C E N hN) (i) :
      (u : mixedEmbedding.mixedSpace K) * (x : originalHRMixedSpace C (restrictQuot E.ι N) 0) i ∈
        mixedEmbedding.integerLattice K := by
    obtain ⟨y, hy⟩ := x.2
    obtain ⟨r, hr⟩ := ha y i
    refine ⟨r, ?_⟩
    change mixedEmbedding K (algebraMap (𝓞 K) K r) = _
    rw [hr, Algebra.smul_def, map_mul]
    simpa [u, originalMiddleVolumeMixedMap_apply, originalMiddleVolumeCoordinate_apply] using
      congrArg ((u : mixedEmbedding.mixedSpace K) * ·) (congrFun hy i)
  let f : originalMiddleVolumeLattice C E N hN →
      (Fin (originalHRRank C (restrictQuot E.ι N) 0) → mixedEmbedding.integerLattice K) :=
    fun x i => ⟨(u : mixedEmbedding.mixedSpace K) * (x : originalHRMixedSpace C (restrictQuot E.ι N) 0) i,
      hmem x i⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · apply continuous_pi
    intro i
    exact (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
  · intro x y h
    apply Subtype.ext
    funext i
    exact u.isUnit.mul_left_cancel (congrArg Subtype.val (congrFun h i))

/-- Fullness is proved from denominators of the actual generic basis vectors.
Each component uses a scaled integer basis, so the argument works in all ranks. -/
private theorem originalMiddleVolumeLattice_span :
    Submodule.span ℝ (SetLike.coe (originalMiddleVolumeLattice C E N hN) : Set (originalHRMixedSpace C (restrictQuot E.ι N) 0)) = ⊤ := by
  classical
  let g := TensorProduct.mk (𝓞 K) K (HR (baseHom C.f) (restrictQuot E.ι N) 0) 1
  choose z hz using fun i : Fin (originalHRRank C (restrictQuot E.ι N) 0) =>
    IsLocalizedModule.surj (𝓞 K)⁰ g ((volumeMiddleData% originalMiddleQbasis (C, E, N, hN)) i)
  let u (i : Fin (originalHRRank C (restrictQuot E.ι N) 0)) : (mixedEmbedding.mixedSpace K)ˣ :=
    Units.map (mixedEmbedding K).toMonoidHom
      (Units.mk0 (algebraMap (𝓞 K) K ((z i).2 : 𝓞 K))
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (z i).2.2))
  let b := Pi.basis fun i => (mixedEmbedding.latticeBasis K).map
    ((LinearEquiv.smulOfUnit (M := mixedEmbedding.mixedSpace K) (u i)).restrictScalars ℝ)
  have hcoord (i k : Fin (originalHRRank C (restrictQuot E.ι N) 0)) :
      originalMiddleVolumeCoordinate C E N hN (z i).1 k =
        ((z i).2 : 𝓞 K) • (Finsupp.single i (1 : K)) k := by
    have h := congrArg (fun v => ((volumeMiddleData% originalMiddleQbasis (C, E, N, hN))).repr v k) (hz i)
    change ((volumeMiddleData% originalMiddleQbasis (C, E, N, hN))).repr
      ((1 : K) ⊗ₜ[𝓞 K] (z i).1) k = _
    calc
      _ = ((volumeMiddleData% originalMiddleQbasis (C, E, N, hN))).repr
          (((z i).2 : 𝓞 K) • (volumeMiddleData% originalMiddleQbasis (C, E, N, hN)) i) k := by
        simpa only [g, Submonoid.smul_def] using h.symm
      _ = (((z i).2 : 𝓞 K) •
          ((volumeMiddleData% originalMiddleQbasis (C, E, N, hN))).repr
            ((volumeMiddleData% originalMiddleQbasis (C, E, N, hN)) i)) k :=
        congrArg (fun v => v k)
          ((((volumeMiddleData% originalMiddleQbasis (C, E, N, hN))).repr.toLinearMap.restrictScalars
            (𝓞 K)).map_smul ((z i).2 : 𝓞 K)
              ((volumeMiddleData% originalMiddleQbasis (C, E, N, hN)) i))
      _ = _ := by rw [Basis.repr_self, Finsupp.smul_apply]
  have hb : Set.range b ⊆ (SetLike.coe (originalMiddleVolumeLattice C E N hN) : Set (originalHRMixedSpace C (restrictQuot E.ι N) 0)) := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    refine ⟨(Module.Free.chooseBasis ℤ (𝓞 K) j) • (z i).1, ?_⟩
    funext k
    change mixedEmbedding K
      (originalMiddleVolumeCoordinate C E N hN
        ((Module.Free.chooseBasis ℤ (𝓞 K) j) • (z i).1) k) = _
    rw [map_smul, Finsupp.smul_apply, hcoord]
    by_cases hik : i = k
    · subst k
      simp [b, u, Pi.basis_apply, Basis.map_apply, Finsupp.single_apply,
        Algebra.smul_def, map_mul, mixedEmbedding.latticeBasis_apply,
        integralBasis_apply, mul_comm]
      -- smulOfUnit is multiplication by this same embedded unit, and
      -- RingOfIntegers.basis is definitionally the retained chooseBasis.
      change mixedEmbedding K (algebraMap (𝓞 K) K ((z i).2 : 𝓞 K)) *
          mixedEmbedding K (algebraMap (𝓞 K) K (Module.Free.chooseBasis ℤ (𝓞 K) j)) =
        (u i : mixedEmbedding.mixedSpace K) *
          mixedEmbedding K (algebraMap (𝓞 K) K (Module.Free.chooseBasis ℤ (𝓞 K) j))
      rfl
    · simp [b, u, Pi.basis_apply, Finsupp.single_apply, hik]
  exact top_le_iff.mp (by
    rw [← b.span_eq]
    exact Submodule.span_mono hb)

private instance originalMiddleVolumeLattice_isDiscrete :
    DiscreteTopology (originalMiddleVolumeLattice C E N hN) :=
  originalMiddleVolumeLattice_discrete C E N hN

private instance originalMiddleVolumeLattice_isZLattice :
    IsZLattice ℝ (E := originalHRMixedSpace C (restrictQuot E.ι N) 0)
      (originalMiddleVolumeLattice C E N hN) where
  span_top := originalMiddleVolumeLattice_span C E N hN

/-- Nonvanishing of the SAME generic row-splitting matrix. -/
private theorem originalMiddleVolumeMatrix_det_ne_zero :
    ((volumeMiddleData% originalMiddleMatrix (C, E, N, hN))).det ≠ 0 :=
  ((volumeMiddleData% originalMiddleGenericSplit (C, E, N, hN))).isUnit_det
    ((volumeMiddleData% originalMiddleProductBasis (C, E, N, hN)))
    ((volumeMiddleData% originalMiddleQbasis (C, E, N, hN))) |>.ne_zero

private theorem originalMiddleVolumeReal_det_ne_zero :
    LinearMap.det (originalHRMixedCoordinateMap C (restrictQuot E.ι N) 0
      ((volumeMiddleData% originalMiddleMatrix (C, E, N, hN)))) ≠ 0 := by
  have hp : 0 < ∏ w : InfinitePlace K,
      (w ((volumeMiddleData% originalMiddleMatrix (C, E, N, hN))).det) ^ w.mult := by
    apply Finset.prod_pos
    intro w _
    exact pow_pos (InfinitePlace.pos_iff.mpr (originalMiddleVolumeMatrix_det_ne_zero C E N hN)) _
  rw [← (volumeMiddleData% originalMiddle_matrix_jacobian (C, E, N, hN))] at hp
  exact abs_pos.mp hp

/-- The real linear equivalence is forced by the checked actual matrix. -/
private def originalMiddleVolumeMatrixEquiv :
    originalHRMixedSpace C (restrictQuot E.ι N) 0 ≃L[ℝ]
      originalHRMixedSpace C (restrictQuot E.ι N) 0 :=
  ((originalHRMixedCoordinateMap C (restrictQuot E.ι N) 0
    ((volumeMiddleData% originalMiddleMatrix (C, E, N, hN)))).equivOfDetNeZero
      (originalMiddleVolumeReal_det_ne_zero C E N hN)).toContinuousLinearEquiv

private abbrev originalMiddleVolumeJSpace :=
  Fin ((volumeMiddleDiagnostic% originalMiddleJrank) C E N) → mixedEmbedding.mixedSpace K
private abbrev originalMiddleVolumeKSpace :=
  Fin ((volumeMiddleDiagnostic% originalMiddleKrank) C E N) → mixedEmbedding.mixedSpace K
private def originalMiddleVolumeJ : Submodule ℤ (originalMiddleVolumeJSpace C E N) :=
  LinearMap.range ((volumeMiddleData% originalMiddleMixedJ (C, E, N, hN)))
private def originalMiddleVolumeK : Submodule ℤ (originalMiddleVolumeKSpace C E N) :=
  LinearMap.range ((volumeMiddleData% originalMiddleMixedK (C, E, N, hN)))

private instance originalMiddleVolumeQ_Haar :
    Measure.IsAddHaarMeasure (volume : Measure (originalHRMixedSpace C (restrictQuot E.ι N) 0)) := by
  exact @Measure.pi.isAddHaarMeasure
    (Fin (originalHRRank C (restrictQuot E.ι N) 0)) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance)
    (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private instance originalMiddleVolumeJ_Haar :
    Measure.IsAddHaarMeasure (volume : Measure (originalMiddleVolumeJSpace C E N)) := by
  exact @Measure.pi.isAddHaarMeasure
    (Fin ((volumeMiddleDiagnostic% originalMiddleJrank) C E N)) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance)
    (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private instance originalMiddleVolumeK_Haar :
    Measure.IsAddHaarMeasure (volume : Measure (originalMiddleVolumeKSpace C E N)) := by
  exact @Measure.pi.isAddHaarMeasure
    (Fin ((volumeMiddleDiagnostic% originalMiddleKrank) C E N)) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance)
    (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private instance originalMiddleVolumeJ_Borel :
    BorelSpace (originalMiddleVolumeJSpace C E N) := by
  exact @Pi.borelSpace (Fin (((volumeMiddleDiagnostic% originalMiddleJrank) C E N))) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private instance originalMiddleVolumeK_Borel :
    BorelSpace (originalMiddleVolumeKSpace C E N) := by
  exact @Pi.borelSpace (Fin (((volumeMiddleDiagnostic% originalMiddleKrank) C E N))) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private instance originalMiddleVolumeProd_Borel :
    BorelSpace (originalMiddleVolumeJSpace C E N × originalMiddleVolumeKSpace C E N) :=
  Prod.borelSpace

private instance originalMiddleVolumeProd_Haar :
    Measure.IsAddHaarMeasure
      (volume : Measure (originalMiddleVolumeJSpace C E N × originalMiddleVolumeKSpace C E N)) :=
  Measure.prod.instIsAddHaarMeasure volume volume

private def originalMiddleVolumeConcatEquiv :
    (originalMiddleVolumeJSpace C E N × originalMiddleVolumeKSpace C E N) ≃L[ℝ]
      originalHRMixedSpace C (restrictQuot E.ι N) 0 :=
  (LinearEquiv.ofBijective ((volumeMiddleData% originalMiddleMixedConcat (C, E, N, hN)))
    (originalMiddleMixedConcat_bijective C E N hN)).toContinuousLinearEquiv

private def originalMiddleVolumeSplitEquiv :=
  (originalMiddleVolumeConcatEquiv C E N hN).trans (originalMiddleVolumeMatrixEquiv C E N hN)

private theorem originalMiddleVolume_comap :
    ZLattice.comap ℝ (originalMiddleVolumeLattice C E N hN)
      (originalMiddleVolumeSplitEquiv C E N hN).toLinearMap =
        (originalMiddleVolumeJ C E N hN).prod (originalMiddleVolumeK C E N hN) := by
  ext x
  change (volumeMiddleData% originalMiddleMixedSplit (C, E, N, hN)) x ∈
      Set.range ((volumeMiddleData% originalMiddleMixedQ (C, E, N, hN))) ↔ _
  rw [(volumeMiddleData% originalMiddle_mixed_lattice_image (C, E, N, hN))]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have he : y = x := (originalMiddleVolumeSplitEquiv C E N hN).injective hxy
    simpa only [he] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

private instance originalMiddleVolumeProd_discrete :
    DiscreteTopology ((originalMiddleVolumeJ C E N hN).prod (originalMiddleVolumeK C E N hN)) := by
  rw [← originalMiddleVolume_comap C E N hN]
  infer_instance

private instance originalMiddleVolumeProd_isZLattice :
    IsZLattice ℝ (E := originalMiddleVolumeJSpace C E N × originalMiddleVolumeKSpace C E N)
      ((originalMiddleVolumeJ C E N hN).prod (originalMiddleVolumeK C E N hN)) := by
  constructor
  have hs := IsZLattice.span_top (K := ℝ)
    (L := ZLattice.comap ℝ (originalMiddleVolumeLattice C E N hN)
      (originalMiddleVolumeSplitEquiv C E N hN).toLinearMap)
  rwa [originalMiddleVolume_comap C E N hN] at hs

private theorem originalMiddleVolumeSplit_measurePreserving :
    MeasurePreserving (originalMiddleVolumeSplitEquiv C E N hN)
      (ENNReal.ofReal |LinearMap.det (originalHRMixedCoordinateMap C (restrictQuot E.ι N) 0
        ((volumeMiddleData% originalMiddleMatrix (C, E, N, hN))))| • volume) volume := by
  let f := originalHRMixedCoordinateMap C (restrictQuot E.ι N) 0
    ((volumeMiddleData% originalMiddleMatrix (C, E, N, hN)))
  have hf : LinearMap.det f ≠ 0 := originalMiddleVolumeReal_det_ne_zero C E N hN
  have hm : MeasurePreserving (originalMiddleVolumeMatrixEquiv C E N hN)
      (ENNReal.ofReal |LinearMap.det f| • volume) volume := by
    refine ⟨(originalMiddleVolumeMatrixEquiv C E N hN).continuous.measurable, ?_⟩
    change Measure.map f (ENNReal.ofReal |LinearMap.det f| • volume) = volume
    rw [Measure.map_smul, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hf,
      smul_smul, abs_inv, ← ENNReal.ofReal_mul (abs_nonneg _),
      mul_inv_cancel₀ (abs_ne_zero.mpr hf), ENNReal.ofReal_one, one_smul]
  have hc : MeasurePreserving (originalMiddleVolumeConcatEquiv C E N hN) :=
    originalMiddleMixedConcat_volumePreserving C E N hN
  have hc' : MeasurePreserving (originalMiddleVolumeConcatEquiv C E N hN)
      (ENNReal.ofReal |LinearMap.det f| • volume)
      (ENNReal.ofReal |LinearMap.det f| • volume) := by
    refine ⟨hc.measurable, ?_⟩
    rw [Measure.map_smul, hc.map_eq]
  exact hm.comp hc'

/-- Actual quotient volume under the very same checked row matrix. -/
private theorem originalMiddleVolume_covolume_prod :
    ZLattice.covolume (E := originalHRMixedSpace C (restrictQuot E.ι N) 0)
      (originalMiddleVolumeLattice C E N hN) volume =
      |LinearMap.det (originalHRMixedCoordinateMap C (restrictQuot E.ι N) 0
        ((volumeMiddleData% originalMiddleMatrix (C, E, N, hN))))| *
      ZLattice.covolume (E := originalMiddleVolumeJSpace C E N × originalMiddleVolumeKSpace C E N)
        ((originalMiddleVolumeJ C E N hN).prod (originalMiddleVolumeK C E N hN)) volume := by
  letI : Measure.IsAddHaarMeasure
      (ENNReal.ofReal |LinearMap.det (originalHRMixedCoordinateMap C (restrictQuot E.ι N) 0
        ((volumeMiddleData% originalMiddleMatrix (C, E, N, hN))))| •
          (volume : Measure (originalMiddleVolumeJSpace C E N × originalMiddleVolumeKSpace C E N))) :=
    Measure.IsAddHaarMeasure.smul volume
      (ENNReal.ofReal_ne_zero_iff.mpr
        (abs_pos.mpr (originalMiddleVolumeReal_det_ne_zero C E N hN)))
      ENNReal.ofReal_ne_top
  have hc := ZLattice.covolume_comap (originalMiddleVolumeLattice C E N hN) volume
    (ENNReal.ofReal |LinearMap.det (originalHRMixedCoordinateMap C (restrictQuot E.ι N) 0
      ((volumeMiddleData% originalMiddleMatrix (C, E, N, hN))))| • volume)
    (originalMiddleVolumeSplit_measurePreserving C E N hN)
  rw [originalMiddleVolume_comap] at hc
  rw [ActualRR.actualHaarCovolume_smul _ _ _
    (abs_pos.mpr (originalMiddleVolumeReal_det_ne_zero C E N hN))] at hc
  exact hc.symm

private instance originalMiddleVolumeJ_discrete : DiscreteTopology (originalMiddleVolumeJ C E N hN) := by
  let f : originalMiddleVolumeJ C E N hN →
      (originalMiddleVolumeJ C E N hN).prod (originalMiddleVolumeK C E N hN) :=
    fun x => ⟨(x.val, 0), ⟨x.2, (originalMiddleVolumeK C E N hN).zero_mem⟩⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  · intro x y h
    exact Subtype.ext (congrArg (fun z => z.val.1) h)

private instance originalMiddleVolumeK_discrete : DiscreteTopology (originalMiddleVolumeK C E N hN) := by
  let f : originalMiddleVolumeK C E N hN →
      (originalMiddleVolumeJ C E N hN).prod (originalMiddleVolumeK C E N hN) :=
    fun x => ⟨(0, x.val), ⟨(originalMiddleVolumeJ C E N hN).zero_mem, x.2⟩⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · exact (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  · intro x y h
    exact Subtype.ext (congrArg (fun z => z.val.2) h)

private instance originalMiddleVolumeJ_isZLattice :
    IsZLattice ℝ (E := originalMiddleVolumeJSpace C E N) (originalMiddleVolumeJ C E N hN) where
  span_top := by
    have h := congrArg (Submodule.map (LinearMap.fst ℝ
      (originalMiddleVolumeJSpace C E N) (originalMiddleVolumeKSpace C E N)))
      (IsZLattice.span_top (K := ℝ) (L := (originalMiddleVolumeJ C E N hN).prod (originalMiddleVolumeK C E N hN)))
    have hi : (LinearMap.fst ℝ (originalMiddleVolumeJSpace C E N) (originalMiddleVolumeKSpace C E N)) ''
        (SetLike.coe ((originalMiddleVolumeJ C E N hN).prod (originalMiddleVolumeK C E N hN))) =
        (SetLike.coe (originalMiddleVolumeJ C E N hN)) := by
      ext x
      constructor
      · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩; exact ha
      · intro hx; exact ⟨(x,0), ⟨hx, (originalMiddleVolumeK C E N hN).zero_mem⟩, rfl⟩
    have hr : LinearMap.range (LinearMap.fst ℝ (originalMiddleVolumeJSpace C E N) (originalMiddleVolumeKSpace C E N)) = ⊤ :=
      LinearMap.range_eq_top.mpr (LinearMap.fst_surjective
        (R := ℝ) (M := originalMiddleVolumeJSpace C E N) (M₂ := originalMiddleVolumeKSpace C E N))
    simpa only [Submodule.map_span, hi, Submodule.map_top, hr] using h

private instance originalMiddleVolumeK_isZLattice :
    IsZLattice ℝ (E := originalMiddleVolumeKSpace C E N) (originalMiddleVolumeK C E N hN) where
  span_top := by
    have h := congrArg (Submodule.map (LinearMap.snd ℝ
      (originalMiddleVolumeJSpace C E N) (originalMiddleVolumeKSpace C E N)))
      (IsZLattice.span_top (K := ℝ) (L := (originalMiddleVolumeJ C E N hN).prod (originalMiddleVolumeK C E N hN)))
    have hi : (LinearMap.snd ℝ (originalMiddleVolumeJSpace C E N) (originalMiddleVolumeKSpace C E N)) ''
        (SetLike.coe ((originalMiddleVolumeJ C E N hN).prod (originalMiddleVolumeK C E N hN))) =
        (SetLike.coe (originalMiddleVolumeK C E N hN)) := by
      ext x
      constructor
      · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩; exact hb
      · intro hx; exact ⟨(0,x), ⟨(originalMiddleVolumeJ C E N hN).zero_mem, hx⟩, rfl⟩
    have hr : LinearMap.range (LinearMap.snd ℝ (originalMiddleVolumeJSpace C E N) (originalMiddleVolumeKSpace C E N)) = ⊤ :=
      LinearMap.range_eq_top.mpr (LinearMap.snd_surjective
        (R := ℝ) (M := originalMiddleVolumeJSpace C E N) (M₂ := originalMiddleVolumeKSpace C E N))
    simpa only [Submodule.map_span, hi, Submodule.map_top, hr] using h

/- This is only the already-checked product-domain volume theorem; no cochain
map, determinant contraction or integral lambda construction is used. -/
local macro "originalVolumeProduct%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.ActualArithmeticChiCochainHaar
    `ArithCoh.Faltings.ActualRR.cochain_covolume_prod)

/-- The literal middle row volume, in exactly its retained Jsat/Kfree frames. -/
theorem originalMiddleHaarVolume :
    ZLattice.covolume (E := originalHRMixedSpace C (restrictQuot E.ι N) 0)
      (originalMiddleVolumeLattice C E N hN) volume =
      (∏ w : InfinitePlace K,
        (w ((volumeMiddleData% originalMiddleMatrix (C, E, N, hN))).det) ^ w.mult) *
      ZLattice.covolume (E := originalMiddleVolumeJSpace C E N) (originalMiddleVolumeJ C E N hN) volume *
      ZLattice.covolume (E := originalMiddleVolumeKSpace C E N) (originalMiddleVolumeK C E N hN) volume := by
  have hp : ZLattice.covolume (E := originalMiddleVolumeJSpace C E N × originalMiddleVolumeKSpace C E N)
      ((originalMiddleVolumeJ C E N hN).prod (originalMiddleVolumeK C E N hN)) volume =
      ZLattice.covolume (originalMiddleVolumeJ C E N hN) volume * ZLattice.covolume (originalMiddleVolumeK C E N hN) volume := by
    change ZLattice.covolume ((originalMiddleVolumeJ C E N hN).prod (originalMiddleVolumeK C E N hN))
      ((volume : Measure (originalMiddleVolumeJSpace C E N)).prod (volume : Measure (originalMiddleVolumeKSpace C E N))) = _
    exact (originalVolumeProduct%) (originalMiddleVolumeJ C E N hN) (originalMiddleVolumeK C E N hN) volume volume
  rw [originalMiddleVolume_covolume_prod C E N hN, hp,
    (volumeMiddleData% originalMiddle_matrix_jacobian (C, E, N, hN))]
  ring

#print axioms originalMiddleHaarVolume

end ArithCoh.Faltings.RiemannRochConstruction
