import RequestProject.Faltings.OriginalSupportedQuotientFlagHaarStep
import RequestProject.Faltings.OriginalSupportedQuotientFlagEndpoint
import RequestProject.Faltings.OriginalSupportedQuotientFlagNormStep

/-! The actual supported quotient's determinant-image/covolume equality.
All flag lattice hypotheses are discharged from the checked original Q image.
Both recurrences use the same retained integral splits and normalized ideal
frames; the terminal frame is bQ, and the base Haar measure is plain volume. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped TensorProduct Classical BigOperators nonZeroDivisors
local macro "quotHaarMiddle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleHaarVolume
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "quotHaarStep%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalSupportedQuotientFlagHaarStep
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private instance quotientOriginal_discrete :
    DiscreteTopology ((quotHaarMiddle% originalMiddleVolumeLattice) C E N hN) :=
  (quotHaarMiddle% originalMiddleVolumeLattice_isDiscrete) C E N hN
private instance quotientOriginal_lattice :
    IsZLattice ℝ ((quotHaarMiddle% originalMiddleVolumeLattice) C E N hN) :=
  (quotHaarMiddle% originalMiddleVolumeLattice_isZLattice) C E N hN
private instance quotientOriginal_Haar :
    Measure.IsAddHaarMeasure (volume : Measure (originalHRMixedSpace C (restrictQuot E.ι N) 0)) :=
  (quotHaarMiddle% originalMiddleVolumeQ_Haar) C E N
private instance quotientOriginal_Borel : BorelSpace (originalHRMixedSpace C (restrictQuot E.ι N) 0) := by
  exact @Pi.borelSpace (Fin (originalHRRank C (restrictQuot E.ι N) 0))
    (fun _ => mixedEmbedding.mixedSpace K) inferInstance
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)
private instance quotientFlagSpace_Haar (n : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (originalQuotientFlagMixedSpace C E N hN n)) :=
  (quotHaarStep% flagSpace_Haar) C E N hN n
private instance quotientFlagSpace_Borel (n : ℕ) :
    BorelSpace (originalQuotientFlagMixedSpace C E N hN n) :=
  (quotHaarStep% flagSpace_Borel) C E N hN n
private instance quotientIdealSpace_Haar :
    Measure.IsAddHaarMeasure (volume : Measure (Fin 1 → mixedEmbedding.mixedSpace K)) :=
  (quotHaarStep% flagIdealSpace_Haar)
private instance quotientIdealSpace_Borel : BorelSpace (Fin 1 → mixedEmbedding.mixedSpace K) :=
  (quotHaarStep% flagIdealSpace_Borel)

/-- Descending from the actual Q lattice discharges every local Haar-step hypothesis. -/
theorem originalQuotientFlag_lattice (n : ℕ)
    (hn : n ≤ (originalSupportedQDetData C E N hN).rank) :
    ∃ hd : DiscreteTopology (originalQuotientFlagMixedLattice C E N hN n),
      letI := hd
      IsZLattice ℝ (originalQuotientFlagMixedLattice C E N hN n) := by
  induction hn using Nat.decreasingInduction with
  | self =>
    have hd : DiscreteTopology (originalQuotientFlagMixedLattice C E N hN
        (originalSupportedQDetData C E N hN).rank) := by
      rw [← originalQuotientFlagFull_lattice_comap C E N hN]
      infer_instance
    refine ⟨hd, ?_⟩
    constructor
    have hs := IsZLattice.span_top (K := ℝ)
      (L := ZLattice.comap ℝ ((quotHaarMiddle% originalMiddleVolumeLattice) C E N hN)
        (originalQuotientFlagFullMixedEquiv C E N hN).toLinearMap)
    rwa [originalQuotientFlagFull_lattice_comap C E N hN] at hs
  | @of_succ k hk ih =>
    obtain ⟨hd, hs⟩ := ih
    letI := hd
    letI := hs
    exact ⟨(originalQuotientFlag_previous_lattice C E N hN ⟨k, hk⟩).1,
      (originalQuotientFlag_previous_lattice C E N hN ⟨k, hk⟩).2⟩

private theorem quotientIdeal_mixed_comap
    (i : Fin (originalSupportedQDetData C E N hN).rank) :
    ZLattice.comap ℝ
      (mixedEmbedding.idealLattice K (originalQuotientFlagFractionalIdeal C E N hN i))
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ (mixedEmbedding.mixedSpace K)).toLinearMap =
        originalQuotientFlagIdealMixedLattice C E N hN i := by
  ext z
  change z 0 ∈ mixedEmbedding.idealLattice K (originalQuotientFlagFractionalIdeal C E N hN i) ↔ _
  rw [originalQuotientFlagIdealLattice_mem C E N hN i]
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact he
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, x.property, rfl⟩

private theorem quotientIdeal_mixed_volume
    (i : Fin (originalSupportedQDetData C E N hN).rank) :
    ZLattice.covolume (originalQuotientFlagIdealMixedLattice C E N hN i) volume =
      (FractionalIdeal.absNorm
        (originalQuotientFlagFractionalIdeal C E N hN i : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
          ZLattice.covolume (mixedEmbedding.integerLattice K) volume := by
  have hp : MeasurePreserving
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ (mixedEmbedding.mixedSpace K)) :=
    volume_preserving_piUnique (fun _ : Fin 1 => mixedEmbedding.mixedSpace K)
  have hc := ZLattice.covolume_comap
    (mixedEmbedding.idealLattice K (originalQuotientFlagFractionalIdeal C E N hN i))
    volume volume hp
  rw [quotientIdeal_mixed_comap C E N hN i] at hc
  exact hc.trans (originalQuotientFlagIdealHaar C E N hN i)

private theorem quotientFlag_zero_Haar :
    ZLattice.covolume (originalQuotientFlagMixedLattice C E N hN 0) volume = 1 := by
  obtain ⟨hd, hs⟩ := originalQuotientFlag_lattice C E N hN 0 (Nat.zero_le _)
  letI := hd
  letI := hs
  letI : IsEmpty (Fin (originalQuotientFlagDetData C E N hN 0).rank) := by
    rw [originalQuotientFlag_rank C E N hN 0 (Nat.zero_le _)]
    infer_instance
  have hf : IsAddFundamentalDomain (originalQuotientFlagMixedLattice C E N hN 0)
      Set.univ (volume : Measure (originalQuotientFlagMixedSpace C E N hN 0)) := by
    apply IsAddFundamentalDomain.mk' MeasurableSet.univ.nullMeasurableSet
    intro x
    exact ⟨0, Set.mem_univ _, fun y _ => Subsingleton.elim _ _⟩
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume hf]
  change ((volume : Measure (Fin (originalQuotientFlagDetData C E N hN 0).rank →
    mixedEmbedding.mixedSpace K)) Set.univ).toReal = 1
  change ((Measure.pi (fun _ : Fin (originalQuotientFlagDetData C E N hN 0).rank =>
    (volume : Measure (mixedEmbedding.mixedSpace K)))) Set.univ).toReal = 1
  rw [Measure.pi_empty_univ, ENNReal.toReal_one]

private theorem quotientFlag_zero_Det :
    (originalQuotientFlagDetData C E N hN 0).lattice = 1 := by
  letI : IsEmpty (Fin (originalQuotientFlagDetData C E N hN 0).rank) := by
    rw [originalQuotientFlag_rank C E N hN 0 (Nat.zero_le _)]
    infer_instance
  apply Units.ext
  rw [(originalQuotientFlagDetData C E N hN 0).lattice_eq]
  simp only [detIdeal, Basis.det_apply, Matrix.det_isEmpty, Set.range_const,
    Units.val_one]
  exact Submodule.one_eq_span.symm

/-- Literal induction of the actual Haar and determinant-image recurrences. -/
theorem originalQuotientFlagHaar_det (n : ℕ)
    (hn : n ≤ (originalSupportedQDetData C E N hN).rank) :
    ZLattice.covolume (originalQuotientFlagMixedLattice C E N hN n) volume =
      (FractionalIdeal.absNorm
        (originalQuotientFlagFractionalDet C E N hN n : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
          ZLattice.covolume (mixedEmbedding.integerLattice K) volume ^ n := by
  induction n with
  | zero =>
    rw [quotientFlag_zero_Haar C E N hN]
    simp only [originalQuotientFlagFractionalDet, quotientFlag_zero_Det C E N hN,
      ActualRR.fractionalCoordinates, map_one, Units.val_one, FractionalIdeal.absNorm_one,
      Rat.cast_one, pow_zero, mul_one]
  | succ n ih =>
    let i : Fin (originalSupportedQDetData C E N hN).rank := ⟨n, hn⟩
    obtain ⟨hd, hs⟩ := originalQuotientFlag_lattice C E N hN (n + 1) hn
    letI := hd
    letI := hs
    have hv := originalQuotientFlagHaar_step C E N hN i
    have hi := quotientIdeal_mixed_volume C E N hN i
    have hnorm := originalQuotientFlagNorm_step C E N hN i
    change ZLattice.covolume (originalQuotientFlagMixedLattice C E N hN (n + 1)) volume = _ at hv
    rw [hv, hi, ih (Nat.le_of_succ_le hn), hnorm, pow_succ]
    ring

/-- The actual finite bridge required by the original arithmetic χ readback.
There are no finite/projective, lattice-image, volume or scalar premises. -/
theorem originalSupportedQuotientHaar_det :
    ZLattice.covolume ((quotHaarMiddle% originalMiddleVolumeLattice) C E N hN) volume =
      (FractionalIdeal.absNorm
        (ActualRR.fractionalCoordinates (originalSupportedQDetData C E N hN).lattice :
          FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        ZLattice.covolume (mixedEmbedding.integerLattice K) volume ^
          (originalSupportedQDetData C E N hN).rank := by
  have hc := ZLattice.covolume_comap ((quotHaarMiddle% originalMiddleVolumeLattice) C E N hN)
    volume volume (originalQuotientFlagFullMixed_volumePreserving C E N hN)
  rw [originalQuotientFlagFull_lattice_comap C E N hN] at hc
  rw [← hc, originalQuotientFlagHaar_det C E N hN _ (le_refl _)]
  simp only [originalQuotientFlagFractionalDet, originalQuotientFlagFull_detIdeal C E N hN]

#print axioms originalQuotientFlag_lattice
#print axioms originalQuotientFlagHaar_det
#print axioms originalSupportedQuotientHaar_det
end ArithCoh.Faltings.RiemannRochConstruction
