import RequestProject.Faltings.OriginalSupportedQuotientFlagMixedRow
import RequestProject.Faltings.OriginalInsertionMiddleHaarVolume

/-! The terminal flag is the original Q, in precisely retained bQ. The map on
mixed coordinates is only the forced equality reindexing; its measure is not
replaced and no determinant factor is supplied. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped TensorProduct Classical BigOperators
local macro "flagEndMiddle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleHaarVolume
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "flagEndRank%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalSupportedQuotientFlagMixedRow
    `ArithCoh.Faltings.RiemannRochConstruction.originalQuotientFlagRowRank)
local macro "flagEndActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private def flagFullBasisData :
    IntegralDeterminantData (𝓞 K) K
      (originalQuotientCoordinateFlag C E N hN (originalSupportedQDetData C E N hN).rank) := by
  letI := (flagEndActual% actualMiddleQ_finite) C E N hN
  exact IntegralDeterminantData.ofBasis (𝓞 K) K _
    ((originalSupportedQDetData C E N hN).basis.map
      (originalQuotientFlagFullGenericEquiv C E N hN).symm)

private theorem flagFullData_eq :
    originalQuotientFlagDetData C E N hN (originalSupportedQDetData C E N hN).rank =
      flagFullBasisData C E N hN := by
  have hr : (originalSupportedQDetData C E N hN).rank =
      (originalSupportedQDetData C E N hN).rank := rfl
  unfold originalQuotientFlagDetData
  rw [dif_pos hr]
  rfl

/-- In particular, no independent full-flag basis changes its rank or frame. -/
theorem originalQuotientFlagFull_rank :
    (originalQuotientFlagDetData C E N hN (originalSupportedQDetData C E N hN).rank).rank =
      (originalSupportedQDetData C E N hN).rank := by
  rw [flagFullData_eq C E N hN]
  rfl

theorem originalQuotientFlag_rank (n : ℕ) (hn : n ≤ (originalSupportedQDetData C E N hN).rank) :
    (originalQuotientFlagDetData C E N hN n).rank = n := by
  induction hn using Nat.decreasingInduction with
  | self => exact originalQuotientFlagFull_rank C E N hN
  | @of_succ k hk ih =>
    have hr := (flagEndRank%) C E N hN ⟨k, hk⟩
    change (originalQuotientFlagDetData C E N hN k).rank + 1 =
      (originalQuotientFlagDetData C E N hN (k + 1)).rank at hr
    omega

/-- The forced equality-of-index coordinate transport, not a changed volume form. -/
def originalQuotientFlagFullMixedEquiv :
    originalQuotientFlagMixedSpace C E N hN (originalSupportedQDetData C E N hN).rank ≃L[ℝ]
      originalHRMixedSpace C (restrictQuot E.ι N) 0 :=
  (LinearEquiv.piCongrLeft ℝ
    (fun _ : Fin (originalSupportedQDetData C E N hN).rank => mixedEmbedding.mixedSpace K)
      (finCongr (originalQuotientFlagFull_rank C E N hN))).toContinuousLinearEquiv

theorem originalQuotientFlagFullMixed_integral
    (x : originalQuotientCoordinateFlag C E N hN (originalSupportedQDetData C E N hN).rank) :
    originalQuotientFlagFullMixedEquiv C E N hN
      (originalQuotientFlagMixed C E N hN (originalSupportedQDetData C E N hN).rank x) =
        fun j => mixedEmbedding K ((originalSupportedQDetData C E N hN).basis.repr
          ((1 : K) ⊗ₜ[𝓞 K] (originalQuotientFlagFullEquiv C E N hN x)) j) := by
  funext j
  change mixedEmbedding K
    ((originalQuotientFlagDetData C E N hN (originalSupportedQDetData C E N hN).rank).basis.repr
      ((1 : K) ⊗ₜ[𝓞 K] x) ((finCongr (originalQuotientFlagFull_rank C E N hN)).symm j)) = _
  have hrepr : ∀ (D : IntegralDeterminantData (𝓞 K) K
      (originalQuotientCoordinateFlag C E N hN (originalSupportedQDetData C E N hN).rank))
      (hd : D = flagFullBasisData C E N hN)
      (hr : D.rank = (originalSupportedQDetData C E N hN).rank),
      D.basis.repr ((1 : K) ⊗ₜ[𝓞 K] x) ((finCongr hr).symm j) =
        (originalSupportedQDetData C E N hN).basis.repr
          (originalQuotientFlagFullGenericEquiv C E N hN ((1 : K) ⊗ₜ[𝓞 K] x)) j := by
    intro D hd hr
    subst D
    rfl
  rw [hrepr _ (flagFullData_eq C E N hN) (originalQuotientFlagFull_rank C E N hN)]
  congr 2

theorem originalQuotientFlagFullMixed_volumePreserving :
    MeasurePreserving (originalQuotientFlagFullMixedEquiv C E N hN) :=
  volume_measurePreserving_piCongrLeft
    (fun _ : Fin (originalSupportedQDetData C E N hN).rank => mixedEmbedding.mixedSpace K)
    (finCongr (originalQuotientFlagFull_rank C E N hN))

/-- Both lattice images use the literal full-flag inclusion and its inverse. -/
theorem originalQuotientFlagFull_lattice_comap :
    ZLattice.comap ℝ ((flagEndMiddle% originalMiddleVolumeLattice) C E N hN)
      (originalQuotientFlagFullMixedEquiv C E N hN).toLinearMap =
      originalQuotientFlagMixedLattice C E N hN (originalSupportedQDetData C E N hN).rank := by
  ext z
  change originalQuotientFlagFullMixedEquiv C E N hN z ∈
    (flagEndMiddle% originalMiddleVolumeLattice) C E N hN ↔ _
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(originalQuotientFlagFullEquiv C E N hN).symm x, ?_⟩
    apply (originalQuotientFlagFullMixedEquiv C E N hN).injective
    rw [originalQuotientFlagFullMixed_integral, LinearEquiv.apply_symm_apply]
    exact hx
  · rintro ⟨x, rfl⟩
    refine ⟨originalQuotientFlagFullEquiv C E N hN x, ?_⟩
    exact (originalQuotientFlagFullMixed_integral C E N hN x).symm

/-- Terminal determinant image is exactly the retained Q determinant image. -/
theorem originalQuotientFlagFull_detIdeal :
    (originalQuotientFlagDetData C E N hN (originalSupportedQDetData C E N hN).rank).lattice =
      (originalSupportedQDetData C E N hN).lattice := by
  apply Units.ext
  rw [flagFullData_eq C E N hN, (flagFullBasisData C E N hN).lattice_eq]
  change detIdeal ((originalSupportedQDetData C E N hN).basis.map
      (originalQuotientFlagFullGenericEquiv C E N hN).symm)
    (canLattice (𝓞 K) K _) = ((originalSupportedQDetData C E N hN).lattice : Submodule (𝓞 K) K)
  rw [(originalSupportedQDetData C E N hN).lattice_eq]
  have ht := canLattice_map_baseChangeEquiv (K := K)
    (originalQuotientFlagFullEquiv C E N hN).symm
  change (canLattice (𝓞 K) K _).map
    ((originalQuotientFlagFullGenericEquiv C E N hN).symm.toLinearMap.restrictScalars (𝓞 K)) =
      canLattice (𝓞 K) K _ at ht
  rw [← ht]
  exact detIdeal_map_basis _ _ _

#print axioms originalQuotientFlag_rank
#print axioms originalQuotientFlagFullMixed_integral
#print axioms originalQuotientFlagFull_lattice_comap
#print axioms originalQuotientFlagFull_detIdeal
end ArithCoh.Faltings.RiemannRochConstruction
