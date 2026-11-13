import FaltingsChiPatch.CochainHaar
import FaltingsChiPatch.Haar
set_option autoImplicit false
noncomputable section
open MeasureTheory Module
namespace ArithCoh.Faltings.ActualRR.ReadbackInternal
variable {R P0 P1 : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [Module.IsTorsionFree R P0] [Module.Finite R P1] [Module.Projective R P1]
  (d : P0 →ₗ[R] P1)
def cochainEulerExponent : ℝ :=
  (Module.finrank R (integralH0 d) : ℝ) - Module.finrank R (integralH1 d)
omit [IsDedekindDomain R] [Module.Finite R P1] [Module.Projective R P1] in
theorem h0Torsion_bot : integralH0Torsion d = ⊥ :=
  Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance
def kernelFreeEquiv : integralH0Free d ≃ₗ[R] LinearMap.ker d :=
  (integralH0Torsion d).quotEquivOfEqBot (h0Torsion_bot d)



variable {E0 EB E1 : Type*}
  [NormedAddCommGroup E0] [NormedSpace ℝ E0] [FiniteDimensional ℝ E0]
  [MeasurableSpace E0] [BorelSpace E0]
  [NormedAddCommGroup EB] [InnerProductSpace ℝ EB] [FiniteDimensional ℝ EB]
  [MeasurableSpace EB] [BorelSpace EB]
  [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
  [MeasurableSpace E1] [BorelSpace E1]
  (j0 : integralH0Free d →ₗ[ℤ] E0)
  (jB : saturatedBoundaries d →ₗ[ℤ] EB)
  (j1 : integralH1Free d →ₗ[ℤ] E1)
variable [DiscreteTopology (LinearMap.range j0)] [IsZLattice ℝ (LinearMap.range j0)]
  [DiscreteTopology (LinearMap.range j1)] [IsZLattice ℝ (LinearMap.range j1)]
  [DiscreteTopology (embeddedBoundaries d jB)] [IsZLattice ℝ (embeddedBoundaries d jB)]
  [DiscreteTopology (embeddedSaturatedBoundaries d jB)]
  [IsZLattice ℝ (embeddedSaturatedBoundaries d jB)]
  [Finite (integralH1Torsion d)]
  (μ0 : Measure E0) (μ1 : Measure E1)
  [Measure.IsAddHaarMeasure μ0] [Measure.IsAddHaarMeasure μ1]


theorem cochainHaar_readback (hjB : Function.Injective jB)
    (baseCovolume : ℝ) :
    actualCohomologyHaarChi d j0 j1 μ0 μ1 baseCovolume =
      -Real.log (ZLattice.covolume (LinearMap.range
        (actualZeroCochainRealization d (j0 ∘ₗ ((kernelFreeEquiv d).symm.restrictScalars ℤ).toLinearMap) jB)) (μ0.prod volume)) +
      Real.log (ZLattice.covolume (LinearMap.range
        (actualOneCochainRealization d jB j1)) (volume.prod μ1)) +
      cochainEulerExponent d * Real.log baseCovolume := by
  have ht := h0Torsion_bot d
  haveI : Subsingleton (integralH0Torsion d) := by rw [ht];infer_instance
  have hr : LinearMap.range (j0 ∘ₗ ((kernelFreeEquiv d).symm.restrictScalars ℤ).toLinearMap) = LinearMap.range j0 :=
    by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨(kernelFreeEquiv d).symm x,rfl⟩
      · rintro ⟨x,rfl⟩
        refine ⟨kernelFreeEquiv d x, ?_⟩
        change j0 ((kernelFreeEquiv d).symm (kernelFreeEquiv d x)) = j0 x
        rw [LinearEquiv.symm_apply_apply]
  letI : DiscreteTopology (LinearMap.range (j0 ∘ₗ ((kernelFreeEquiv d).symm.restrictScalars ℤ).toLinearMap)) := by rw [hr];infer_instance
  letI : IsZLattice ℝ (LinearMap.range (j0 ∘ₗ ((kernelFreeEquiv d).symm.restrictScalars ℤ).toLinearMap)) :=
    ⟨by rw [hr];exact IsZLattice.span_top⟩
  have hc := actualCochainHaar_eq_cohomology d (j0 ∘ₗ ((kernelFreeEquiv d).symm.restrictScalars ℤ).toLinearMap) jB j1 μ0 μ1 hjB
  rw [hr] at hc
  rw [actualCohomologyHaarChi_expand]
  have hcard : Nat.card (integralH0Torsion d) = 1 := Nat.card_unique
  rw [hcard, Nat.cast_one, Real.log_one]
  unfold cochainEulerExponent
  linarith only [hc]

end ArithCoh.Faltings.ActualRR.ReadbackInternal
