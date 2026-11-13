import ActualSurfaceCohomology
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.ActualRR
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
variable {E0 EB E1 : Type*}
  [NormedAddCommGroup E0] [NormedSpace ℝ E0] [FiniteDimensional ℝ E0]
  [MeasurableSpace E0] [BorelSpace E0]
  [NormedAddCommGroup EB] [InnerProductSpace ℝ EB] [FiniteDimensional ℝ EB]
  [MeasurableSpace EB] [BorelSpace EB]
  [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
  [MeasurableSpace E1] [BorelSpace E1]
  (j0 : integralH0Free (actualSurfaceDifferential C L hL) →ₗ[ℤ] E0)
  (jB : saturatedBoundaries (actualSurfaceDifferential C L hL) →ₗ[ℤ] EB)
  (j1 : integralH1Free (actualSurfaceDifferential C L hL) →ₗ[ℤ] E1)
variable [DiscreteTopology (LinearMap.range j0)] [IsZLattice ℝ (LinearMap.range j0)]
  [DiscreteTopology (LinearMap.range j1)] [IsZLattice ℝ (LinearMap.range j1)]
  [DiscreteTopology (embeddedBoundaries (actualSurfaceDifferential C L hL) jB)] [IsZLattice ℝ (embeddedBoundaries (actualSurfaceDifferential C L hL) jB)]
  [DiscreteTopology (embeddedSaturatedBoundaries (actualSurfaceDifferential C L hL) jB)]
  [IsZLattice ℝ (embeddedSaturatedBoundaries (actualSurfaceDifferential C L hL) jB)]
  (μ0 : Measure E0) (μ1 : Measure E1)
  [Measure.IsAddHaarMeasure μ0] [Measure.IsAddHaarMeasure μ1]

/-- ORIGINAL arithmetic surface cochain-to-cohomology numerical readback.
The right side uses the literal projective terms and differential; the
logarithmic H1-torsion contribution is derived by actual boundary index.
No five-term scalar or desired insertion increment is an input. -/
theorem actualSurfaceCochainHaar_original_readback (hjB : Function.Injective jB)
    (baseCovolume : ℝ) :
    actualCohomologyHaarChi (actualSurfaceDifferential C L hL) j0 j1 μ0 μ1 baseCovolume =
      -Real.log (ZLattice.covolume (LinearMap.range
        (actualZeroCochainRealization (actualSurfaceDifferential C L hL) (j0 ∘ₗ ((actualSurfaceH0FreeEquiv C L hL).symm.restrictScalars ℤ).toLinearMap) jB)) (μ0.prod volume)) +
      Real.log (ZLattice.covolume (LinearMap.range
        (actualOneCochainRealization (actualSurfaceDifferential C L hL) jB j1)) (volume.prod μ1)) +
      cochainEulerExponent (actualSurfaceDifferential C L hL) * Real.log baseCovolume := by
  letI := actualSurfaceH1Torsion_finite C L hL
  exact actualSurfaceCochainHaar_readback C L hL j0 jB j1 μ0 μ1 hjB baseCovolume
end ArithCoh.Faltings.ActualRR
