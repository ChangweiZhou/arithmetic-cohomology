import ReadbackInternal
import FaltingsChiPatch.CochainHaar
import FaltingsChiPatch.Haar
import RequestProject.SerreLambda.CommonCechFiniteModel

/-! Direct numerical readback on the ORIGINAL arithmetic surface finite
projective terms. The differential and its H1 torsion remain literal.
Consumer: horizontal insertion Haar chi, before the actual norm transport.
No insertion scalar, norm equality or RR increment is supplied. -/
set_option autoImplicit false
set_option quotPrecheck false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.ActualRR
/-- The exponent in the existing Haar definition, staged before evaluating
any chosen arithmetic finite model. -/
def cochainEulerExponent {R P0 P1 : Type*} [CommRing R]
    [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
    (d : P0 →ₗ[R] P1) : ℝ :=
  (Module.finrank R (integralH0 d) : ℝ) - Module.finrank R (integralH1 d)

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
def actualSurfaceDifferential :
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0 →ₗ[𝓞 K]
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1 :=
  (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).d

attribute [local irreducible] actualSurfaceDifferential

/-- Existing projectivity of the ORIGINAL zero term supplies this instance. -/
def actualSurfaceP0TorsionFree : Module.IsTorsionFree (𝓞 K)
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0 :=
  (Submodule.isTorsionFree_iff_torsion_eq_bot).mpr Module.Flat.torsion_eq_bot

/-- H0 is torsion-free because it is the actual kernel inside P0. -/
theorem actualSurfaceH0Torsion_bot :
    integralH0Torsion (actualSurfaceDifferential C L hL) = ⊥ := by
  letI : Module.IsTorsionFree (𝓞 K) (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0 :=
    (Submodule.isTorsionFree_iff_torsion_eq_bot).mpr Module.Flat.torsion_eq_bot
  exact Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance

/-- Only the actual H0 torsion quotient is removed; H1 is unchanged. -/
def actualSurfaceH0FreeEquiv : integralH0Free (actualSurfaceDifferential C L hL) ≃ₗ[𝓞 K]
    LinearMap.ker (actualSurfaceDifferential C L hL) :=
  (integralH0Torsion (actualSurfaceDifferential C L hL)).quotEquivOfEqBot
    (actualSurfaceH0Torsion_bot C L hL)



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
  [Finite (integralH1Torsion (actualSurfaceDifferential C L hL))]
  (μ0 : Measure E0) (μ1 : Measure E1)
  [Measure.IsAddHaarMeasure μ0] [Measure.IsAddHaarMeasure μ1]

/-- ORIGINAL arithmetic surface cochain-to-cohomology numerical readback.
The right side uses the literal projective terms and differential; the
logarithmic H1-torsion contribution is derived by actual boundary index.
No five-term scalar or desired insertion increment is an input. -/
theorem actualSurfaceCochainHaar_readback (hjB : Function.Injective jB)
    (baseCovolume : ℝ) :
    actualCohomologyHaarChi (actualSurfaceDifferential C L hL) j0 j1 μ0 μ1 baseCovolume =
      -Real.log (ZLattice.covolume (LinearMap.range
        (actualZeroCochainRealization (actualSurfaceDifferential C L hL) (j0 ∘ₗ ((actualSurfaceH0FreeEquiv C L hL).symm.restrictScalars ℤ).toLinearMap) jB)) (μ0.prod volume)) +
      Real.log (ZLattice.covolume (LinearMap.range
        (actualOneCochainRealization (actualSurfaceDifferential C L hL) jB j1)) (volume.prod μ1)) +
      cochainEulerExponent (actualSurfaceDifferential C L hL) * Real.log baseCovolume := by
  letI := actualSurfaceP0TorsionFree C L hL
  exact ReadbackInternal.cochainHaar_readback
    (actualSurfaceDifferential C L hL) j0 jB j1 μ0 μ1 hjB baseCovolume

end ArithCoh.Faltings.ActualRR
