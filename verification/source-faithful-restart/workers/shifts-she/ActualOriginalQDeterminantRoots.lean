import ActualOriginalQDeterminantNative

/-!
# Actual finite-stage formal M-root/twist system of the original q determinant

III3.9.5(vii)(Ob3)-(Ob4): the original split q root is retained first,
then its actual normalized determinant, then ALL finite-stage M-root choices.
The root functions live in their own fixed PREQUOTIENT groups. Their torsion
classes/realified divisors retain the original q equation. No artificial
q^(1/d) has been put into the source split monoid.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalQDeterminantRoots
open NumberField CategoryTheory Iut.Frobenioid Iut.LocalConstruct
open ActualInitialThetaGaussianPilot ActualInitialThetaSourcePacket
open ActualInitialThetaWeightedDeterminant (localField)
open ActualQFrobenioidMarking ActualQMarkingDiagram ActualLocalEmbeddingSystem
open ActualOriginalQDeterminantStructure ActualOriginalQDeterminantNative
open ActualSourceCommonRootNormalization

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)
variable (w : ModFiber D p) (z : rootFiber D htwo (D.V.sectFin w.val))

/-- ALL actual finite fields and roots of the computed inverse determinant. -/
abbrev RootStages := NormalizedRootStage (p := p) (processionM D)
  ((determinantField D p htwo i w z)⁻¹)

/-- Actual roots exist in an actual finite extension; no divisibility of Kv units assumed. -/
def chosenRootStage : RootStages D p htwo i w z :=
  adjoinRootStage (processionM D) (processionM_pos D) _

/-- The defining M-root relation lands in the SAME original inverse section. -/
theorem original_section_equation (Y : RootStages D p htwo i w z) :
    processionM D • rootFunction Y =
      inverseSection D p htwo i w z (rootOrbit Y) :=
  rootFunction_nsmul Y

/-- The full actual q/Kummer marking survives the determinant and root operation. -/
theorem original_q_equation (Y : RootStages D p htwo i w z) :
    processionM D • rootFunction Y =
      -(exponent D p i w • qSection D p htwo w z (rootOrbit Y)) := by
  rw [original_section_equation,inverseSection_qMark]

/-- The corresponding native divisor equation, before any numerical comparison. -/
theorem rootDivisor_common (Y : RootStages D p htwo i w z) :
    processionM D • rootDivisor Y = determinantDivisor D p htwo i w z := by
  rw [rootDivisor,← map_nsmul,original_section_equation,inverseSection_divisor]

theorem rootDivisor_value (Y : RootStages D p htwo i w z) :
    (rootDivisor Y : ℝ) =
      (-(exponent D p i w : ℝ) * (qDivisor D p htwo w z : ℝ)) / processionM D := by
  have h := congrArg (fun x : PAdicGalois.gammaQ => (x : ℝ))
    (rootDivisor_common D p htwo i w z Y)
  have hm : (processionM D : ℝ) ≠ 0 := by exact_mod_cast (processionM_pos D).ne'
  rw [eq_div_iff hm]
  simp only [AddSubgroup.coe_nsmul,AddSubgroup.coe_neg,nsmul_eq_mul,
    determinantDivisor] at h
  simpa only [AddSubgroup.coe_nsmul,AddSubgroup.coe_neg,nsmul_eq_mul,
    neg_mul,mul_neg,mul_comm] using h

/-- Every root-field orbit arrow preserves the SAME M-root mark after OWN-stage mu. -/
theorem root_transport (Y Z : RootStages D p htwo i w z)
    (f : rootOrbit Y ⟶ rootOrbit Z) :
    (ActualGaloisMuFrobenioid.actualBMu p (localField D p w) PAdicGalois.gammaQ).pb f
      (rootMu Z) = rootMu Y := rootMu_pullback (processionM_pos D) Y Z f

/-- Root fields and M-root choices do not change the divisor; twists remain before mu. -/
theorem rootDivisor_choices (Y Z : RootStages D p htwo i w z) :
    rootDivisor Y = rootDivisor Z := rootDivisor_independent (processionM_pos D) Y Z

end Iut.SourceFaithful.ActualOriginalQDeterminantRoots
