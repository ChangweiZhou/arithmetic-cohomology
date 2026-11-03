import RequestProject.Parshin.DoubleConicSections.KaehlerTangentFirst
import Mathlib.RingTheory.Derivation.Basic

/-!
# Actual reciprocal tangent derivation

The source is the ACTUAL double-conic chart, not an assumed
derivation module or symbolic presentation. The target is the same
actual chart. We take the second component of the previously
constructed genuine algebra homomorphism into the square-zero
extension, after *proving* its first projection is the identity.

The Leibniz law is obtained from the actual square-zero multiplication
formula; the R-linearity comes from the actual R-algebra hom.
-/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.DoubleConicSections

variable {R : Type*} [CommRing R]

/-- Genuine derivation whose values on (z,u,y) are the displayed
Jacobian tangent vector. Its existence is not a supplied assumption. -/
def tangentDerivation (a : R) : Derivation R (Chart R a) (Chart R a) := by
  let F : Chart R a →ₐ[R] ChartDual a := tangentChartHom a
  have hFirst (x : Chart R a) : (F x).fst = x := by
    change tangentFirst a x = x
    have h := congrArg (fun e : Chart R a →ₐ[R] Chart R a => e x)
      (tangentFirst_eq_id a)
    simpa only [AlgHom.id_apply] using h
  let lin : Chart R a →ₗ[R] Chart R a :=
    { toFun := fun x => (F x).snd
      map_add' := fun x y => by
        change (F (x+y)).snd = (F x).snd + (F y).snd
        rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun r x => by
        change (F (r • x)).snd = r • (F x).snd
        have h := congrArg TrivSqZeroExt.snd
          (map_smul F.toLinearMap r x)
        simpa only [TrivSqZeroExt.snd_smul] using h }
  refine Derivation.mk' lin ?_
  intro x y
  change (F (x*y)).snd = x • (F y).snd + y • (F x).snd
  rw [map_mul, TrivSqZeroExt.snd_mul]
  simp [hFirst, smul_eq_mul, mul_comm]

theorem tangentDerivation_z (a : R) :
    tangentDerivation a (chartZ a) = 4 * chartY a * chartU a := by
  simp [tangentDerivation, tangentChartHom_z, dualZ]

theorem tangentDerivation_u (a : R) :
    tangentDerivation a (chartU a) = 8 * chartY a * chartZ a^3 := by
  simp [tangentDerivation, tangentChartHom_u, dualU]

theorem tangentDerivation_y (a : R) :
    tangentDerivation a (chartY a) =
      2 * chartU a -
        4 * algebraMap R (Chart R a) a * chartZ a^3 := by
  simp [tangentDerivation, tangentChartHom_y, dualY]

end ArithCoh.Parshin.DoubleConicSections
