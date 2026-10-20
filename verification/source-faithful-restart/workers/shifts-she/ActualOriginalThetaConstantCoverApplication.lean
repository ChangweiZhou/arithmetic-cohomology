import SourceThetaDataCarrier
import ActualOriginalThetaConstantCoverComparison
import ActualOriginalThetaSourceArithmetic
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.ULift

/-!
# Native constant action and the actual arithmetic section square

The only source-point input below is the independently typed finite-constant
relative marking `IsNativeConstantPointed` of the SAME original all-cover path.
The native action computation and arithmetic square are conclusions, not
fields of that marking. Existence of this exact marked path remains the earlier
pointed geometric input (IUT II Remark1.4.1); arbitrary paths are not declared marked.
-/
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
noncomputable section
-- Complete kernel checking before the arithmetic consumer can be exported.
set_option Elab.async false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaConstantCoverApplication
open NumberField CategoryTheory Iut.Anabelian Pi1.Orbifold
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaResidueLocal ActualOriginalThetaResidueFibres ActualOriginalThetaResiduePaths
open ActualOriginalThetaConstantCoverFibres ActualOriginalThetaConstantCoverPath
open ActualOriginalThetaConstantCoverComparison ActualLocalFieldRealization
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)
local instance nativePadic : Algebra ℚ_[ActualNonarchPrimeStrip.prime D w] (K h27 D w) :=
  ActualOriginalThetaConstantCoverPath.nativePadic h27 D w
local instance constantsAlgebra : Algebra (K h27 D w)
    (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
  ActualOriginalThetaConstantCoverPath.constantsAlgebra h27 D w

variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)
variable (S : OriginalPointResidue h27 D w htwo hw z j)
variable (gamma : GeometricPath h27 D w htwo hw z j S)
variable (A : ConstantRestrictionData h27 D w)

/-- Concrete constant action of the actual prequotient decomposition lift,
computed via the existing native Galois comparison on true constant covers. -/
theorem decompositionLift_constant_finite
    (hm : IsNativeConstantPointed h27 D w htwo hw z j S gamma A)
    (F : Type u) [Field F] [Algebra (K h27 D w) F] [FiniteDimensional (K h27 D w) F]
    (e : F →ₐ[K h27 D w] PadicAlgCl (ActualNonarchPrimeStrip.prime D w))
    (sigma : GK h27 D w) (b : F) :
    curveAction h27 D w (decompositionLift h27 D w htwo hw z j S gamma sigma)
      (A.constants h27 D w (e b)) =
      A.constants h27 D w (galoisAction h27 D w sigma (e b)) := by
  have hc := nativeComparison_fixed h27 D w
    (decompositionLift h27 D w htwo hw z j S gamma sigma)
    (genericAction h27 D w htwo hw z j S gamma sigma)
    (decompositionLift_eq h27 D w htwo hw z j S gamma sigma).symm
    (constantCover h27 D w F) (pathPoint h27 D w htwo hw z j S F e gamma)
    (constantElement h27 D w F b) (fun a => constantElement_action h27 D w F a b)
  change _ = curveAction h27 D w (decompositionLift h27 D w htwo hw z j S gamma sigma)
    (pathConstantValue h27 D w htwo hw z j S F e gamma b) at hc
  rw [hm F e b] at hc
  exact hc.symm.trans
    (genericAction_marked_constant h27 D w htwo hw z j S F e gamma A hm sigma b)

/-- The finite-cover marking covers every actual native algebraic constant;
no constant-action premise is added. -/
theorem decompositionLift_constant
    (hm : IsNativeConstantPointed h27 D w htwo hw z j S gamma A)
    (sigma : GK h27 D w) (a : PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :
    curveAction h27 D w (decompositionLift h27 D w htwo hw z j S gamma sigma)
      (A.constants h27 D w a) =
      A.constants h27 D w (galoisAction h27 D w sigma a) := by
  letI : IsScalarTower ℚ_[ActualNonarchPrimeStrip.prime D w] (K h27 D w)
      (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (completionEmbedding (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).commutes x |>.symm
  have ha : IsIntegral (K h27 D w) a :=
    (Algebra.IsIntegral.isIntegral (R := ℚ_[ActualNonarchPrimeStrip.prime D w]) a).tower_top
  let F0 := IntermediateField.adjoin (K h27 D w) {a}
  letI : FiniteDimensional (K h27 D w) F0 := IntermediateField.adjoin.finiteDimensional ha
  letI : Algebra (K h27 D w) (ULift.{u} F0) :=
    ((ULift.ringEquiv : ULift.{u} F0 ≃+* F0).symm.toRingHom.comp
      (algebraMap (K h27 D w) F0)).toAlgebra
  let e0 : ULift.{u} F0 ≃ₗ[K h27 D w] F0 :=
    { ULift.moduleEquiv (R := K h27 D w) (M := F0) with map_smul' := fun _ _ => rfl }
  letI : FiniteDimensional (K h27 D w) (ULift.{u} F0) :=
    Module.Finite.equiv e0.symm
  let e : ULift.{u} F0 →ₐ[K h27 D w] PadicAlgCl (ActualNonarchPrimeStrip.prime D w) :=
    { toRingHom := F0.val.toRingHom.comp ULift.ringEquiv.toRingHom
      commutes' := fun _ => rfl }
  exact decompositionLift_constant_finite h27 D w htwo hw z j S gamma A hm
    (ULift.{u} F0) e sigma (ULift.up ⟨a, IntermediateField.mem_adjoin_simple_self _ a⟩)

/-- The arithmetic section square is DERIVED from the genuine relative
finite-constant pointing, with the actual path-derived lift and unchanged
native comparison. This makes no assertion that an arbitrary gamma is marked. -/
theorem arithmetic_section_square
    (hm : IsNativeConstantPointed h27 D w htwo hw z j S gamma A) :
    (A.etaleProjection h27 D w).comp
      (etaleDecomposition h27 D w htwo hw z j S gamma) = MonoidHom.id _ := by
  exact ActualOriginalThetaSourceArithmetic.arithmetic_square_of_native_constants
    h27 D w A htwo hw z j S gamma
    (decompositionLift h27 D w htwo hw z j S gamma)
    (decompositionLift_eq h27 D w htwo hw z j S gamma)
    (decompositionLift_constant h27 D w htwo hw z j S gamma A hm)

end Iut.SourceFaithful.ActualOriginalThetaConstantCoverApplication

#check @Iut.SourceFaithful.ActualOriginalThetaConstantCoverApplication.arithmetic_section_square
