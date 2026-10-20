import ActualOriginalAllLogDiagramVerticesLocalizationFields
import Mathlib.FieldTheory.Normal.Defs

/-!
# Genuine rational restriction behind the original core localization

IUT I Example5.1(i),(v); II4.7(i),(iii),4.8. The local prequotient arithmetic
curve acts on its ACTUAL function closure. Its restriction to the SAME global
core function closure is constructed by normality, using the true base-change
coordinate maps. No independent homomorphism to a constant Galois group is used.

Factoring this actual rational restriction through the unramified local curve
group to the pointed GLOBAL core group is the exact EARLIER core-localization
input stated below. Its existence/canonical joint source identity is not asserted
by defining its type. This is not the original Lambda/all-log/Ind3 diagram and
carries no output-region, q-volume comparison or approximation premise.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesLocalizationGroups
open Iut.Anabelian NumberField
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers
open ActualOriginalAllLogDiagramVerticesLocalizationFields

variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.InitialThetaData (genuineAG h27) (genuineTG h27))
variable (S : CoreDescent h27 D) (T : TorsionCoreDescent h27 D S)
variable (J : ∀ w : Index h27 D, LocalCoreBaseChange h27 D w)

/-- Native local automorphism, with its genuinely fixed GLOBAL rational base. -/
def rationalBaseAction (w : Index h27 D) (sigma : CurveGalois h27 D w) :
    letI : Algebra (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
      (localFunctionValue h27 D S T J w).toAlgebra
    FunctionClosure h27 D w ≃ₐ[CoreFunctions h27 D S] FunctionClosure h27 D w := by
  letI : Algebra (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (localFunctionValue h27 D S T J w).toAlgebra
  letI : SMul (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (localFunctionValue h27 D S T J w).toAlgebra.toSMul
  exact { sigma.val.toRingEquiv with
    commutes' := localFunctionValue_fixed h27 D S T J w sigma }

/-- Restrict on the genuine algebraic root closure; existence follows from NORMALITY. -/
def rationalRestriction (w : Index h27 D) (sigma : CurveGalois h27 D w) :
    RationalGalois h27 D S := by
  letI : Algebra (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (localFunctionValue h27 D S T J w).toAlgebra
  letI : SMul (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (localFunctionValue h27 D S T J w).toAlgebra.toSMul
  letI : Algebra (Closure h27 D S) (FunctionClosure h27 D w) :=
    (localClosureValue h27 D S T J w).toAlgebra
  letI : SMul (Closure h27 D S) (FunctionClosure h27 D w) :=
    (localClosureValue h27 D S T J w).toAlgebra.toSMul
  letI : IsScalarTower (CoreFunctions h27 D S) (Closure h27 D S)
      (FunctionClosure h27 D w) :=
    IsScalarTower.of_algebraMap_eq (R := CoreFunctions h27 D S)
      (S := Closure h27 D S) (A := FunctionClosure h27 D w)
      (fun x => (localClosureValue_base h27 D S T J w x).symm)
  exact (rationalBaseAction h27 D S T J w sigma).restrictNormal (Closure h27 D S)

/-- Every actual global algebraic-function value commutes with the derived restriction. -/
theorem rationalRestriction_value (w : Index h27 D) (sigma : CurveGalois h27 D w)
    (x : Closure h27 D S) :
    localClosureValue h27 D S T J w (rationalRestriction h27 D S T J w sigma x) =
      curveAction h27 D w sigma (localClosureValue h27 D S T J w x) := by
  letI : Algebra (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (localFunctionValue h27 D S T J w).toAlgebra
  letI : SMul (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (localFunctionValue h27 D S T J w).toAlgebra.toSMul
  letI : Algebra (Closure h27 D S) (FunctionClosure h27 D w) :=
    (localClosureValue h27 D S T J w).toAlgebra
  letI : SMul (Closure h27 D S) (FunctionClosure h27 D w) :=
    (localClosureValue h27 D S T J w).toAlgebra.toSMul
  letI : IsScalarTower (CoreFunctions h27 D S) (Closure h27 D S)
      (FunctionClosure h27 D w) :=
    IsScalarTower.of_algebraMap_eq (R := CoreFunctions h27 D S)
      (S := Closure h27 D S) (A := FunctionClosure h27 D w)
      (fun x => (localClosureValue_base h27 D S T J w x).symm)
  exact (rationalBaseAction h27 D S T J w sigma).restrictNormal_commutes _ x

/-- The native action already forms a group homomorphism on the genuine fixed rational base. -/
def rationalBaseActionHom (w : Index h27 D) :
    letI : Algebra (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
      (localFunctionValue h27 D S T J w).toAlgebra
    CurveGalois h27 D w →*
      (FunctionClosure h27 D w ≃ₐ[CoreFunctions h27 D S] FunctionClosure h27 D w) := by
  letI : Algebra (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (localFunctionValue h27 D S T J w).toAlgebra
  letI : SMul (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (localFunctionValue h27 D S T J w).toAlgebra.toSMul
  exact { toFun := rationalBaseAction h27 D S T J w
          map_one' := AlgEquiv.ext fun _ => rfl
          map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }

/-- Actual normal restriction preserves the group law; no additional equivariance premise. -/
def rationalRestrictionHom (w : Index h27 D) :
    CurveGalois h27 D w →* RationalGalois h27 D S := by
  letI : Algebra (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (localFunctionValue h27 D S T J w).toAlgebra
  letI : SMul (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (localFunctionValue h27 D S T J w).toAlgebra.toSMul
  letI : Algebra (Closure h27 D S) (FunctionClosure h27 D w) :=
    (localClosureValue h27 D S T J w).toAlgebra
  letI : SMul (Closure h27 D S) (FunctionClosure h27 D w) :=
    (localClosureValue h27 D S T J w).toAlgebra.toSMul
  letI : IsScalarTower (CoreFunctions h27 D S) (Closure h27 D S)
      (FunctionClosure h27 D w) :=
    IsScalarTower.of_algebraMap_eq (R := CoreFunctions h27 D S)
      (S := Closure h27 D S) (A := FunctionClosure h27 D w)
      (fun x => (localClosureValue_base h27 D S T J w x).symm)
  exact (AlgEquiv.restrictNormalHom (Closure h27 D S)).comp
    (rationalBaseActionHom h27 D S T J w)

@[simp] theorem rationalRestrictionHom_apply (w : Index h27 D)
    (sigma : CurveGalois h27 D w) :
    rationalRestrictionHom h27 D S T J w sigma =
      rationalRestriction h27 D S T J w sigma := rfl

/-- Exact source GLOBAL-core factorization, pinned on EVERY genuine local rational lift. -/
def SourceCoreLocalization (w : Index h27 D) :=
  {l : PiEtale h27 D w →* CorePi1 h27 D S // Continuous l ∧
    l.comp (curveQuotient h27 D w) =
      (rationalToCore h27 D S).comp (rationalRestrictionHom h27 D S T J w)}

/-- Any claimed source localization must agree on every true cover point value. -/
theorem sourceCoreLocalization_value (w : Index h27 D)
    (L : SourceCoreLocalization h27 D S T J w) (sigma : CurveGalois h27 D w)
    (X : Cover h27 D S) (t : Fiber h27 D S X) (x : X.curve.A) :
    localClosureValue h27 D S T J w
      (((L.val (curveQuotient h27 D w sigma)).app X t).val x) =
        curveAction h27 D w sigma (localClosureValue h27 D S T J w (t.val x)) := by
  have h := DFunLike.congr_fun L.property.2 sigma
  change L.val (curveQuotient h27 D w sigma) =
    rationalToCore h27 D S (rationalRestriction h27 D S T J w sigma) at h
  rw [h,rationalToCore_value,rationalRestriction_value]


end Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesLocalizationGroups
