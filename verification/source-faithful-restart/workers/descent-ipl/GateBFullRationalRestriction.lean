import GateBLocalRationalCoricAction

/-! Full native rational restriction on the SAME actual global algebraic closure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.GateBFullRationalRestriction
open Iut.Anabelian NumberField CategoryTheory Pi1.Orbifold
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers
open LocalSourceAssemblyOriginalFunctionClosure LocalSourceAssemblyOriginalFunctionAction

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D)
include h27

/-- Native local automorphism, with its genuinely fixed GLOBAL rational base. -/
def rationalBaseAction (w : Index h27 D) (sigma : Genuine.Gal (localCurve h27 D w).E) :
    letI : Algebra (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
      (sourceFunctionValue h27 D S w).toAlgebra
    FunctionClosure h27 D w ≃ₐ[CoreFunctions h27 D S] FunctionClosure h27 D w := by
  letI : Algebra (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (sourceFunctionValue h27 D S w).toAlgebra
  letI : SMul (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (sourceFunctionValue h27 D S w).toAlgebra.toSMul
  exact { sigma.toRingEquiv with
    commutes' := sourceFunctionValue_fixed_all h27 D S w sigma }

/-- Restrict on the genuine algebraic root closure; existence follows from NORMALITY. -/
def rationalRestriction (w : Index h27 D) (sigma : Genuine.Gal (localCurve h27 D w).E) :
    RationalGalois h27 D S := by
  letI : Algebra (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (sourceFunctionValue h27 D S w).toAlgebra
  letI : SMul (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (sourceFunctionValue h27 D S w).toAlgebra.toSMul
  letI : Algebra (Closure h27 D S) (FunctionClosure h27 D w) :=
    (sourceClosureValue h27 D S w).toAlgebra
  letI : SMul (Closure h27 D S) (FunctionClosure h27 D w) :=
    (sourceClosureValue h27 D S w).toAlgebra.toSMul
  letI : IsScalarTower (CoreFunctions h27 D S) (Closure h27 D S)
      (FunctionClosure h27 D w) :=
    IsScalarTower.of_algebraMap_eq (R := CoreFunctions h27 D S)
      (S := Closure h27 D S) (A := FunctionClosure h27 D w)
      (fun x => (sourceClosureValue_base h27 D S w x).symm)
  exact (rationalBaseAction h27 D S w sigma).restrictNormal (Closure h27 D S)

/-- Every actual global algebraic-function value commutes with the derived restriction. -/
theorem rationalRestriction_value (w : Index h27 D) (sigma : Genuine.Gal (localCurve h27 D w).E)
    (x : Closure h27 D S) :
    sourceClosureValue h27 D S w (rationalRestriction h27 D S w sigma x) =
      sigma (sourceClosureValue h27 D S w x) := by
  letI : Algebra (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (sourceFunctionValue h27 D S w).toAlgebra
  letI : SMul (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (sourceFunctionValue h27 D S w).toAlgebra.toSMul
  letI : Algebra (Closure h27 D S) (FunctionClosure h27 D w) :=
    (sourceClosureValue h27 D S w).toAlgebra
  letI : SMul (Closure h27 D S) (FunctionClosure h27 D w) :=
    (sourceClosureValue h27 D S w).toAlgebra.toSMul
  letI : IsScalarTower (CoreFunctions h27 D S) (Closure h27 D S)
      (FunctionClosure h27 D w) :=
    IsScalarTower.of_algebraMap_eq (R := CoreFunctions h27 D S)
      (S := Closure h27 D S) (A := FunctionClosure h27 D w)
      (fun x => (sourceClosureValue_base h27 D S w x).symm)
  exact (rationalBaseAction h27 D S w sigma).restrictNormal_commutes _ x

/-- The native action already forms a group homomorphism on the genuine fixed rational base. -/
def rationalBaseActionHom (w : Index h27 D) :
    letI : Algebra (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
      (sourceFunctionValue h27 D S w).toAlgebra
    Genuine.Gal (localCurve h27 D w).E →*
      (FunctionClosure h27 D w ≃ₐ[CoreFunctions h27 D S] FunctionClosure h27 D w) := by
  letI : Algebra (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (sourceFunctionValue h27 D S w).toAlgebra
  letI : SMul (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (sourceFunctionValue h27 D S w).toAlgebra.toSMul
  exact { toFun := rationalBaseAction h27 D S w
          map_one' := AlgEquiv.ext fun _ => rfl
          map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }

/-- Actual normal restriction preserves the group law; no additional equivariance premise. -/
def rationalRestrictionHom (w : Index h27 D) :
    Genuine.Gal (localCurve h27 D w).E →* RationalGalois h27 D S := by
  letI : Algebra (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (sourceFunctionValue h27 D S w).toAlgebra
  letI : SMul (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (sourceFunctionValue h27 D S w).toAlgebra.toSMul
  letI : Algebra (Closure h27 D S) (FunctionClosure h27 D w) :=
    (sourceClosureValue h27 D S w).toAlgebra
  letI : SMul (Closure h27 D S) (FunctionClosure h27 D w) :=
    (sourceClosureValue h27 D S w).toAlgebra.toSMul
  letI : IsScalarTower (CoreFunctions h27 D S) (Closure h27 D S)
      (FunctionClosure h27 D w) :=
    IsScalarTower.of_algebraMap_eq (R := CoreFunctions h27 D S)
      (S := Closure h27 D S) (A := FunctionClosure h27 D w)
      (fun x => (sourceClosureValue_base h27 D S w x).symm)
  exact (AlgEquiv.restrictNormalHom (Closure h27 D S)).comp
    (rationalBaseActionHom h27 D S w)

@[simp] theorem rationalRestrictionHom_apply (w : Index h27 D)
    (sigma : Genuine.Gal (localCurve h27 D w).E) :
    rationalRestrictionHom h27 D S w sigma =
      rationalRestriction h27 D S w sigma := rfl



end Iut.SourceFaithful.GateBFullRationalRestriction
#print axioms Iut.SourceFaithful.GateBFullRationalRestriction.rationalRestriction_value
#print axioms Iut.SourceFaithful.GateBFullRationalRestriction.rationalRestrictionHom
