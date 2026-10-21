import LocalSourceAssemblyOriginalFunctionAction

/-!
Gate B1: the actual original global-core localization, BEFORE inertia descent.
The rational restriction is derived from the CONSTRUCTED whole source closure
map and its actual fixed-field action. No TorsionCoreDescent, freely supplied
LocalCoreBaseChange or desired commuting Galois square is an input.
This module is not yet the required PiEtale -> CorePi1 map: its subsequent
inertia/core-cover factorization remains the named B1 closing obligation.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalGateBCoreRestriction
open Iut.Anabelian NumberField CategoryTheory Pi1.Orbifold
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers
open LocalSourceAssemblyOriginalFunctionClosure LocalSourceAssemblyOriginalFunctionAction

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D)
include h27

/-- Native local automorphism, with its genuinely fixed GLOBAL rational base. -/
def rationalBaseAction (w : Index h27 D) (sigma : CurveGalois h27 D w) :
    letI : Algebra (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
      (sourceFunctionValue h27 D S w).toAlgebra
    FunctionClosure h27 D w ≃ₐ[CoreFunctions h27 D S] FunctionClosure h27 D w := by
  letI : Algebra (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (sourceFunctionValue h27 D S w).toAlgebra
  letI : SMul (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (sourceFunctionValue h27 D S w).toAlgebra.toSMul
  exact { sigma.val.toRingEquiv with
    commutes' := sourceFunctionValue_fixed h27 D S w sigma }

/-- Restrict on the genuine algebraic root closure; existence follows from NORMALITY. -/
def rationalRestriction (w : Index h27 D) (sigma : CurveGalois h27 D w) :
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
theorem rationalRestriction_value (w : Index h27 D) (sigma : CurveGalois h27 D w)
    (x : Closure h27 D S) :
    sourceClosureValue h27 D S w (rationalRestriction h27 D S w sigma x) =
      curveAction h27 D w sigma (sourceClosureValue h27 D S w x) := by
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
    CurveGalois h27 D w →*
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
    CurveGalois h27 D w →* RationalGalois h27 D S := by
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
    (sigma : CurveGalois h27 D w) :
    rationalRestrictionHom h27 D S w sigma =
      rationalRestriction h27 D S w sigma := rfl


/-- Actual all-core-cover action before dividing local inertia. -/
def prequotientCoreMap (w : Index h27 D) :
    CurveGalois h27 D w →* CorePi1 h27 D S :=
  (rationalToCore h27 D S).comp (rationalRestrictionHom h27 D S w)

/-- The SAME constructed whole closure map computes the action on EVERY
original core cover and its actual coordinate values. -/
theorem prequotientCoreMap_value (w : Index h27 D) (sigma : CurveGalois h27 D w)
    (X : Cover h27 D S) (t : Fiber h27 D S X) (x : X.curve.A) :
    sourceClosureValue h27 D S w (((prequotientCoreMap h27 D S w sigma).app X t).val x) =
      curveAction h27 D w sigma (sourceClosureValue h27 D S w (t.val x)) := by
  rw [show ((prequotientCoreMap h27 D S w sigma).app X t).val x =
      rationalRestriction h27 D S w sigma (t.val x) from rfl]
  exact rationalRestriction_value h27 D S w sigma (t.val x)

/-- The prequotient source restriction is continuous in the ORIGINAL native
Krull topology and the actual all-cover fiber topology of the global core. -/
theorem prequotientCoreMap_continuous (w : Index h27 D) :
    Continuous (prequotientCoreMap h27 D S w) := by
  classical
  refine FibreAut.continuous_of_stabilizer _ _ fun T => ?_
  let U : Set (CurveGalois h27 D w) := ⋂ t ∈ T, ⋂ x ∈ generators h27 D S t.1,
    {sigma | sigma.val (sourceClosureValue h27 D S w (t.2.val x)) =
      sourceClosureValue h27 D S w (t.2.val x)}
  letI : Algebra.IsAlgebraic (Genuine.baseField (localCurve h27 D w).E)
      (FunctionClosure h27 D w) := inferInstanceAs
    (Algebra.IsAlgebraic (Genuine.baseField (localCurve h27 D w).E)
      (Genuine.Ω (localCurve h27 D w).E))
  letI : Algebra.IsIntegral (Genuine.baseField (localCurve h27 D w).E)
      (FunctionClosure h27 D w) := Algebra.IsAlgebraic.isIntegral
  have hopen (a : FunctionClosure h27 D w) :
      IsOpen {sigma : CurveGalois h27 D w | sigma.val a = a} := by
    have h : IsOpen {sigma : Genuine.Gal (localCurve h27 D w).E | sigma a = a} :=
      stabilizer_isOpen_of_isIntegral a
    exact h.preimage continuous_subtype_val
  have hU : IsOpen U := isOpen_biInter_finset fun t _ =>
    isOpen_biInter_finset fun x _ => hopen _
  refine Filter.mem_of_superset (hU.mem_nhds ?_) ?_
  · simp only [U, Set.mem_iInter, Set.mem_setOf_eq]
    intro t ht x hx
    rfl
  · intro sigma hs t ht
    simp only [U, Set.mem_iInter, Set.mem_setOf_eq] at hs
    apply Subtype.ext
    apply AlgHom.ext_of_adjoin_eq_top (generators_adjoin h27 D S t.1)
    intro x hx
    apply (sourceClosureValue h27 D S w).injective
    rw [prequotientCoreMap_value]
    exact hs t ht x hx

end Iut.SourceFaithful.LocalGateBCoreRestriction
#print axioms Iut.SourceFaithful.LocalGateBCoreRestriction.rationalBaseAction
#print axioms Iut.SourceFaithful.LocalGateBCoreRestriction.rationalRestrictionHom
#print axioms Iut.SourceFaithful.LocalGateBCoreRestriction.rationalRestriction_value
#print axioms Iut.SourceFaithful.LocalGateBCoreRestriction.prequotientCoreMap_value

#print axioms Iut.SourceFaithful.LocalGateBCoreRestriction.prequotientCoreMap_continuous
