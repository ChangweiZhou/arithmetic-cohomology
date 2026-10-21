import LocalSourceAssemblyNativeCoreBaseChange

/-!+# The entire original core function field in its actual native localization

The original constructed core base change, followed by actual coordRingVal,
is injective. Lift fractions ONCE from the SAME original CoreFunctions. Every
image lies in the ORIGINAL local coarse function field and is fixed by its
actual native prequotient group. The constant square is computed using the
ORIGINAL finiteValue coefficient map.

This is generic function-field localization, not a total residue/point
evaluation, not a map into the field of p-adic constants, and not an analytic
theta-chart substitute. No independent function-field embedding is input.
UNVERIFIED; no owner compiler launched.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyCoreFunctionLocalization

open NumberField Iut.Anabelian IntermediateField
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open LocalSourceAssemblyCoricLocalization LocalSourceAssemblyNativeCoreBaseChange
open scoped TensorProduct

section OriginalRealization
variable {k : Type u} [Field k] [CharZero k]

private def realizeValue (X : Orbicurve k) :
    (Genuine.realize X.E X.level X.M X.pm).A →+* Genuine.Ω X.E := by
  classical
  cases X with | @mk E hE n M pm =>
  cases pm <;> exact AffOrbicurve.coordRingVal (Genuine.xG E)

private theorem realizeValue_injective (X : Orbicurve k) : Function.Injective (realizeValue X) := by
  classical
  cases X with | @mk E hE n M pm =>
  cases pm <;> exact AffOrbicurve.coordRingVal_injective (Genuine.xG E)

private theorem realizeValue_constants (X : Orbicurve k) (a : k) :
    realizeValue X (algebraMap k (Genuine.realize X.E X.level X.M X.pm).A a) =
      algebraMap k (Genuine.Ω X.E) a := by
  classical
  cases X with | @mk E hE n M pm =>
  cases pm <;> rfl

private theorem realizeValue_mem (X : Orbicurve k)
    (r : (Genuine.realize X.E X.level X.M X.pm).A) :
    realizeValue X r ∈ Genuine.coarseField X.E X.level X.M X.pm := by
  classical
  cases X with | @mk E hE n M pm =>
  cases pm <;> exact r.val.property

end OriginalRealization

section TensorConstants
variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra A C]

private theorem tensorScalar (b : A ⊗[R] B ≃ₐ[A] C) (a : R) :
    b (1 ⊗ₜ[R] algebraMap R B a) = algebraMap A C (algebraMap R A a) := by
  rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
  exact b.commutes (algebraMap R A a)

end TensorConstants

/-- The literal original generic local function closure, with no new carrier. -/
abbrev NativeFunctionClosure (D : Iut.InitialThetaData.{u})
    (w : FinitePlace (WholeField D)) : Type u :=
  Genuine.Ω ((originalLocalCore D w).E)

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (w : FinitePlace (WholeField D))
include h27
local notation "Kw" => Iut.localCompletion (D.V.sectFin w)
local notation "Ω" => NativeFunctionClosure D w

local instance : Algebra (WholeField D) Kw := (finiteValue D w).toAlgebra
local instance : SMul (WholeField D) Kw := (finiteValue D w).toAlgebra.toSMul
local instance : Module (WholeField D) Kw := (finiteValue D w).toAlgebra.toModule

private theorem globalCoordinate_injective : Function.Injective
    (globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w)) := by
  letI : Module.Free (WholeField D) S.core.A := Module.Free.of_divisionRing _ _
  letI : Module.Flat (WholeField D) S.core.A := Module.Flat.of_free
  intro a b hab
  change coreCoordinateBaseChange h27 D S w (1 ⊗ₜ[WholeField D] a) =
    coreCoordinateBaseChange h27 D S w (1 ⊗ₜ[WholeField D] b) at hab
  have ht := (coreCoordinateBaseChange h27 D S w).injective hab
  exact Algebra.TensorProduct.includeRight_injective (finiteValue D w).injective ht

private theorem globalCoordinate_constants (a : WholeField D) :
    globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w)
        (algebraMap (WholeField D) S.core.A a) =
      algebraMap Kw (LocalCoreRing D w) (finiteValue D w a) := by
  change coreCoordinateBaseChange h27 D S w
      (1 ⊗ₜ[WholeField D] algebraMap (WholeField D) S.core.A a) = _
  exact tensorScalar (coreCoordinateBaseChange h27 D S w) a

private def coordinateValue : S.core.A →+* Ω :=
  (realizeValue (originalLocalCore D w)).comp
    (globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w))

private theorem coordinateValue_injective : Function.Injective (coordinateValue h27 D S w) := by
  intro a b h
  apply globalCoordinate_injective h27 D S w
  exact realizeValue_injective (originalLocalCore D w) h

/-- The WHOLE same original rational-function field in the actual native
generic function closure; no point evaluation or independent map is assumed. -/
def functionValue : CoreFunctions h27 D S →+* Ω :=
  IsFractionRing.lift (A := S.core.A) (g := coordinateValue h27 D S w)
    (coordinateValue_injective h27 D S w)

theorem functionValue_coordinate (a : S.core.A) :
    functionValue h27 D S w (algebraMap S.core.A (CoreFunctions h27 D S) a) =
      coordinateValue h27 D S w a :=
  IsFractionRing.lift_algebraMap (g := coordinateValue h27 D S w)
    (coordinateValue_injective h27 D S w) a

theorem functionValue_constants (a : WholeField D) :
    functionValue h27 D S w (algebraMap (WholeField D) (CoreFunctions h27 D S) a) =
      algebraMap Kw Ω (finiteValue D w a) := by
  rw [IsScalarTower.algebraMap_apply (WholeField D) S.core.A (CoreFunctions h27 D S),
    functionValue_coordinate]
  change realizeValue (originalLocalCore D w)
    (globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w)
      (algebraMap (WholeField D) S.core.A a)) = _
  rw [globalCoordinate_constants, realizeValue_constants]

/-- EVERY original global rational function lands in the actual local coarse
field, not just its polynomial numerator and denominator. -/
theorem functionValue_mem (f : CoreFunctions h27 D S) :
    functionValue h27 D S w f ∈ Genuine.coarseField
      (originalLocalCore D w).E (originalLocalCore D w).level
      (originalLocalCore D w).M (originalLocalCore D w).pm := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := S.core.A) f
  rw [map_div₀, functionValue_coordinate, functionValue_coordinate]
  exact div_mem (realizeValue_mem (originalLocalCore D w) _)
    (realizeValue_mem (originalLocalCore D w) _)

/-- The same localization with codomain the literal ORIGINAL local coarse field. -/
def functionLocalization : CoreFunctions h27 D S →+*
    Genuine.coarseField (originalLocalCore D w).E (originalLocalCore D w).level
      (originalLocalCore D w).M (originalLocalCore D w).pm :=
  (functionValue h27 D S w).codRestrict _ (functionValue_mem h27 D S w)

/-- The actual original prequotient curve group fixes the localized global
functions. No independent source action or replacement covering group. -/
theorem functionValue_fixed
    (sigma : Genuine.Hgp (originalLocalCore D w).E (originalLocalCore D w).level
      (originalLocalCore D w).M (originalLocalCore D w).pm)
    (f : CoreFunctions h27 D S) : sigma.val (functionValue h27 D S w f) =
      functionValue h27 D S w f := by
  have hs : Genuine.galEquiv (originalLocalCore D w).E sigma.val ∈
      Genuine.fullSub (originalLocalCore D w).E (originalLocalCore D w).level
        (originalLocalCore D w).M (originalLocalCore D w).pm := by
    change Genuine.galHom (originalLocalCore D w).E
      (Genuine.galEquiv (originalLocalCore D w).E sigma.val) ∈
        Genuine.Hgp (originalLocalCore D w).E (originalLocalCore D w).level
          (originalLocalCore D w).M (originalLocalCore D w).pm
    simpa only [Genuine.galHom_galEquiv] using sigma.property
  have he := (IntermediateField.mem_fixedField_iff
    (Genuine.fullSub (originalLocalCore D w).E (originalLocalCore D w).level
      (originalLocalCore D w).M (originalLocalCore D w).pm) _).mp
        (functionValue_mem h27 D S w f) (Genuine.galEquiv (originalLocalCore D w).E sigma.val) hs
  simpa only [Genuine.galEquiv_apply] using he

end Iut.SourceFaithful.LocalSourceAssemblyCoreFunctionLocalization

#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreFunctionLocalization.functionValue_coordinate
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreFunctionLocalization.functionValue_constants
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreFunctionLocalization.functionValue_mem
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreFunctionLocalization.functionLocalization
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreFunctionLocalization.functionValue_fixed
