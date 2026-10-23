import LocalSourceAssemblyOriginalFunctionAction
import ActualOriginalThetaConstantRestriction

/-! Derive rational restriction from the SAME original source function map.
Algebraic closedness/normality of the original global core closure makes its
image stable under every actual native function-field automorphism fixing the
proved core map. Restriction and continuity follow from the existing exact
restriction theorem. This acts on ALL original global core covers BEFORE the
local inertia quotient. Inertia descent to PiEtale is NOT claimed here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyOriginalRationalRestriction

open Iut.Anabelian NumberField
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers
open LocalSourceAssemblyOriginalFunctionClosure LocalSourceAssemblyOriginalFunctionAction
open ActualOriginalThetaConstantRestriction

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (w : FinitePlace (WholeField D))
include h27
local notation "F" => CoreFunctions h27 D S
local notation "A" => Closure h27 D S
local notation "Ω" => FunctionClosure h27 D w

private abbrev sourceAlgebra : Algebra F Ω := (sourceFunctionValue h27 D S w).toAlgebra

private def closureAlg :
    letI : Algebra F Ω := sourceAlgebra h27 D S w
    A →ₐ[F] Ω := by
  letI : Algebra F Ω := sourceAlgebra h27 D S w
  refine { toRingHom := sourceClosureValue h27 D S w, commutes' := ?_ }
  exact sourceClosureValue_base h27 D S w

/-- Derived continuous full native function-field Galois restriction, without
an arithmetic projection or a desired equivariance square as an input. -/
def rationalRestriction : Genuine.Gal (localCurve h27 D w).E →* RationalGalois h27 D S := by
  letI : Algebra F Ω := sourceAlgebra h27 D S w
  exact restAut (closureAlg h27 D S w) (sourceFunctionValue_fixed_all h27 D S w)

theorem rationalRestriction_value (sigma : Genuine.Gal (localCurve h27 D w).E) (a : A) :
    sourceClosureValue h27 D S w (rationalRestriction h27 D S w sigma a) =
      sigma (sourceClosureValue h27 D S w a) := by
  letI : Algebra F Ω := sourceAlgebra h27 D S w
  exact restAut_spec (closureAlg h27 D S w) (sourceFunctionValue_fixed_all h27 D S w) sigma a

theorem rationalRestriction_continuous : Continuous (rationalRestriction h27 D S w) := by
  letI : Algebra F Ω := sourceAlgebra h27 D S w
  exact restAut_continuous (closureAlg h27 D S w) (sourceFunctionValue_fixed_all h27 D S w)

/-- Action on the ORIGINAL full connected core-cover fibre functor, still
on the native prequotient group. This does not assert inertia is killed. -/
def prequotientCoreMap : Genuine.Gal (localCurve h27 D w).E →* CorePi1 h27 D S :=
  (rationalToCore h27 D S).comp (rationalRestriction h27 D S w)

theorem prequotientCoreMap_continuous : Continuous (prequotientCoreMap h27 D S w) :=
  (rationalToCore_continuous h27 D S).comp (rationalRestriction_continuous h27 D S w)

/-- The full SAME-localization square on EVERY actual global cover point
and EVERY coordinate, with no supplied source-functor action square. -/
theorem prequotientCoreMap_value (sigma : Genuine.Gal (localCurve h27 D w).E)
    (X : Cover h27 D S) (t : Fiber h27 D S X) (x : X.curve.A) :
    sourceClosureValue h27 D S w (((prequotientCoreMap h27 D S w sigma).app X t).val x) =
      sigma (sourceClosureValue h27 D S w (t.val x)) := by
  exact rationalRestriction_value h27 D S w sigma (t.val x)

end Iut.SourceFaithful.LocalSourceAssemblyOriginalRationalRestriction

#print axioms Iut.SourceFaithful.LocalSourceAssemblyOriginalRationalRestriction.rationalRestriction_value
#print axioms Iut.SourceFaithful.LocalSourceAssemblyOriginalRationalRestriction.rationalRestriction_continuous
#print axioms Iut.SourceFaithful.LocalSourceAssemblyOriginalRationalRestriction.prequotientCoreMap_continuous
#print axioms Iut.SourceFaithful.LocalSourceAssemblyOriginalRationalRestriction.prequotientCoreMap_value

