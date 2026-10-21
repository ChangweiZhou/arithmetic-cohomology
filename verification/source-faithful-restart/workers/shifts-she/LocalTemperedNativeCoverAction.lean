import LocalTemperedNativeCoverPoint
import LocalTemperedNativeCoverTempered
import LocalTemperedRationalPoint
import LocalTemperedConstructedPath
import LocalTemperedPathSection
import Pi1.Orbifold.Smooth

/-!
# Actual rational-point action on an original native covering curve

The point is constructed by the marked division chart at P. The full Galois
action uses the original TempObj category and its actual extending valuation.
An unmarked path to the original generic endpoint is constructed from the
proved corrected-ball theorem, rather than supplied as a path premise.

Draft pending scoped verification. No arithmetic section identity, canonical
theta-germ comparison, or image in a different cover subgroup is asserted here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance low] Classical.propDecidable
universe u
open CategoryTheory Pi1.Orbifold TemperedFundamentalGroups
open Iut.Anabelian.Genuine

namespace Iut.SourceFaithful.LocalTemperedNativeCoverAction

variable {k : Type u} [Field k] [CharZero k]
  (E : WeierstrassCurve k) [E.IsElliptic] (ell : ℕ)
  (M : AddSubgroup E.toAffine.Point)
  (P : E.toAffine.Point) (hP : effLevel ell • P ≠ 0)
  {Ωp : Type u} [Field Ωp] [Algebra k Ωp]

abbrev pointBaseAlgebra : Algebra (galoisData E ell M false).R k :=
  (LocalTemperedNativeCoverPoint.nativePointEvaluation E ell M P hP).toRingHom.toAlgebra

abbrev pointClosureAlgebra : Algebra (galoisData E ell M false).R Ωp :=
  ((algebraMap k Ωp).comp
    (LocalTemperedNativeCoverPoint.nativePointEvaluation E ell M P hP).toRingHom).toAlgebra

abbrev pointBaseTower :
    letI := pointClosureAlgebra E ell M P hP (Ωp := Ωp)
    IsScalarTower k (galoisData E ell M false).R Ωp := by
  letI := pointClosureAlgebra E ell M P hP (Ωp := Ωp)
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  change algebraMap k Ωp a = algebraMap k Ωp
    (LocalTemperedNativeCoverPoint.nativePointEvaluation E ell M P hP
      (algebraMap k (galoisData E ell M false).R a))
  rw [AlgHom.commutes]
  rfl

abbrev pointClosureTower :
    letI := pointBaseAlgebra E ell M P hP
    letI := pointClosureAlgebra E ell M P hP (Ωp := Ωp)
    IsScalarTower (galoisData E ell M false).R k Ωp := by
  letI := pointBaseAlgebra E ell M P hP
  letI := pointClosureAlgebra E ell M P hP (Ωp := Ωp)
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (O : ValuationSubring k) (V : ValuationSubring Ωp)
  (hV : V.comap (algebraMap k Ωp) = O)

abbrev pointFibre :=
  letI := pointClosureAlgebra E ell M P hP (Ωp := Ωp)
  letI := pointBaseTower E ell M P hP (Ωp := Ωp)
  tempFibre O (galoisData E ell M false).R (galoisData E ell M false).A V hV

variable [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Algebra.IsAlgebraic k Ωp]

/-- The actual whole Galois group acts on the actual covering-curve fibre.
Preservation of V is derived by unique valuation extension. -/
def pointAction : (Ωp ≃ₐ[k] Ωp) →* FibreAut (pointFibre E ell M P hP O V hV) := by
  letI := pointBaseAlgebra E ell M P hP
  letI := pointClosureAlgebra E ell M P hP (Ωp := Ωp)
  letI := pointBaseTower E ell M P hP (Ωp := Ωp)
  letI := pointClosureTower E ell M P hP (Ωp := Ωp)
  exact LocalTemperedRationalPoint.rationalAction O
    (galoisData E ell M false).R (galoisData E ell M false).A V hV

theorem pointAction_continuous :
    Continuous (pointAction E ell M P hP O V hV) := by
  letI := pointBaseAlgebra E ell M P hP
  letI := pointClosureAlgebra E ell M P hP (Ωp := Ωp)
  letI := pointBaseTower E ell M P hP (Ωp := Ωp)
  letI := pointClosureTower E ell M P hP (Ωp := Ωp)
  exact LocalTemperedRationalPoint.rationalAction_continuous O
    (galoisData E ell M false).R (galoisData E ell M false).A V hV

variable [IsSepClosed Ωp] [PerfectField (IsLocalRing.ResidueField O)]

local instance originalGenericAlgebra :
    Algebra (galoisData E ell M false).R (orbifold E ell M false).Ω :=
  LocalTemperedNativeCoverTempered.nativeAmbientAlgebra E ell M

local instance originalGenericTower :
    IsScalarTower k (galoisData E ell M false).R (orbifold E ell M false).Ω :=
  LocalTemperedNativeCoverTempered.nativeBaseTower E ell M

/-- The original finite-type smooth curve and actual mixed-characteristic DVR
conditions construct the path; no compatible-family or path input is added. -/
theorem pointPath_nonempty (p : ℕ) (hp : p.Prime)
    (hpm : (p : O) ∈ IsLocalRing.maximalIdeal O) :
    Nonempty (pointFibre E ell M P hP O V hV ≅
      tempFibre O (galoisData E ell M false).R (galoisData E ell M false).A
        ((orbifold E ell M false).V O) ((orbifold E ell M false).V_comap O)) := by
  letI := pointClosureAlgebra E ell M P hP (Ωp := Ωp)
  letI := pointBaseTower E ell M P hP (Ωp := Ωp)
  exact LocalTemperedConstructedPath.nonempty_orbifoldEndpointIso
    (Ω₀ := Ωp) (Ω₁ := Ω E)
    (R := (galoisData E ell M false).R) (A := (galoisData E ell M false).A)
    V hV ((orbifold E ell M false).V O) ((orbifold E ell M false).V_comap O)
    p hp hpm (galoisData E ell M false).ringKrullDim_R

/-- A whole Galois action on the original generic covering curve, from the
constructed marked rational point and a constructed, unmarked endpoint path.
Neither a path nor an image-membership hypothesis is an input. -/
def genericAction (p : ℕ) (hp : p.Prime)
    (hpm : (p : O) ∈ IsLocalRing.maximalIdeal O) :
    (Ωp ≃ₐ[k] Ωp) →* (orbifold E ell M false).temperedPi1 O :=
  (LocalTemperedPathSection.transport
    (Classical.choice (pointPath_nonempty E ell M P hP O V hV p hp hpm))).comp
      (pointAction E ell M P hP O V hV)

theorem genericAction_continuous (p : ℕ) (hp : p.Prime)
    (hpm : (p : O) ∈ IsLocalRing.maximalIdeal O) :
    Continuous (genericAction E ell M P hP O V hV p hp hpm) :=
  (LocalTemperedPathSection.transport_continuous _).comp
    (pointAction_continuous E ell M P hP O V hV)

end Iut.SourceFaithful.LocalTemperedNativeCoverAction

#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverAction.pointAction
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverAction.pointAction_continuous
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverAction.pointPath_nonempty
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverAction.genericAction
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverAction.genericAction_continuous
