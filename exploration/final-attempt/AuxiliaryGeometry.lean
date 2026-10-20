import AbcReduction

/-!
# Removing genuine-core packaging from the numerical experiment

The interfaces used by the numerical reduction admit the closed auxiliary model
below. Its groups are singletons and its core relation is the universal relation.
It is deliberately not a model of actual étale or tempered fundamental groups,
and it does not prove `CanLift27` or validate the published IUT construction.

The classical ABC conclusion is unchanged. This experiment shows that, when only
a numerical route to that conclusion is required, the genuine-core parameter can
be avoided. The uniform arithmetic comparison remains an explicit hypothesis.
No unconditional proof of that comparison or of ABC is claimed here.
-/

namespace Iut.FinalAttempt

open Iut.Anabelian Iut.DefectRoute

/-- A closed auxiliary instance for the numerical argument, not genuine geometry. -/
noncomputable def auxiliaryPi1 : EtalePi1Theory.{0} where
  pi1 _ := ProfiniteGrp.of PUnit
  pi1Cover _ := MonoidHom.id _
  pi1Cover_continuous _ := continuous_id
  pi1Cover_isOpenEmbedding _ := Topology.IsOpenEmbedding.id
  HasCore _ _ := True
  hasCore_iff_of_cover _ := Iff.rfl
  excJ := ∅
  hasCore_oncePunctured _ _ := fun _ => True.intro

/-- The matching singleton tempered-group interface. -/
noncomputable def auxiliaryTempered : TemperedPi1Theory auxiliaryPi1 where
  tempPi1 _ := PUnit
  tempPi1Group _ := inferInstance
  tempPi1Topology _ := inferInstance
  tempToEtale _ := MonoidHom.id _
  tempToEtale_continuous _ := continuous_id

/-- A final numerical target with no genuine-fundamental-group or core premise.
The remaining hypothesis is exactly the uniform selected-witness comparison. -/
def RemainingComparison : Prop :=
  UniformSelectedComparison.{0, 0} (T := Tripod.tripodTheory)
    (AG := modelAG auxiliaryPi1) (TG := modelTG auxiliaryPi1 auxiliaryTempered)
    (legendreInputs auxiliaryPi1)

/-- Conditional ABC in the auxiliary model. The arithmetic comparison is unproved. -/
theorem classicalABC_of_remainingComparison (hcomp : RemainingComparison) : ClassicalABC :=
  classicalABC_of_uniformSelectedComparison_legendre auxiliaryPi1 auxiliaryTempered hcomp

end Iut.FinalAttempt
