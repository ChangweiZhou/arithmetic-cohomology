import LocalTemperedNativeCoverDoublePoint
import LocalTemperedNativeCoverAction
import LocalTemperedNativeCoverOriginal
import LocalSourceBindingNativeScheme
import LocalSourceBindingGraphPoints

/-!
# The literal doubled branch acts inside the actual doubled graph subgroup

The source action is the actual rational branch action transported along a
constructed full tempered path. Its map to the original curve is the proved
original cover map. Thus its etale image is in the original doubled cover.
Compactness of the SAME native GK proves graph-kernel membership. Neither
containment is a premise. Arithmetic normalization and canonical EtTh/root
marking remain distinct comparisons, not asserted here.

Draft pending scoped verification.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance low] Classical.propDecidable
open CategoryTheory NumberField Iut.Anabelian TemperedFundamentalGroups

namespace Iut.SourceFaithful.LocalTemperedNativeCoverDoubleAction

open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open LocalSourceBindingNativeDoubleCover LocalSourceBindingNativeScheme
open LocalTemperedNativeCoverDoublePoint

universe u
/-- The actual original presentation identification, with its original group
operations and topology; no model or point is replaced. -/
def originalNativeEquiv {k : Type u} [Field k] [hchar : CharZero k]
    (X : Orbicurve k) (hX : X.pm = false) :
    X.temperedPi1 ≃ₜ* (Genuine.orbifold X.E X.level X.M false).canonicalTemperedPi1 := by
  cases X with | @mk E hE ell M pm =>
  change pm = false at hX
  subst pm
  exact LocalTemperedNativeCoverOriginal.presentationEquiv
    (Orbicurve.temperedPresentation_of_charZero
      ({ E := E, level := ell, M := M, pm := false } : Orbicurve k))

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ)

local instance completionClosureAlgebra :
    Algebra (K h27 D w) (LocalTemperedNativePoint.Closure h27 D w) :=
  (ActualLocalFieldRealization.completionEmbedding
    (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).toAlgebra

local instance completionClosureAlgebraic :
    Algebra.IsAlgebraic (K h27 D w) (LocalTemperedNativePoint.Closure h27 D w) :=
  ActualOriginalThetaNativeConstants.constants_isAlgebraic h27 D w

/-- Continuity of the SAME native automorphisms after retaining the abstract
completion as scalar field. Each finite extension is fixed by fixing its
finite basis in the original native GK topology. -/
theorem nativeAut_continuous : Continuous (LocalTemperedNativePoint.nativeAut h27 D w) := by
  classical
  refine continuous_of_continuousAt_one (LocalTemperedNativePoint.nativeAut h27 D w) ?_
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨F, hF, hFU⟩ := (krullTopology_mem_nhds_one_iff
    (K h27 D w) (LocalTemperedNativePoint.Closure h27 D w) U).mp hU
  letI := hF
  letI : Module.Free (K h27 D w) F :=
    Module.Free.of_divisionRing (K h27 D w) F
  let b := Module.finBasis (K h27 D w) F
  let T : Set (GK h27 D w) := ⋂ i, {sigma |
    galoisAction h27 D w sigma (b i : LocalTemperedNativePoint.Closure h27 D w) = b i}
  have hT : IsOpen T := isOpen_iInter_of_finite fun i =>
    ActualOriginalThetaResidueFibres.isOpen_value_stabilizer h27 D w _
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (hT.mem_nhds (by
    simp only [T, Set.mem_iInter, Set.mem_setOf_eq]
    intro i
    rfl)) ?_
  intro sigma hsigma
  apply hFU
  have hb : ∀ i, LocalTemperedNativePoint.nativeAut h27 D w sigma
      (b i : LocalTemperedNativePoint.Closure h27 D w) = b i := by
    simp only [T, Set.mem_iInter, Set.mem_setOf_eq] at hsigma
    intro i
    change galoisAction h27 D w sigma (b i : LocalTemperedNativePoint.Closure h27 D w) = b i
    exact hsigma i
  have heq : (LocalTemperedNativePoint.nativeAut h27 D w sigma).toLinearEquiv.toLinearMap.comp
      F.val.toLinearMap = F.val.toLinearMap := by
    apply b.ext
    exact hb
  intro x
  exact congrArg (fun f => f x) heq

/-- The continuous native GK action on the ORIGINAL doubled covering curve,
from the literal branch and the proved full tempered endpoint path. -/
def branchAction : GK h27 D w →* (doubledCurve h27 D htwo w hw z).temperedPi1 := by
  let choice := Iut.Anabelian.AdicCompletion.exists_prime_canonical
    (D.V.sectFin w).maximalIdeal
  let p := choice.choose
  have hp : p.Prime := choice.choose_spec.1
  have hpm : (p : LocalTemperedNativePoint.BaseValuation h27 D w) ∈
      IsLocalRing.maximalIdeal (LocalTemperedNativePoint.BaseValuation h27 D w) :=
    choice.choose_spec.2
  let s := LocalTemperedNativeCoverAction.genericAction
    (localCurve h27 D w).E (doubledCurve h27 D htwo w hw z).level
    (doubledCurve h27 D htwo w hw z).M
    (branchPoint h27 D htwo w hw z tau j)
    (branch_effLevel_ne_zero h27 D htwo w hw z tau htau j)
    (LocalTemperedNativePoint.BaseValuation h27 D w)
    (LocalTemperedNativePoint.pointValuation h27 D w)
    (LocalTemperedNativePoint.pointValuation_comap h27 D w) p hp hpm
  exact (originalNativeEquiv (doubledCurve h27 D htwo w hw z)
      (original_pm_false h27 D w)).symm.toMulEquiv.toMonoidHom.comp
    (s.comp (LocalTemperedNativePoint.nativeAut h27 D w))

theorem branchAction_continuous :
    Continuous (branchAction h27 D htwo w hw z tau htau j) := by
  let choice := Iut.Anabelian.AdicCompletion.exists_prime_canonical
    (D.V.sectFin w).maximalIdeal
  let p := choice.choose
  have hp : p.Prime := choice.choose_spec.1
  have hpm : (p : LocalTemperedNativePoint.BaseValuation h27 D w) ∈
      IsLocalRing.maximalIdeal (LocalTemperedNativePoint.BaseValuation h27 D w) :=
    choice.choose_spec.2
  have hs := LocalTemperedNativeCoverAction.genericAction_continuous
    (localCurve h27 D w).E (doubledCurve h27 D htwo w hw z).level
    (doubledCurve h27 D htwo w hw z).M
    (branchPoint h27 D htwo w hw z tau j)
    (branch_effLevel_ne_zero h27 D htwo w hw z tau htau j)
    (LocalTemperedNativePoint.BaseValuation h27 D w)
    (LocalTemperedNativePoint.pointValuation h27 D w)
    (LocalTemperedNativePoint.pointValuation_comap h27 D w) p hp hpm
  exact (originalNativeEquiv (doubledCurve h27 D htwo w hw z)
    (original_pm_false h27 D w)).symm.continuous.comp
      (hs.comp (nativeAut_continuous h27 D w))

/-- The actual doubled graph subgroup receives the literal branch action.
The displayed inclusion identity pins this to the SAME original covering
action, instead of asserting existence of an unspecified (possibly trivial)
action. Both image-containment facts are proved, not input fields. -/
theorem exists_doubledGraphAction (C : GraphCharacter h27 D w) :
    ∃ f : (doubledCurve h27 D htwo w hw z).temperedPi1 →* PiX h27 D w,
      Continuous f ∧
      (∀ a, tempToEtale h27 D w (f a) =
        doubledEtaleMap h27 D htwo w hw (D.V.isBadPlace_sectFin hw) z
          ((doubledCurve h27 D htwo w hw z).tempToEtale a)) ∧
      ∃ s : GK h27 D w →* doubledGraphSubgroup h27 D htwo w hw
          (D.V.isBadPlace_sectFin hw) z C,
        Continuous s ∧
        (C.character.ker.subtype.comp
          (doubledGraphSubgroup h27 D htwo w hw
            (D.V.isBadPlace_sectFin hw) z C).subtype).comp s =
          f.comp (branchAction h27 D htwo w hw z tau htau j) := by
  obtain ⟨f, hf, hopen, hcmp⟩ :=
    LocalTemperedNativeCoverOriginal.exists_originalCoverMap
      (doubledCover h27 D htwo w hw (D.V.isBadPlace_sectFin hw) z)
      (original_pm_false h27 D w) (original_pm_false h27 D w)
  let t := f.comp (branchAction h27 D htwo w hw z tau htau j)
  have ht : Continuous t := hf.comp (branchAction_continuous h27 D htwo w hw z tau htau j)
  let y := LocalSourceBindingGraphPoints.graphLift h27 D w C t ht
  have hy : ∀ sigma, y sigma ∈ doubledGraphSubgroup h27 D htwo w hw
      (D.V.isBadPlace_sectFin hw) z C := by
    intro sigma
    exact ⟨(doubledCurve h27 D htwo w hw z).tempToEtale
      (branchAction h27 D htwo w hw z tau htau j sigma), (hcmp _).symm⟩
  let s := y.codRestrict (doubledGraphSubgroup h27 D htwo w hw
    (D.V.isBadPlace_sectFin hw) z C) hy
  refine ⟨f, hf, hcmp, s, ?_, rfl⟩
  exact (LocalSourceBindingGraphPoints.graphLift_continuous h27 D w C t ht).subtype_mk _

end Iut.SourceFaithful.LocalTemperedNativeCoverDoubleAction

#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoubleAction.originalNativeEquiv
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoubleAction.nativeAut_continuous
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoubleAction.branchAction
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoubleAction.branchAction_continuous
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoubleAction.exists_doubledGraphAction
