import LocalTemperedNativeCoverPointRestriction
import LocalTemperedNativeCoverDoublePoint
import ActualOriginalThetaResidueConstruction

/-!
# The doubled branch restricts to the original constructed residue

This specializes the proved whole-normalization evaluation identity to the
literal Tate branch and the existing originalPointResidue. The original
nativeCoordinateEquiv supplies the actual characteristic-zero presentation;
no residue marking or compatibility square is assumed.

Draft pending scoped verification.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance low] Classical.propDecidable
open NumberField Iut.Anabelian Iut.Anabelian.Genuine

namespace Iut.SourceFaithful.LocalTemperedNativeCoverMarkedPoint

open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaResidueLocal ActualOriginalThetaResidueConstruction
open LocalSourceBindingNativeDoubleCover LocalTemperedNativeCoverDoublePoint
open LocalTemperedNativeCoverPoint LocalTemperedNativeCoverPointRestriction

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
  (z : rootFiber D htwo (D.V.sectFin w))

include hw in
theorem original_level_pos : 0 < (localCurve h27 D w).level := by
  rw [local_level h27 D w hw]
  have h5 : 5 ≤ D.ℓ := D.prime.five_le
  omega

/-- The actual original covering subgroup satisfies the exact multiplication
condition, from its proved half-period torsion. -/
theorem coverMembership : ∀ P ∈ (doubledCurve h27 D htwo w hw z).M,
    2 • P ∈ (localCurve h27 D w).M := by
  intro P hP
  exact doubledM_two_mem h27 D htwo w hw (D.V.isBadPlace_sectFin hw) z hP

def sourceNativeInclusion :
    (galoisData (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M false).R →ₐ[K h27 D w]
    (galoisData (localCurve h27 D w).E (doubledCurve h27 D htwo w hw z).level
      (doubledCurve h27 D htwo w hw z).M false).R :=
  nativeInclusion (localCurve h27 D w).E rfl (coverMembership h27 D htwo w hw z)

variable (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ)

/-- The old residue is literally evaluation on the same marked division
chart, restricted through its original native-coordinate presentation. -/
theorem originalEvaluation_eq (a : (nativeAffine h27 D w).R) :
    (nativeEvaluation h27 D w htwo hw z j
      (originalPointResidue h27 D w htwo hw z j)).val a =
    nativePointEvaluation (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M (evaluationPoint h27 D htwo w hw z j)
      (by rw [effLevel_local_level h27 D w hw]
          exact ell_smul_evaluationPoint_ne_zero h27 D w htwo hw z j)
      (nativeCoordinateEquiv h27 D w a) := rfl

/-- The actual doubled-cover branch lies above the ORIGINAL previously
constructed rational evaluation, on its entire native normalization ring. -/
theorem doubledEvaluation_restricts_original (a : (nativeAffine h27 D w).R) :
    doubledEvaluation h27 D htwo w hw z tau htau j
      (sourceNativeInclusion h27 D htwo w hw z (nativeCoordinateEquiv h27 D w a)) =
    (nativeEvaluation h27 D w htwo hw z j
      (originalPointResidue h27 D w htwo hw z j)).val a := by
  have hpoint := two_branchPoint h27 D htwo w hw z tau htau j
  have h2 : 2 • branchPoint h27 D htwo w hw z tau j ≠ 0 := by
    rw [hpoint]
    intro he
    exact ell_smul_evaluationPoint_ne_zero h27 D w htwo hw z j (by rw [he, nsmul_zero])
  have hP' : effLevel (localCurve h27 D w).level •
      (2 • branchPoint h27 D htwo w hw z tau j) ≠ 0 := by
    rw [hpoint, effLevel_local_level h27 D w hw]
    exact ell_smul_evaluationPoint_ne_zero h27 D w htwo hw z j
  have he := nativePointEvaluation_double (localCurve h27 D w).E
    (ell := (doubledCurve h27 D htwo w hw z).level)
    (ell' := (localCurve h27 D w).level) rfl (original_level_pos h27 D w hw)
    (coverMembership h27 D htwo w hw z)
    (branchPoint h27 D htwo w hw z tau j)
    (branch_effLevel_ne_zero h27 D htwo w hw z tau htau j) h2 hP'
  rw [originalEvaluation_eq h27 D htwo w hw z j a]
  have hv := congrArg (fun f => f (nativeCoordinateEquiv h27 D w a)) he
  simpa only [AlgHom.comp_apply, hpoint, doubledEvaluation, sourceNativeInclusion] using hv

end Iut.SourceFaithful.LocalTemperedNativeCoverMarkedPoint

#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverMarkedPoint.original_level_pos
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverMarkedPoint.coverMembership
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverMarkedPoint.originalEvaluation_eq
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverMarkedPoint.doubledEvaluation_restricts_original
