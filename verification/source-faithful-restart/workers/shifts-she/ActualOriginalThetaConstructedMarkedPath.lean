import ActualOriginalThetaGeometricConnected
import ActualOriginalThetaConstantRestriction

/-!
# Gate A path step with constructed inputs only (no `ArithmeticProjection`)

All inputs of the marked-path theorem are now CONSTRUCTED:

* the original marked residue `S = originalPointResidue` at the exact evaluation point
  (`ActualOriginalThetaResidueConstruction`, via the marked division chart);
* geometric connectedness of the SAME native geometric ring
  (`ActualOriginalThetaGeometricConnected.connectedSpace_geometric`);
* the completion-compatible constant embedding `nativeConstants` and the actual restriction
  `restriction : PiEtale →* GK`, with inertia descent and continuity proved
  (`ActualOriginalThetaConstantRestriction`), packaged as `constructedData` WITHOUT any
  surjectivity field.

Conclusions: for every original root `z` and label `j` there is an actual all-cover geometric
path with the fixed native constant pointing and the arithmetic section square
`restriction ∘ etaleDecomposition gamma = id`.  ÉTALE arithmetic surjectivity of the constructed
restriction is then DERIVED from that section (`restriction_surjective`).

NOT derived here: tempered arithmetic surjectivity (`restriction ∘ tempToEtale` onto `GK`), the
tempered basepoint transport, or any part of Gates B–F.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaConstructedMarkedPath
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaResidueLocal ActualOriginalThetaResiduePaths
open ActualOriginalThetaConstantCoverPath ActualOriginalThetaResidueConstruction
open ActualOriginalThetaNativeConstants ActualOriginalThetaConstantRestriction
open ActualOriginalThetaGeometricConnected

variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)

/-- The constructed constant embedding and restriction, with NO surjectivity premise. -/
def constructedData : ConstantRestrictionData h27 D w :=
  ⟨nativeConstants h27 D w, restriction h27 D w, nativeConstants_preserves h27 D w,
    restriction_continuous h27 D w, restriction_isConstantRestriction h27 D w⟩

theorem constructedData_etaleProjection :
    (constructedData h27 D w).etaleProjection h27 D w = restriction h27 D w := rfl

theorem constructedData_constants :
    (constructedData h27 D w).constants h27 D w = nativeConstants h27 D w := rfl

/-- **Marked path, pointing and arithmetic section square at the exact endpoints, with every
input constructed.** -/
theorem exists_constructed_marked_path (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
    (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ) :
    ∃ gamma : GeometricPath h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j),
      IsNativeConstantPointed h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j)
          gamma (constructedData h27 D w) ∧
        (restriction h27 D w).comp
          (etaleDecomposition h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j)
            gamma) = MonoidHom.id _ :=
  exists_constructed_pointed_arithmetic_path h27 D w (constructedData h27 D w) htwo hw z j

/-- **Étale arithmetic surjectivity, derived from the actual section** (not assumed). -/
theorem restriction_surjective (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
    (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ) :
    Function.Surjective (restriction h27 D w) := by
  obtain ⟨gamma, -, hsq⟩ := exists_constructed_marked_path h27 D w htwo hw z j
  intro sigma
  refine ⟨etaleDecomposition h27 D w htwo hw z j _ gamma sigma, ?_⟩
  exact congrArg (fun f : GK h27 D w →* GK h27 D w => f sigma) hsq

/-- Étale surjectivity at every bad index, using the original root `qrootUnit` and label `0`. -/
theorem restriction_surjective_of_bad (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad) :
    Function.Surjective (restriction h27 D w) :=
  restriction_surjective h27 D w htwo hw ⟨_, qroot_mem_rootFiber D htwo _⟩ 0

end Iut.SourceFaithful.ActualOriginalThetaConstructedMarkedPath

-- Exhaustive scoped named declaration audit.
set_option linter.style.longLine false
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.ArithmeticProjection.toConstantData
#print axioms Iut.SourceFaithful.ActualOriginalThetaConstructedMarkedPath.constructedData
#print axioms Iut.SourceFaithful.ActualOriginalThetaConstructedMarkedPath.exists_constructed_marked_path
#print axioms Iut.SourceFaithful.ActualOriginalThetaConstructedMarkedPath.restriction_surjective
#print axioms Iut.SourceFaithful.ActualOriginalThetaConstructedMarkedPath.restriction_surjective_of_bad
#print axioms Iut.SourceFaithful.ActualOriginalThetaGeometricConnected.connectedSpace_geometric
#print axioms Iut.SourceFaithful.ActualOriginalThetaResidueConstruction.originalPointResidue
#print axioms Iut.SourceFaithful.ActualOriginalThetaConstantRestriction.restriction_isConstantRestriction
