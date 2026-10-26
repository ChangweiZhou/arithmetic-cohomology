import RequestProject.Archimedean.ComplexLineCohomologyFinite
import RequestProject.Archimedean.OrderedFamily.ComplexOrderedQuotient
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointCohomologyInsertion
import RequestProject.RelativeCanonical.DeterminantCocycleCore
import RequestProject.RelativeCanonical.TensorLocalFramesCore

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# The actual insertion-based determinant line carrier

Source candidate. The original pointLambda(E) is retained as a genuine vector
space, associated to a sheaf on Spec C and pulled to the ordered parameter
scheme. It includes the inverse H1 determinant factor. The other factor is
the inverse determinant cocycle of actual rank-r frames of the original
supported ordered quotient. All collision loci are retained.

This constructs a line carrier and its literal quotient transition laws.
Identification with determinant of relative cohomology, its fibre comparison,
and the negative-theta comparison are subsequent obligations.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.Archimedean.OrderedFamily ArithCoh.Archimedean.ComplexPointInsertion

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance orderedDeterminantHasExt : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ))
      AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))

/-- The sheaf associated to the original H0/H1 determinant vector space.
No choice of cohomology basis occurs in this carrier. -/
def originalPointLambdaSheaf (E : (complexFibre C σ).Modules) :
    (Spec (CommRingCat.of ℂ)).Modules :=
  tilde (ModuleCat.of ℂ (pointLambda C σ E))

/-- Finiteness supplies a frame of the actual determinant carrier; the frame
does not replace that carrier by a chosen scalar line in any definition. -/
private def originalPointLambdaSheafFrame (E : (complexFibre C σ).Modules)
    (hE : LocallyRankOne E) :
    originalPointLambdaSheaf C σ E ≅
      SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf := by
  letI : Module.Finite ℂ (pointH C σ E 0) :=
    complexFibre_line_cohomology_finite C σ E hE 0
  letI : Module.Finite ℂ (pointH C σ E 1) :=
    complexFibre_line_cohomology_finite C σ E hE 1
  exact (tilde.functor (CommRingCat.of ℂ)).mapIso
      (ArithCoh.FiniteHermitian.detLineCoordinate
        (Module.finBasis ℂ (pointH C σ E 0))
        (Module.finBasis ℂ (pointH C σ E 1))).toModuleIso ≪≫
    tildeSelf

theorem originalPointLambdaSheaf_locallyRankOne
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E) :
    LocallyRankOne (originalPointLambdaSheaf C σ E) := by
  apply locallyRankOne_of_iso (originalPointLambdaSheafFrame C σ E hE)
  intro x
  refine ⟨⊤, trivial, ⟨?_⟩⟩
  exact (Scheme.Modules.restrictFunctorIsoPullback
      (⊤ : (Spec (CommRingCat.of ℂ)).Opens).ι).app _ ≪≫ pullbackUnitIso _

/-- The constant factor is the actual base pullback of pointLambda(E). -/
def orderedConstantPointLambda (r : ℕ) (E : (complexFibre C σ).Modules) :
    (orderedParameters C σ r).left.Modules :=
  (Scheme.Modules.pullback (orderedParameters C σ r).hom).obj
    (originalPointLambdaSheaf C σ E)

theorem orderedConstantPointLambda_locallyRankOne
    (r : ℕ) (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E) :
    LocallyRankOne (orderedConstantPointLambda C σ r E) :=
  pullback_locallyRankOne _ _ (originalPointLambdaSheaf_locallyRankOne C σ E hE)

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (r : ℕ) (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)

/-- Every selected chart comes from the proved rank of the actual quotient. -/
def orderedQuotientFrameOpen (b : (orderedParameters C σ r).left) :
    (orderedParameters C σ r).left.Opens :=
  (orderedQuotient_locallyRank C σ hSmooth r E hE b).choose

theorem mem_orderedQuotientFrameOpen (b : (orderedParameters C σ r).left) :
    b ∈ orderedQuotientFrameOpen C σ hSmooth r E hE b :=
  (orderedQuotient_locallyRank C σ hSmooth r E hE b).choose_spec.1

def orderedQuotientRankFrame (b : (orderedParameters C σ r).left) :
    ModuleRankFrameOn (orderedQuotient C σ r E)
      (orderedQuotientFrameOpen C σ hSmooth r E hE b) r :=
  (orderedQuotient_locallyRank C σ hSmooth r E hE b).choose_spec.2.some

theorem orderedQuotientFrameOpen_cover :
    (⨆ b, orderedQuotientFrameOpen C σ hSmooth r E hE b) = ⊤ := by
  apply top_unique
  intro b _
  exact Opens.mem_iSup.mpr ⟨b, mem_orderedQuotientFrameOpen C σ hSmooth r E hE b⟩

/-- Determinant of the actual ordered quotient frames. -/
def orderedQuotientDeterminant : (orderedParameters C σ r).left.Modules :=
  determinantLine (orderedQuotientFrameOpen C σ hSmooth r E hE)
    (orderedQuotientRankFrame C σ hSmooth r E hE)

/-- The inverse determinant uses the reversed actual frame transition. -/
def orderedQuotientInverseDeterminant : (orderedParameters C σ r).left.Modules :=
  normalDeterminantLine (orderedQuotientFrameOpen C σ hSmooth r E hE)
    (orderedQuotientRankFrame C σ hSmooth r E hE)

theorem orderedQuotientDeterminant_locallyRankOne :
    LocallyRankOne (orderedQuotientDeterminant C σ hSmooth r E hE) :=
  chartModule_locallyRankOne _ (orderedQuotientFrameOpen_cover C σ hSmooth r E hE)

theorem orderedQuotientInverseDeterminant_locallyRankOne :
    LocallyRankOne (orderedQuotientInverseDeterminant C σ hSmooth r E hE) :=
  chartModule_locallyRankOne _ (orderedQuotientFrameOpen_cover C σ hSmooth r E hE)

theorem orderedQuotient_determinant_inverse_transition
    (i j : (orderedParameters C σ r).left) :
    (determinantCocycle (orderedQuotientFrameOpen C σ hSmooth r E hE)
        (orderedQuotientRankFrame C σ hSmooth r E hE)).transition i j *
      (normalDeterminantCocycle (orderedQuotientFrameOpen C σ hSmooth r E hE)
        (orderedQuotientRankFrame C σ hSmooth r E hE)).transition i j = 1 :=
  determinant_normal_transition _ _ i j

/-- Literal all-subopen coordinates of the inverse quotient determinant. -/
theorem orderedQuotientInverseDeterminant_coordinates
    (i j : (orderedParameters C σ r).left)
    (W : (orderedParameters C σ r).left.Opens)
    (hi : W ≤ orderedQuotientFrameOpen C σ hSmooth r E hE i)
    (hj : W ≤ orderedQuotientFrameOpen C σ hSmooth r E hE j)
    (s : Γ(orderedQuotientInverseDeterminant C σ hSmooth r E hE, W)) :
    chartSections (normalDeterminantCocycle
        (orderedQuotientFrameOpen C σ hSmooth r E hE)
        (orderedQuotientRankFrame C σ hSmooth r E hE)) i hi s =
      (frameTransitionMatrix (orderedQuotientFrameOpen C σ hSmooth r E hE)
        (orderedQuotientRankFrame C σ hSmooth r E hE) j i W hj hi).det *
      chartSections (normalDeterminantCocycle
        (orderedQuotientFrameOpen C σ hSmooth r E hE)
        (orderedQuotientRankFrame C σ hSmooth r E hE)) j hj s := by
  rw [chartSections_transition _ i j (le_inf hi hj) s]
  change ArithCoh.Geom.resO (le_inf hi hj)
      (frameTransitionMatrix _ _ j i _ inf_le_right inf_le_left).det * _ = _
  rw [frameTransitionDet_res]

/-- Insertion-based line carrier on the full ordered parameter scheme.
Its identification with relative cohomology is a separate comparison. -/
def orderedInsertionDeterminantCarrier : (orderedParameters C σ r).left.Modules :=
  sheafTensor (orderedConstantPointLambda C σ r E)
    (orderedQuotientInverseDeterminant C σ hSmooth r E hE)

theorem orderedInsertionDeterminantCarrier_locallyRankOne :
    LocallyRankOne (orderedInsertionDeterminantCarrier C σ hSmooth r E hE) :=
  sheafTensor_locallyRankOne _ _
    (orderedConstantPointLambda_locallyRankOne C σ r E hE)
    (orderedQuotientInverseDeterminant_locallyRankOne C σ hSmooth r E hE)

end ArithCoh.Archimedean.ThetaFamily
