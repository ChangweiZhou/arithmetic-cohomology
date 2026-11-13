import RequestProject.Archimedean.OrderedFamily.OrderedEvaluationRankFrames
import RequestProject.Archimedean.OrderedFamily.IntrinsicExteriorComparison

/-!
# The actual ordered evaluation determinant section

The existing sheaf exterior functor is applied to the original evaluation.
Both determinant objects are proved to be line bundles by the existing
intrinsic-exterior/determinant-cocycle comparison and the actual equal-rank
frames. Thus the constructed arrow det(H0(E) tensor O) -> det(Q_r) is the
usual determinant section, equivalently a section of the inverse evaluation
complex determinant line. Its definition makes no frame choice.

Here E is the actual complex pullback of L and r is its actual H0 finrank.
No H1(E)=0, degree/genus formula, theta identification, or norm descent is
claimed by this local-freeness and section construction.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.Mumford.OriginalConormal
namespace ArithCoh.Archimedean.OrderedFamily

/-- Apply the existing intrinsic determinant comparison to genuine covering
frames. Local line triviality is furnished by the actual determinant cocycle. -/
theorem determinant_locallyRankOne_of_frames
    {X : Scheme} {F : X.Modules} {n : ℕ} {ι : Type}
    (U : ι → X.Opens) (A : ∀ i, ModuleRankFrameOn F (U i) n)
    (hU : iSup U = ⊤) : LocallyRankOne (Scheme.Modules.det n F) := by
  apply locallyRankOne_of_iso (determinantLineIntrinsicExteriorIso U A hU)
  intro x
  have hx : x ∈ iSup U := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨U i, hi, ⟨chartRestrictIso (determinantCocycle U A) i⟩⟩

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (L : C.X.Modules) (hL : LocallyRankOne L)

include hSmooth hL in
/-- The source determinant is genuinely a line bundle at the actual H0 rank. -/
theorem descendedEvaluationSourceDet_locallyRankOne :
    LocallyRankOne (Scheme.Modules.det (descendedEvaluationRank C σ L)
      (orderedEvaluationSource C σ (descendedEvaluationRank C σ L)
        (complexLine C σ L))) := by
  exact determinant_locallyRankOne_of_frames
    (fun _ : Unit => (⊤ : (descendedEvaluationBase C σ L).Opens))
    (fun _ => descendedEvaluationSourceFrame C σ hSmooth L hL) (by simp)

include hSmooth hL in
/-- The quotient determinant is genuinely a line bundle, also at collisions. -/
theorem descendedEvaluationQuotientDet_locallyRankOne :
    LocallyRankOne (Scheme.Modules.det (descendedEvaluationRank C σ L)
      (orderedQuotient C σ (descendedEvaluationRank C σ L)
        (complexLine C σ L))) :=
  determinant_locallyRankOne_of_frames
    (descendedEvaluationCover C σ hSmooth L hL)
    (descendedEvaluationQuotientFrame C σ hSmooth L hL)
    (descendedEvaluationCover_iSup C σ hSmooth L hL)

/-- The actual determinant section in its canonical line-morphism form.
Local frames certify the two line objects but are absent from this definition. -/
def orderedEvaluationDeterminantSection :
    Scheme.Modules.det (descendedEvaluationRank C σ L)
      (orderedEvaluationSource C σ (descendedEvaluationRank C σ L) (complexLine C σ L)) ⟶
    Scheme.Modules.det (descendedEvaluationRank C σ L)
      (orderedQuotient C σ (descendedEvaluationRank C σ L) (complexLine C σ L)) :=
  descendedOrderedEvaluationExterior C σ L

/-- The section is exactly the exterior functor applied to original evaluation. -/
theorem orderedEvaluationDeterminantSection_eq :
    orderedEvaluationDeterminantSection C σ L =
      (Scheme.Modules.exteriorPower (descendedEvaluationBase C σ L)
        (descendedEvaluationRank C σ L)).map
        (orderedEvaluation C σ (descendedEvaluationRank C σ L) (complexLine C σ L)) := rfl

end ArithCoh.Archimedean.OrderedFamily
