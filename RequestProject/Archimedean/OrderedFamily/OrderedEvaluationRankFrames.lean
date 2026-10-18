import RequestProject.Archimedean.OrderedFamily.OrderedEvaluationExterior

/-!
# Actual equal-rank frames for ordered evaluation

Both ranks are the actual finite dimension of global sections. The source
frame comes from its constructed free-sheaf isomorphism; quotient frames
come from the original iterated-kernel rank theorem, including collisions.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean.OrderedFamily

/-- Section coordinates of a genuine globally free sheaf isomorphism. -/
def globalFreeFrame {X : Scheme} {F : X.Modules} {n : ℕ}
    (e : F ≅ SheafOfModules.free (R := X.ringCatSheaf) (Fin n)) :
    ModuleRankFrameOn F ⊤ n where
  e W _ := (((SheafOfModules.evaluation X.ringCatSheaf (op W)).mapIso e) ≪≫
    freeSheafEvaluationIso X.ringCatSheaf n (op W)).toLinearEquiv
  res W W' hW h s j := by
    have hcoord (V : X.Opens) (t : Γ(F, V)) :
        (((SheafOfModules.evaluation X.ringCatSheaf (op V)).mapIso e) ≪≫
          freeSheafEvaluationIso X.ringCatSheaf n (op V)).toLinearEquiv t j =
        (e.hom ≫ freeSheafProjection X.ringCatSheaf n j).val.app (op V) t := by
      exact ConcreteCategory.congr_hom
        (freeSheafEvaluationIso_projection X.ringCatSheaf n (op V) j)
        (e.hom.val.app _ t)
    exact (hcoord W' _).trans
      ((PresheafOfModules.naturality_apply
        (e.hom ≫ freeSheafProjection X.ringCatSheaf n j).val (homOfLE h).op s).trans
        (congrArg (ArithCoh.Geom.resO h) (hcoord W s).symm))

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (L : C.X.Modules) (hL : LocallyRankOne L)

abbrev descendedEvaluationRank := Module.finrank ℂ (orderedH0 C σ (complexLine C σ L))
abbrev descendedEvaluationBase := (orderedParameters C σ (descendedEvaluationRank C σ L)).left

/-- Constructed source frame of the actual equal-rank evaluation. -/
def descendedEvaluationSourceFrame :
    ModuleRankFrameOn
      (orderedEvaluationSource C σ (descendedEvaluationRank C σ L) (complexLine C σ L))
      ⊤ (descendedEvaluationRank C σ L) := by
  letI := orderedH0_complexLine_finite C σ hSmooth L hL
  exact globalFreeFrame (orderedEvaluationSourceFreeIso C σ _ _)

include hSmooth hL

/-- Actual quotient frame existence on the full parameter scheme. -/
theorem descendedEvaluationQuotientFrames :
    ∀ x : descendedEvaluationBase C σ L,
      ∃ U : (descendedEvaluationBase C σ L).Opens, x ∈ U ∧
        Nonempty (ModuleRankFrameOn
          (orderedQuotient C σ (descendedEvaluationRank C σ L) (complexLine C σ L))
          U (descendedEvaluationRank C σ L)) :=
  orderedQuotient_locallyRank C σ hSmooth _ _ (complexLine_locallyRankOne C σ L hL)

/-- A genuine covering extracted from the proved local quotient frames. -/
def descendedEvaluationCover (x : descendedEvaluationBase C σ L) :
    (descendedEvaluationBase C σ L).Opens :=
  (descendedEvaluationQuotientFrames C σ hSmooth L hL x).choose

theorem descendedEvaluationCover_mem (x : descendedEvaluationBase C σ L) :
    x ∈ descendedEvaluationCover C σ hSmooth L hL x :=
  (descendedEvaluationQuotientFrames C σ hSmooth L hL x).choose_spec.1

theorem descendedEvaluationCover_iSup :
    iSup (descendedEvaluationCover C σ hSmooth L hL) = ⊤ := by
  apply top_unique
  intro x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr
    ⟨x, descendedEvaluationCover_mem C σ hSmooth L hL x⟩

/-- The chosen local quotient frames are witnesses of the actual rank theorem. -/
def descendedEvaluationQuotientFrame (x : descendedEvaluationBase C σ L) :
    ModuleRankFrameOn
      (orderedQuotient C σ (descendedEvaluationRank C σ L) (complexLine C σ L))
      (descendedEvaluationCover C σ hSmooth L hL x) (descendedEvaluationRank C σ L) :=
  (descendedEvaluationQuotientFrames C σ hSmooth L hL x).choose_spec.2.some

end ArithCoh.Archimedean.OrderedFamily
