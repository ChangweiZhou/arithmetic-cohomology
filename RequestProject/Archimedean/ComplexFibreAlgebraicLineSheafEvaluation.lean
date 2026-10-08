module

public import RequestProject.Archimedean.ComplexFibreOpenAlgebraicLineCoefficients
public import RequestProject.Archimedean.ComplexFibreAdditiveDolbeault

/-!
# The actual algebraic-to-holomorphic evaluation sheaf morphism

Every section on an algebraic open is evaluated on the analytic inverse
image of precisely that open. The coefficient formulas prove holomorphicity,
additivity and restriction naturality, hence produce an actual morphism to
the pushforward of the intrinsic holomorphic coefficient-line sheaf. Its top
component agrees with the checked algebraic map to the global dbar kernel.
No GAGA theorem, bijectivity, metric or finite-dimensionality is assumed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.Projective ArithCoh.Geom
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance algebraicSheafEvaluationPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- An actual algebraic open section determines intrinsic holomorphic
coefficients on the analytic inverse image of its own section domain. -/
def complexFibreOpenAlgebraicLineEvaluation (U : (complexFibre C σ).Opens) :
    Γ(complexLine C σ L, U) →+
      complexFibreOpenHolomorphicLineSubmodule C σ hSmooth L
        (complexFibreAlgebraicOpenPreimage C σ U) := by
  refine
    { toFun := fun s => ⟨⟨fun i z =>
          complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L U s i z.val, ?_⟩, ?_⟩
      map_zero' := ?_
      map_add' := ?_ }
  · refine ⟨?_, ?_⟩
    · intro i
      refine ⟨complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L U s i, ?_, fun _ => rfl⟩
      exact (AnalyticOnNhd.contDiffOn_of_completeSpace
        (complexFibreOpenAlgebraicLineCoefficient_analyticOnNhd C σ hSmooth L U s i)).restrict_scalars ℝ
    · intro i j z hz
      exact complexFibreOpenAlgebraicLineCoefficient_overlap C σ hSmooth L U s i j z hz
  · intro i
    exact ⟨complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L U s i,
      complexFibreOpenAlgebraicLineCoefficient_analyticOnNhd C σ hSmooth L U s i,
      fun _ => rfl⟩
  · apply Subtype.ext
    apply Subtype.ext
    funext i z
    change complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L U 0 i z.val = 0
    rw [complexFibreOpenAlgebraicLineCoefficient_apply C σ hSmooth L U 0 i z.val z.property]
    simp only [complexOpenLineSectionAt, AffineSchemePoint.sectionEvaluation, map_zero]
  · intro s t
    apply Subtype.ext
    apply Subtype.ext
    funext i z
    change complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L U (s + t) i z.val =
      complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L U s i z.val +
        complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L U t i z.val
    rw [complexFibreOpenAlgebraicLineCoefficient_apply C σ hSmooth L U (s + t) i z.val z.property,
      complexFibreOpenAlgebraicLineCoefficient_apply C σ hSmooth L U s i z.val z.property,
      complexFibreOpenAlgebraicLineCoefficient_apply C σ hSmooth L U t i z.val z.property]
    exact complexOpenLineSectionAt_add C σ i.frame s t _ _ _

/-- The open evaluation retains exactly the actual intersection coefficient. -/
theorem complexFibreOpenAlgebraicLineEvaluation_apply
    (U : (complexFibre C σ).Opens) (s : Γ(complexLine C σ L, U))
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L
      (complexFibreAlgebraicOpenPreimage C σ U) i).target) :
    (complexFibreOpenAlgebraicLineEvaluation C σ hSmooth L U s).val.val i ⟨z, hz⟩ =
      complexOpenLineSectionAt C σ i.frame s
        ((complexFibreLineFrameChart C σ hSmooth L i).symm z) hz.2 hz.1.2 :=
  complexFibreOpenAlgebraicLineCoefficient_apply C σ hSmooth L U s i z hz

/-- Evaluation commutes with the genuine restriction maps on both sites. -/
theorem complexFibreOpenAlgebraicLineEvaluation_restrict
    {U U' : (complexFibre C σ).Opens} (h : U' ≤ U)
    (s : Γ(complexLine C σ L, U)) :
    complexFibreOpenAlgebraicLineEvaluation C σ hSmooth L U'
        (resL (complexLine C σ L) h s) =
      complexFibreOpenHolomorphicLineRestrict C σ hSmooth L
        (show complexFibreAlgebraicOpenPreimage C σ U' ≤
          complexFibreAlgebraicOpenPreimage C σ U from fun _ hp => h hp)
        (complexFibreOpenAlgebraicLineEvaluation C σ hSmooth L U s) := by
  apply Subtype.ext
  apply Subtype.ext
  funext i z
  change complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L U'
    (resL (complexLine C σ L) h s) i z.val =
      complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L U s i z.val
  rw [complexFibreOpenAlgebraicLineCoefficient_apply C σ hSmooth L U'
      (resL (complexLine C σ L) h s) i z.val z.property,
    complexFibreOpenAlgebraicLineCoefficient_apply C σ hSmooth L U s i z.val
      ⟨z.property.1, h z.property.2⟩]
  exact complexOpenLineSectionAt_restrict C σ i.frame h s _ _ _

/-- The genuine morphism from the algebraic line sheaf to the pushforward of
its actual intrinsic holomorphic coefficient sheaf. -/
def complexFibreAlgebraicLineSheafEvaluation :
    modAb (complexLine C σ L) ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat (complexFibreAnalytificationMap C σ)).obj
        (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L) := by
  refine ⟨{ app := ?_, naturality := ?_ }⟩
  · intro U
    exact AddCommGrpCat.ofHom
      (complexFibreOpenAlgebraicLineEvaluation C σ hSmooth L U.unop)
  · intro U V h
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    exact complexFibreOpenAlgebraicLineEvaluation_restrict C σ hSmooth L (leOfHom h.unop) s

/-- Each component of the sheaf morphism evaluates the actual frame
coordinate after restricting the section to the intersection of its own
algebraic domain and the frame domain. -/
theorem complexFibreAlgebraicLineSheafEvaluation_apply
    (U : (complexFibre C σ).Opens) (s : Γ(complexLine C σ L, U))
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L
      (complexFibreAlgebraicOpenPreimage C σ U) i).target) :
    ((complexFibreAlgebraicLineSheafEvaluation C σ hSmooth L).val.app (op U) s).val.val
        i ⟨z, hz⟩ =
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
        (complexRationalPointLift C σ (U ⊓ i.frameOpen)
          ((complexFibreLineFrameChart C σ hSmooth L i).symm z) ⟨hz.2, hz.1.2⟩)
        (i.frame.e (U ⊓ i.frameOpen) inf_le_right
          (resL (complexLine C σ L) inf_le_left s)) :=
  complexFibreOpenAlgebraicLineEvaluation_apply C σ hSmooth L U s i z hz

/-- The top component agrees with the previously constructed actual algebraic
map to the global dbar kernel under the checked top-section identification. -/
theorem complexFibreAlgebraicLineSheafEvaluation_top_agrees
    (s : ComplexFibreAlgebraicLineSection C σ L) :
    (complexFibreHolomorphicLineSheaf_topEquiv C σ hSmooth L
      ((complexFibreAlgebraicLineSheafEvaluation C σ hSmooth L).val.app (op ⊤) s)).val =
        (complexFibreAlgebraicLineToDbarKernel C σ L hSmooth s).val := by
  apply Subtype.ext
  funext i z
  change complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L ⊤ s i z.val =
    complexFibreAlgebraicLineCoefficient C σ L hSmooth s i z.val
  rw [complexFibreOpenAlgebraicLineCoefficient_apply C σ hSmooth L ⊤ s i z.val
      ⟨z.property, Set.mem_univ _⟩,
    complexFibreAlgebraicLineCoefficient_apply C σ L hSmooth s i z.val z.property]
  exact complexOpenLineSectionAt_top C σ i.frame s _ _

/-- The same agreement as an equality in the actual dbar kernel, using the
proved equivalence between intrinsic holomorphicity and dbar closedness. -/
theorem complexFibreAlgebraicLineSheafEvaluation_top_toDbarKernel
    (s : ComplexFibreAlgebraicLineSection C σ L) :
    let t := complexFibreHolomorphicLineSheaf_topEquiv C σ hSmooth L
      ((complexFibreAlgebraicLineSheafEvaluation C σ hSmooth L).val.app (op ⊤) s)
    (⟨t.val, (complexFibreGlobalLineDbar_eq_zero_iff_holomorphic
      C σ hSmooth L t.val).mpr t.property⟩ :
        LinearMap.ker (complexFibreGlobalLineDbar C σ hSmooth L)) =
      complexFibreAlgebraicLineToDbarKernel C σ L hSmooth s := by
  apply Subtype.ext
  exact complexFibreAlgebraicLineSheafEvaluation_top_agrees C σ hSmooth L s

end ArithCoh.Archimedean
