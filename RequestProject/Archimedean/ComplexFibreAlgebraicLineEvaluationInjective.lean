module

public import RequestProject.Archimedean.ComplexFibreAlgebraicLineSheafEvaluation
public import RequestProject.Archimedean.AffineSchemePointDetection

/-!
# Injectivity of actual algebraic line evaluation on every open

Equality of analytic coefficients implies equality of every genuine point
evaluation in every algebraic frame. Smoothness and the Nullstellensatz
detect equality of regular functions on affine subopens. Genuine local
rank-one frames and sheaf separation then detect the original sections.
No GAGA, reducedness, point-detection or injectivity hypothesis is supplied.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.Projective ArithCoh.Geom ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance injectiveLineEvaluationPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Analytic coefficient equality implies equality at every genuine point,
in any specified actual algebraic frame. The chart centered at that point
uses precisely that frame. -/
theorem complexOpenLineSectionAt_eq_of_evaluation_eq
    {U V : (complexFibre C σ).Opens}
    (A : ModuleTrivialOn (complexLine C σ L) V)
    {s t : Γ(complexLine C σ L, U)}
    (h : complexFibreOpenAlgebraicLineEvaluation C σ hSmooth L U s =
      complexFibreOpenAlgebraicLineEvaluation C σ hSmooth L U t)
    (p : ComplexRationalPoint C σ) (hpU : p.val default ∈ U) (hpV : p.val default ∈ V) :
    complexOpenLineSectionAt C σ A s p hpU hpV =
      complexOpenLineSectionAt C σ A t p hpU hpV := by
  let i : ComplexFibreLineFrameChartIndex C σ L := ⟨p, V, A, hpV⟩
  let φ := complexFibreOpenLineFrameChart C σ hSmooth L
    (complexFibreAlgebraicOpenPreimage C σ U) i
  have hp : p ∈ φ.source :=
    ⟨complexFibreLineFrameChart_mem_source C σ hSmooth L i, hpU⟩
  have hz : φ p ∈ φ.target := φ.map_source hp
  have he :
      (complexFibreOpenAlgebraicLineEvaluation C σ hSmooth L U s).val.val i ⟨φ p, hz⟩ =
      (complexFibreOpenAlgebraicLineEvaluation C σ hSmooth L U t).val.val i ⟨φ p, hz⟩ :=
    congrArg (fun q : complexFibreOpenHolomorphicLineSubmodule C σ hSmooth L
      (complexFibreAlgebraicOpenPreimage C σ U) => q.val.val i ⟨φ p, hz⟩) h
  rw [complexFibreOpenAlgebraicLineEvaluation_apply C σ hSmooth L U s i (φ p) hz,
    complexFibreOpenAlgebraicLineEvaluation_apply C σ hSmooth L U t i (φ p) hz] at he
  change complexOpenLineSectionAt C σ A s (φ.symm (φ p)) _ _ =
    complexOpenLineSectionAt C σ A t (φ.symm (φ p)) _ _ at he
  simpa only [φ.left_inv hp] using he

/-- The actual algebraic-to-holomorphic evaluation is injective on every
algebraic open of the smooth complex fibre, for an actual locally rank-one
coefficient sheaf. -/
theorem complexFibreOpenAlgebraicLineEvaluation_injective
    (hL : LocallyRankOne L) (U : (complexFibre C σ).Opens) :
    Function.Injective (complexFibreOpenAlgebraicLineEvaluation C σ hSmooth L U) := by
  classical
  letI := hSmooth
  letI : Smooth (complexFibreMap C σ) :=
    complexFibreMap_smooth C σ (SmoothOfRelativeDimension.smooth 1 (genericFibreMap C))
  intro s t h
  have hlocal (x : U) : ∃ (W : (complexFibre C σ).Opens) (hWU : W ≤ U),
      x.val ∈ W ∧ resL (complexLine C σ L) hWU s = resL (complexLine C σ L) hWU t := by
    obtain ⟨V, hxV, ⟨e⟩⟩ := complexLine_locallyRankOne C σ L hL x.val
    let A := lineCoordinatesOfRestrictionIso e
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWUV⟩ :=
      (complexFibre C σ).isBasis_affineOpens.exists_subset_of_mem_open
        (show x.val ∈ U ⊓ V from ⟨x.property, hxV⟩) (U ⊓ V).isOpen
    have hWU : W ≤ U := hWUV.trans inf_le_left
    have hWV : W ≤ V := hWUV.trans inf_le_right
    refine ⟨W, hWU, hxW, (A.e W hWV).injective ?_⟩
    apply affineSchemePoint_sectionEvaluation_injective (complexFibreMap C σ) W hW
    funext q
    let p := ComplexFibreAffinePoint.toComplexRationalPoint C σ W q
    have hpW : p.val default ∈ W := (q.val default).property
    have he := complexOpenLineSectionAt_eq_of_evaluation_eq C σ hSmooth L A h p
      (hWU hpW) (hWV hpW)
    rw [complexOpenLineSectionAt_eq_evaluated C σ A s p (hWU hpW) (hWV hpW)
      W hWU hWV q rfl,
      complexOpenLineSectionAt_eq_evaluated C σ A t p (hWU hpW) (hWV hpW)
      W hWU hWV q rfl] at he
    exact he
  choose W hWU hxW he using hlocal
  have hcover : U ≤ ⨆ x, W x := by
    intro x hx
    exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  exact TopCat.Sheaf.eq_of_locally_eq'
    ⟨(complexLine C σ L).presheaf, (complexLine C σ L).isSheaf⟩ W U
    (fun x => homOfLE (hWU x)) hcover s t he

end ArithCoh.Archimedean
