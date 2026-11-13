import RequestProject.Archimedean.ComplexFibreOriginalPointTwistFrames
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

/-! Degree-one vanishing for the literal total quotient in the original
ordered two-point insertion filtration, including coincident points. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
namespace ArithCoh.Archimedean

private theorem moduleH1_subsingleton_of_shortExact
    {X : Scheme.{0}} (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (U : X.Opens)
    [Subsingleton ((modAb S.X₁).H' 1 U)]
    [Subsingleton ((modAb S.X₃).H' 1 U)] :
    Subsingleton ((modAb S.X₂).H' 1 U) := by
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  haveI : PreservesFiniteLimits F :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf X.ringCatSheaf))
  haveI := ArithCoh.ClosedImmersion.modulesToAb_preservesFiniteColimits X
  have hs : (S.map F).ShortExact := hS.map_of_exact F
  apply subsingleton_of_forall_eq 0
  intro x
  have hfirst (z : (modAb S.X₁).H' 1 U) : z = 0 := Subsingleton.elim _ _
  have hlast (z : (modAb S.X₃).H' 1 U) : z = 0 := Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := CategoryTheory.Abelian.Ext.covariant_sequence_exact₂ _ hs x (hlast _)
  have hy0 : y = 0 := hfirst y
  simpa only [hy0, CategoryTheory.Abelian.Ext.zero_comp] using hy.symm

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual total quotient has zero H¹, from the two original supported
quotient vanishings and their original short exact filtration. -/
theorem complexFibreOriginalPointInsertionFiltration_total_H1_subsingleton
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (L : C.X.Modules) (hL : LocallyRankOne L) :
    Subsingleton ((modAb
      (complexFibreOriginalPointInsertionFiltration C σ p q L).X₂).H' 1 ⊤) := by
  haveI := complexFibreOriginalPointInsertionFiltration_first_H1_subsingleton
    C σ hSmooth p q L hL
  haveI := complexFibreOriginalPointInsertionFiltration_last_H1_subsingleton
    C σ L hL p q
  exact moduleH1_subsingleton_of_shortExact
    (complexFibreOriginalPointInsertionFiltration C σ p q L)
    (complexFibreOriginalPointInsertionFiltration_shortExact C σ p q L) ⊤

end ArithCoh.Archimedean
