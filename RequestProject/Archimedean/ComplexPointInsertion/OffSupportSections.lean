import Mathlib.Algebra.Category.Grp.Zero
import RequestProject.DRR.Divisor.InsertionKernel
import RequestProject.RelativeCanonical.GeometricComplexSectionSupport

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace ArithCoh.Archimedean.ComplexPointInsertion.OffSupportSections
open ArithCoh.DRR.Divisor

 theorem sections_subsingleton_of_empty {X : Scheme} (M : X.Modules)
    (U : X.Opens) (hU : U = ⊥) : Subsingleton Γ(M, U) := by
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  exact AddCommGrpCat.subsingleton_of_isZero (F.isTerminalOfEqEmpty hU).isZero

 theorem quotient_sections_subsingleton {X D : Scheme} (q : D ⟶ X)
    (N : X.Modules) (U : X.Opens) (hU : q ⁻¹ᵁ U = ⊥) :
    Subsingleton Γ(restrictQuot q N, U) := by
  exact sections_subsingleton_of_empty ((Scheme.Modules.pullback q).obj N) _ hU

def complementOpen {X D : Scheme} (q : D ⟶ X) [IsClosedImmersion q] : X.Opens :=
  ⟨(Set.range q)ᶜ, q.isClosedEmbedding.isClosed_range.isOpen_compl⟩

 theorem preimage_complement_image_empty {X D : Scheme} (q : D ⟶ X)
    [IsClosedImmersion q] (V : (complementOpen q).toScheme.Opens) :
    q ⁻¹ᵁ ((complementOpen q).ι ''ᵁ V) = ⊥ := by
  ext x
  constructor
  · intro hx
    have h := (complementOpen q).ι_image_le V hx
    exact (h ⟨x, rfl⟩).elim
  · intro hx
    exact False.elim hx

 theorem range_subset_complement {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of ℂ))
    (p q : Spec (CommRingCat.of ℂ) ⟶ X)
    (hp : p ≫ f = 𝟙 _) (hq : q ≫ f = 𝟙 _) (hne : p ≠ q)
    [IsClosedImmersion q] : Set.range p ⊆ Set.range (complementOpen q).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩ hmem
  apply hne
  apply ArithCoh.RelativeCanonical.geometricComplexSection_eq_of_mem_range f q p hq hp
  simpa only [Subsingleton.elim x default] using hmem

end ArithCoh.Archimedean.ComplexPointInsertion.OffSupportSections
