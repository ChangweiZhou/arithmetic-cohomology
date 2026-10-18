import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Analysis.Complex.Basic

/-! The support of the original ideal of a complex-valued section contains
exactly that original section among complex-valued sections. This identifies
the geometric off-support condition with distinct original points. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ArithCoh.RelativeCanonical

/-- Complex-valued sections whose underlying points meet are equal as the
original scheme morphisms. The proof uses their actual closed-immersion
pullback and the reduced point scheme, rather than a chosen affine model. -/
theorem geometricComplexSection_eq_of_mem_range {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of ℂ))
    (p q : Spec (CommRingCat.of ℂ) ⟶ X)
    (hp : p ≫ f = 𝟙 _) (hq : q ≫ f = 𝟙 _)
    (hmem : q default ∈ Set.range p) : q = p := by
  letI : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id f p hp
  letI : Surjective (pullback.fst q p) := ⟨by
    intro x
    change x ∈ Set.range (pullback.fst q p)
    rw [Scheme.Pullback.range_fst]
    simpa only [Set.mem_preimage, Subsingleton.elim x default] using hmem⟩
  letI : IsIso (pullback.fst q p) :=
    isIso_of_isClosedImmersion_of_surjective (pullback.fst q p)
  have he : pullback.fst q p = pullback.snd q p := by
    calc
      pullback.fst q p = (pullback.fst q p ≫ q) ≫ f := by rw [Category.assoc, hq, Category.comp_id]
      _ = (pullback.snd q p ≫ p) ≫ f := by rw [pullback.condition]
      _ = pullback.snd q p := by rw [Category.assoc, hp, Category.comp_id]
  apply (cancel_epi (pullback.fst q p)).1
  calc
    pullback.fst q p ≫ q = pullback.snd q p ≫ p := pullback.condition
    _ = pullback.fst q p ≫ p := by rw [← he]

/-- The support of the actual point ideal distinguishes exactly the original
complex-valued point, without an additional separation or support premise. -/
theorem geometricComplexSection_mem_kernel_support_iff {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of ℂ))
    (p q : Spec (CommRingCat.of ℂ) ⟶ X)
    (hp : p ≫ f = 𝟙 _) (hq : q ≫ f = 𝟙 _) :
    q default ∈ p.ker.support ↔ q = p := by
  letI : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id f p hp
  change q default ∈ (p.ker.support : Set X) ↔ q = p
  rw [Scheme.Hom.support_ker, p.isClosedEmbedding.isClosed_range.closure_eq]
  constructor
  · exact geometricComplexSection_eq_of_mem_range f p q hp hq
  · rintro rfl
    exact ⟨default, rfl⟩

end ArithCoh.RelativeCanonical
