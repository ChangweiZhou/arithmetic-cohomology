import RequestProject.Archimedean.ComplexPointInsertion.DistinctPointKernelSwap

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapTotalSequence
open ArithCoh.DRR.Divisor

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
  (p q : Spec (CommRingCat.of ℂ) ⟶ X)
  (hp : p ≫ f = 𝟙 _) (hq : q ≫ f = 𝟙 _) (hne : p ≠ q) (N : X.Modules)

abbrev totalInclusion :=
  (insertionSequence p (twistDown q N)).f ≫ (insertionSequence q N).f

include hp hq hne in
lemma first_annihilates_second_cokernel :
    totalInclusion p q N ≫ cokernel.π (totalInclusion q p N) = 0 := by
  have h : (DistinctPointKernelSwap.swap f p q hp hq hne N).hom ≫
      totalInclusion q p N = totalInclusion p q N :=
    DistinctPointKernelSwap.swap_hom_inclusion f p q hp hq hne N
  rw [← h, Category.assoc, cokernel.condition, Limits.comp_zero]

/-- The original total quotient comparison induced by the actual kernel swap.
Its middle map is the identity on the original module sheaf. -/
def quotientSwap : cokernel (totalInclusion p q N) ≅ cokernel (totalInclusion q p N) where
  hom := cokernel.desc _ (cokernel.π _) (first_annihilates_second_cokernel f p q hp hq hne N)
  inv := cokernel.desc _ (cokernel.π _) (first_annihilates_second_cokernel f q p hq hp hne.symm N)
  hom_inv_id := by apply (cancel_epi (cokernel.π _)).1; simp
  inv_hom_id := by apply (cancel_epi (cokernel.π _)).1; simp

@[reassoc (attr := simp)]
theorem quotientSwap_projection :
    cokernel.π (totalInclusion p q N) ≫ (quotientSwap f p q hp hq hne N).hom =
      cokernel.π (totalInclusion q p N) := by
  exact cokernel.π_desc _ _ _

/-- Actual original cokernel sequences in the two orders form a commuting
isomorphism, with the proved swap at the source and identity on N. -/
def sequenceSwap :
    ShortComplex.cokernelSequence (totalInclusion p q N) ≅
      ShortComplex.cokernelSequence (totalInclusion q p N) :=
  ShortComplex.isoMk (DistinctPointKernelSwap.swap f p q hp hq hne N)
    (Iso.refl N) (quotientSwap f p q hp hq hne N)
    (by simpa only [Iso.refl_hom, Category.comp_id] using
      DistinctPointKernelSwap.swap_hom_inclusion f p q hp hq hne N)
    (by simpa only [Iso.refl_hom, Category.id_comp] using
      (quotientSwap_projection f p q hp hq hne N).symm)

end ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapTotalSequence
