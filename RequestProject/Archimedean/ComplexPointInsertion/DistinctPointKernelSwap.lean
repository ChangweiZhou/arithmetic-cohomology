import RequestProject.Archimedean.ComplexPointInsertion.GenericPairedKernelSwap
import RequestProject.Archimedean.ComplexPointInsertion.OffSupportPullbackTransport
import RequestProject.Archimedean.ComplexPointInsertion.KernelSections

/-! Actual two-order kernel swap for distinct complex sections, preserving the
literal composite insertions into the original module sheaf. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ArithCoh.Archimedean.ComplexPointInsertion.DistinctPointKernelSwap
open ArithCoh.DRR.Divisor OffSupportSections GenericPairedKernelSwap KernelSections

theorem restricted_inclusion_isIso {X D : Scheme} (q : D ⟶ X)
    [IsClosedImmersion q] (N : X.Modules) :
    IsIso ((Scheme.Modules.restrictFunctor (complementOpen q).ι).map
      (insertionSequence q N).f) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  letI := quotient_sections_subsingleton q N ((complementOpen q).ι ''ᵁ V)
    (preimage_complement_image_empty q V)
  change IsIso ((kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app N)).app _)
  exact @kernel_inclusion_app_isIso X _ _ _ _
    (quotient_sections_subsingleton q N _ (preimage_complement_image_empty q V))

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
  (p q : Spec (CommRingCat.of ℂ) ⟶ X)
  (hp : p ≫ f = 𝟙 _) (hq : q ≫ f = 𝟙 _) (hne : p ≠ q) (N : X.Modules)

include hp hq hne in
theorem crossRestriction_isIso : IsIso (crossRestriction p q N) := by
  letI : IsClosedImmersion q := isClosedImmersion_of_comp_eq_id f q hq
  letI := restricted_inclusion_isIso q N
  letI := pullback_isIso_of_restrict_isIso (complementOpen q) p
    (range_subset_complement f p q hp hq hne) (insertionSequence q N).f
  change IsIso ((Scheme.Modules.pushforward p).map
    ((Scheme.Modules.pullback p).map (insertionSequence q N).f))
  infer_instance

/-- The actual adjacent-point swap, with both cross-restriction conditions proved
from distinct original complex sections. -/
def swap : twistDown p (twistDown q N) ≅ twistDown q (twistDown p N) := by
  letI := crossRestriction_isIso f p q hp hq hne N
  letI := crossRestriction_isIso f q p hq hp hne.symm N
  exact twistDownSwap p q N

@[reassoc (attr := simp)]
theorem swap_hom_inclusion :
    (swap f p q hp hq hne N).hom ≫ (insertionSequence q (twistDown p N)).f ≫
      (insertionSequence p N).f =
    (insertionSequence p (twistDown q N)).f ≫ (insertionSequence q N).f := by
  letI := crossRestriction_isIso f p q hp hq hne N
  letI := crossRestriction_isIso f q p hq hp hne.symm N
  exact twistDownSwap_hom_inclusion p q N

@[reassoc (attr := simp)]
theorem swap_inv_inclusion :
    (swap f p q hp hq hne N).inv ≫ (insertionSequence p (twistDown q N)).f ≫
      (insertionSequence q N).f =
    (insertionSequence q (twistDown p N)).f ≫ (insertionSequence p N).f := by
  letI := crossRestriction_isIso f p q hp hq hne N
  letI := crossRestriction_isIso f q p hq hp hne.symm N
  exact twistDownSwap_inv_inclusion p q N

end ArithCoh.Archimedean.ComplexPointInsertion.DistinctPointKernelSwap
