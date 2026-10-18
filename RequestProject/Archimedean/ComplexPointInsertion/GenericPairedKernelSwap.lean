module

public import RequestProject.DRR.Divisor.InsertionKernel

/-!
# The original two restriction kernels, with their composite inclusions

The comparison below is constructed by two universal kernel lifts. The actual
twist specialization uses the two pullback/pushforward unit naturality squares.
Its cross-restriction monomorphism hypotheses are explicit: the distinct-support
geometry must prove these, rather than supply an arbitrary swap isomorphism.
No tensor presentation, local frame, or local-rank-one assumption is used.

This is a fresh source reconstruction, not recovered pre-reset source bytes.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ArithCoh.Archimedean.ComplexPointInsertion
namespace GenericPairedKernelSwap

universe v u

section Kernels

variable {C : Type u} [Category.{v} C] [Abelian C]
  {N P Q P' Q' : C}
  (f : N ⟶ P) (g : N ⟶ Q)
  (a : kernel g ⟶ P') (b : kernel f ⟶ Q')
  (j : P' ⟶ P) (k : Q' ⟶ Q)
  (ha : a ≫ j = kernel.ι g ≫ f)
  (hb : b ≫ k = kernel.ι f ≫ g)

/-- The double-kernel inclusion factors through the other first kernel. -/
def toFirst : kernel a ⟶ kernel f :=
  kernel.lift f (kernel.ι a ≫ kernel.ι g) (by
    rw [Category.assoc, ← ha, ← Category.assoc,
      kernel.condition, zero_comp])

@[reassoc (attr := simp)]
theorem toFirst_ι :
    toFirst f g a j ha ≫ kernel.ι f = kernel.ι a ≫ kernel.ι g :=
  kernel.lift_ι _ _ _

/-- Cancellation of the actual cross restriction permits the second lift. -/
def hom [Mono k] : kernel a ⟶ kernel b :=
  kernel.lift b (toFirst f g a j ha) (by
    apply (cancel_mono k).1
    rw [Category.assoc, hb, ← Category.assoc, toFirst_ι]
    simp only [Category.assoc, kernel.condition, comp_zero, zero_comp])

@[reassoc (attr := simp)]
theorem hom_ι [Mono k] :
    hom f g a b j k ha hb ≫ kernel.ι b = toFirst f g a j ha :=
  kernel.lift_ι _ _ _

@[reassoc (attr := simp)]
theorem hom_ι_ι [Mono k] :
    hom f g a b j k ha hb ≫ kernel.ι b ≫ kernel.ι f =
      kernel.ι a ≫ kernel.ι g := by
  rw [← Category.assoc, hom_ι, toFirst_ι]

/-- The constructed swap is normalized over the original common ambient object. -/
def swap [Mono j] [Mono k] : kernel a ≅ kernel b where
  hom := hom f g a b j k ha hb
  inv := hom g f b a k j hb ha
  hom_inv_id := by
    apply equalizer.hom_ext
    apply equalizer.hom_ext
    simp only [Category.assoc, hom_ι_ι, Category.id_comp]
  inv_hom_id := by
    apply equalizer.hom_ext
    apply equalizer.hom_ext
    simp only [Category.assoc, hom_ι_ι, Category.id_comp]

@[reassoc (attr := simp)]
theorem swap_hom_ι_ι [Mono j] [Mono k] :
    (swap f g a b j k ha hb).hom ≫ kernel.ι b ≫ kernel.ι f =
      kernel.ι a ≫ kernel.ι g :=
  hom_ι_ι f g a b j k ha hb

@[reassoc (attr := simp)]
theorem swap_inv_ι_ι [Mono j] [Mono k] :
    (swap f g a b j k ha hb).inv ≫ kernel.ι a ≫ kernel.ι g =
      kernel.ι b ≫ kernel.ι f :=
  hom_ι_ι g f b a k j hb ha

end Kernels

section ActualRestrictionKernels

open ArithCoh.DRR.Divisor

variable {X P Q : Scheme.{u}} (p : P ⟶ X) (q : Q ⟶ X) (N : X.Modules)

/-- The cross map is the actual restriction functor applied to the other
original kernel inclusion. -/
abbrev crossRestriction :
    restrictQuot p (twistDown q N) ⟶ restrictQuot p N :=
  (Scheme.Modules.pullback p ⋙ Scheme.Modules.pushforward p).map
    (insertionSequence q N).f

/-- The original adjunction unit naturality square, in kernel-comparison order. -/
theorem restriction_naturality :
    (insertionSequence p (twistDown q N)).g ≫ crossRestriction p q N =
      (insertionSequence q N).f ≫ (insertionSequence p N).g := by
  simpa only [Functor.id_map] using
    ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.naturality
      (insertionSequence q N).f).symm

variable [Mono (crossRestriction p q N)] [Mono (crossRestriction q p N)]

/-- Swap the actual successive restriction kernels using only the genuine
cross-restriction monomorphisms and the original unit naturality squares. -/
def twistDownSwap : twistDown p (twistDown q N) ≅ twistDown q (twistDown p N) :=
  swap (insertionSequence p N).g (insertionSequence q N).g
    (insertionSequence p (twistDown q N)).g
    (insertionSequence q (twistDown p N)).g
    (crossRestriction p q N) (crossRestriction q p N)
    (restriction_naturality p q N) (restriction_naturality q p N)

@[reassoc (attr := simp)]
theorem twistDownSwap_hom_inclusion :
    (twistDownSwap p q N).hom ≫ (insertionSequence q (twistDown p N)).f ≫
        (insertionSequence p N).f =
      (insertionSequence p (twistDown q N)).f ≫ (insertionSequence q N).f :=
  swap_hom_ι_ι (insertionSequence p N).g (insertionSequence q N).g
    (insertionSequence p (twistDown q N)).g
    (insertionSequence q (twistDown p N)).g
    (crossRestriction p q N) (crossRestriction q p N)
    (restriction_naturality p q N) (restriction_naturality q p N)

@[reassoc (attr := simp)]
theorem twistDownSwap_inv_inclusion :
    (twistDownSwap p q N).inv ≫ (insertionSequence p (twistDown q N)).f ≫
        (insertionSequence q N).f =
      (insertionSequence q (twistDown p N)).f ≫ (insertionSequence p N).f :=
  swap_inv_ι_ι (insertionSequence p N).g (insertionSequence q N).g
    (insertionSequence p (twistDown q N)).g
    (insertionSequence q (twistDown p N)).g
    (crossRestriction p q N) (crossRestriction q p N)
    (restriction_naturality p q N) (restriction_naturality q p N)

end ActualRestrictionKernels

end GenericPairedKernelSwap
end ArithCoh.Archimedean.ComplexPointInsertion
