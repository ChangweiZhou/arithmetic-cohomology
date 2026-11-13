import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalCartierCocycleClosed
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalFrameGeneratorNormalization
import RequestProject.RelativeCanonical.ChartTensorGeneratorNormalization
import RequestProject.SerreLambda.SheafTensorFrameCoordinates

/-!
# Exact original Cartier product tensor SHEAF maps on true chart generators

The original universal ordered double ideal D=V(I1I2) now has three
real, generator-normalized ideal-module frame systems on ONE covering
affine atlas of the true relative total curve T=X_C×B.

The preceding generic ChartTensorGeneratorNormalization source proves
a stronger statement than abstract invertibility: the SAME chart-tensor
sheaf iso used in the original construction has forward frame coordinate
exactly the PRODUCT of the two actual factor coordinates.

Here we specialize it to the actual previously constructed source-level
unconditional original ideal sheaf isomorphisms
   I1.toModules ⊗ I2.toModules ≅ ID.toModules
and in reverse order, where ID=I1I2 is the true doubled-point ideal.

On each original common affine chart q, the genuine sheafification
unit inserts the PURE tensor of original ideal module frame
generators e1(q)⊗e2(q). The isomorphism maps it to EXACTLY the
original double ideal module frame eD(q), with coefficient 1.
Moreover the actual inverse maps eD(q) back to the same pure tensor.

The earlier FrameGeneratorNormalization source proves the images of
e1,e2,eD under the corresponding original ideal inclusions in
the ambient structure sheaf are q.t1,q.t2,q.t1*q.t2. Thus this
is a true original ring product normalization, not an arbitrary
Picard-class isomorphism with unspecified unit.

This closes one of the two specific calculations behind M2a-2.
The remaining one is comparing DRR.Divisor.twistDownIdealTensorIso
multiplication and the canonical nested-ideal map after the
closed-section image sheaf transport. They have not yet been
proved the same composite with I1.toModulesι.

Source only; no Lean/Lake/CI and no new branch. U candidate.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Geom ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The TRUE ORIGINAL first-then-second global sheaf
tensor isomorphism maps the actual pure tensor of the
two source Cartier generators to the exact original
DOUBLE-IDEAL generator, with coefficient ONE. -/
theorem originalUniversalCartierTensorSheafIso_generator
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (q : OriginalUniversalCartierPairChart C σ) :
    (originalUniversalCartierTensorSheafIso_proved C σ hSmooth).hom.app q.U.1
      (sheafTensorSection
        ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModules)
        ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModules)
        q.U.1
        ((lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
            (originalUniversalCartierFirstTrivialOn C σ) q) ⊗ₜ[
                Γ(complexFibreOriginalOrderedDoubleTotal C σ,q.U.1)]
          (lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
            (originalUniversalCartierSecondTrivialOn C σ) q))) =
    lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
      (originalUniversalCartierDoubleTrivialOn C σ) q := by
  change (framedTensorToLineIso
    (originalUniversalCartierAtlasOpen C σ)
    (originalUniversalCartierFirstTrivialOn C σ)
    (originalUniversalCartierSecondTrivialOn C σ)
    (originalUniversalCartierDoubleTrivialOn C σ)
    (originalUniversalCartierAtlas_covers C σ hSmooth)
    (originalUniversalCartierCocycleProduct_proved C σ)).hom.app q.U.1 _ = _
  exact framedTensorToLineIso_generator
    (originalUniversalCartierAtlasOpen C σ)
    (originalUniversalCartierFirstTrivialOn C σ)
    (originalUniversalCartierSecondTrivialOn C σ)
    (originalUniversalCartierDoubleTrivialOn C σ)
    (originalUniversalCartierAtlas_covers C σ hSmooth)
    (originalUniversalCartierCocycleProduct_proved C σ) q

/-- The ACTUAL original reverse-order tensor sheaf
map carries e2(q)⊗e1(q) to exactly the same eD(q).
No graded sign is introduced by commuting the
commutative ideal sections on the curve. -/
theorem originalUniversalCartierTensorSheafIso_reverse_generator
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (q : OriginalUniversalCartierPairChart C σ) :
    (originalUniversalCartierTensorSheafIso_reverse_proved C σ hSmooth).hom.app q.U.1
      (sheafTensorSection
        ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModules)
        ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModules)
        q.U.1
        ((lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
            (originalUniversalCartierSecondTrivialOn C σ) q) ⊗ₜ[
                Γ(complexFibreOriginalOrderedDoubleTotal C σ,q.U.1)]
          (lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
            (originalUniversalCartierFirstTrivialOn C σ) q))) =
    lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
      (originalUniversalCartierDoubleTrivialOn C σ) q := by
  have hReverse : ∀ p q : OriginalUniversalCartierPairChart C σ,
      (originalUniversalCartierDoubleCocycle C σ).transition p q =
      (originalUniversalCartierSecondCocycle C σ).transition p q *
      (originalUniversalCartierFirstCocycle C σ).transition p q := by
    intro p q
    rw [originalUniversalCartierCocycleProduct_proved C σ p q, mul_comm]
  change (framedTensorToLineIso
    (originalUniversalCartierAtlasOpen C σ)
    (originalUniversalCartierSecondTrivialOn C σ)
    (originalUniversalCartierFirstTrivialOn C σ)
    (originalUniversalCartierDoubleTrivialOn C σ)
    (originalUniversalCartierAtlas_covers C σ hSmooth)
    hReverse).hom.app q.U.1 _ = _
  exact framedTensorToLineIso_generator
    (originalUniversalCartierAtlasOpen C σ)
    (originalUniversalCartierSecondTrivialOn C σ)
    (originalUniversalCartierFirstTrivialOn C σ)
    (originalUniversalCartierDoubleTrivialOn C σ)
    (originalUniversalCartierAtlas_covers C σ hSmooth)
    hReverse q

/-- More useful reverse characterization: applying the
INVERSE of the TRUE original product-ideal tensor iso
to the actual doubled Cartier frame returns the SAME
pure original first/second ideal generator tensor. -/
theorem originalUniversalCartierTensorSheafIso_inverse_generator
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (q : OriginalUniversalCartierPairChart C σ) :
    (originalUniversalCartierTensorSheafIso_proved C σ hSmooth).inv.app q.U.1
      (lineFrameGenerator
        (originalUniversalCartierAtlasOpen C σ)
        (originalUniversalCartierDoubleTrivialOn C σ) q) =
    sheafTensorSection
      ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModules)
      ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModules)
      q.U.1
      ((lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
          (originalUniversalCartierFirstTrivialOn C σ) q) ⊗ₜ[
              Γ(complexFibreOriginalOrderedDoubleTotal C σ,q.U.1)]
        (lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
          (originalUniversalCartierSecondTrivialOn C σ) q)) := by
  let e := originalUniversalCartierTensorSheafIso_proved C σ hSmooth
  have he := originalUniversalCartierTensorSheafIso_generator C σ hSmooth q
  exact (congrArg (fun z => e.inv.app q.U.1 z) he).symm.trans (by
    simp only [← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id, Category.id_comp]
    rfl)

/-- The inverse of the reversed genuine original
ideal tensor sheaf iso sends the SAME true
product Cartier generator to e2⊗e1. -/
theorem originalUniversalCartierTensorSheafIso_reverse_inverse_generator
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (q : OriginalUniversalCartierPairChart C σ) :
    (originalUniversalCartierTensorSheafIso_reverse_proved C σ hSmooth).inv.app q.U.1
      (lineFrameGenerator
        (originalUniversalCartierAtlasOpen C σ)
        (originalUniversalCartierDoubleTrivialOn C σ) q) =
    sheafTensorSection
      ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModules)
      ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModules)
      q.U.1
      ((lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
          (originalUniversalCartierSecondTrivialOn C σ) q) ⊗ₜ[
              Γ(complexFibreOriginalOrderedDoubleTotal C σ,q.U.1)]
        (lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
          (originalUniversalCartierFirstTrivialOn C σ) q)) := by
  let e := originalUniversalCartierTensorSheafIso_reverse_proved C σ hSmooth
  have he := originalUniversalCartierTensorSheafIso_reverse_generator C σ hSmooth q
  exact (congrArg (fun z => e.inv.app q.U.1 z) he).symm.trans (by
    simp only [← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id, Category.id_comp]
    rfl)

end ArithCoh.Archimedean
