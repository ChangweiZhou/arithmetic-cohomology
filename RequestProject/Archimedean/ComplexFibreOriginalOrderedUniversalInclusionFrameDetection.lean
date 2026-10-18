import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalFrameGeneratorNormalization
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalProductKernelClosed
import RequestProject.RelativeCanonical.GeneratingSectionMapDetection

/-!
# Reduce the LAST original double-ideal inclusion coherence to REAL chart frames

The previous source closed the true categorical original
Cartier cocycle and gave an unconditional source-level
ID.toModules≅K12 as genuine sheaf OBJECTS. However,
coherence of the two ACTUAL ID→I1 morphisms remains.

We now specialize the generic real-sheaf-map detection
theorem to the genuine common Cartier atlas of the
original relative double T=X_C×B:

* its open cover is produced from original smoothness;
* at chart q the true generating section of ID.toModules
  is the original regularEquationSection(t1_q*t2_q);
* its IsFrameOn was proved for ALL subopens, not just
  at the colliding point;
* the two morphisms are the original nested-ideal
  inclusion followed by the canonical closed-section
  image-module comparison, and the ACTUAL product
  ideal-to-insertion-kernel iso followed by the
  original second-insertion kernel inclusion.

Define one explicit ORIGINAL GENERATOR equality per chart.
Prove that those equalities imply the GLOBAL equality
of morphisms in the O_T-module sheaf category, using
the actual sheaf separation and line-frame detection.

This is strictly stronger than exhibiting an isomorphism
of objects or comparing determinant/Picard classes,
and requires no synthetic quotient assumption.

The per-chart generator comparison is STILL OPEN;
to discharge it, unfold the already constructed
chartTensorIso and its literal chartTensorPresheafMap
on the normalized product-frame 1, and compare with
DRR.Divisor.idealMulKernel_comp_ι and the real
nested ideal inclusion.

After that ONE formula the supported quotient and
B-kernel receiving line become unconditional by
the previously created exactness/cokernel consumers.
Source only; no Lean/Lake/CI, same existing branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The genuinely missing original first-inclusion
coherence is reduced to evaluation of the SAME TWO
real ideal maps on just the ORIGINAL Cartier product
generator of every common affine chart. -/
def OriginalUniversalFirstInclusionFrameCondition
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) : Prop :=
  ∀ q : OriginalUniversalCartierPairChart C σ,
    ((complexFibreOriginalOrderedFirstNestedIdealSequence C σ).f ≫
      (complexFibreOriginalOrderedFirstIdeal_moduleIso C σ).hom).app q.U.1
      (lineFrameGenerator
        (originalUniversalCartierAtlasOpen C σ)
        (originalUniversalCartierDoubleTrivialOn C σ) q) =
    ((originalUniversalFirstThenSecond_productKernelIso_proved C σ hSmooth).hom ≫
      (complexFibreOriginalOrderedFirstThenSecondInsertion C σ).f).app q.U.1
      (lineFrameGenerator
        (originalUniversalCartierAtlasOpen C σ)
        (originalUniversalCartierDoubleTrivialOn C σ) q)

/-- Proof that the named ORIGINAL first chart-normalization
condition suffices to close the GLOBAL inclusion-morphism
equality. It uses actual original open-cover frames and
sheaf separatedness, not local rank counting. -/
theorem originalUniversalFirstInclusion_of_frameCondition
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hFrame : OriginalUniversalFirstInclusionFrameCondition C σ hSmooth) :
    OriginalUniversalFirstKernelInclusionEquality C σ hSmooth := by
  let U := originalUniversalCartierAtlasOpen C σ
  let A := originalUniversalCartierDoubleTrivialOn C σ
  let s := fun q => lineFrameGenerator U A q
  have hCover : (⨆ q, U q) = ⊤ :=
    originalUniversalCartierAtlas_covers C σ hSmooth
  have hGenerators (q : OriginalUniversalCartierPairChart C σ) :
      Scheme.Modules.IsFrameOn (s q) (U q) := by
    rw [show s q = (complexFibreOriginalOrderedDoubleIdeal C σ).regularEquationSection
        q.U (q.t1*q.t2)
        (OriginalUniversalCartierPairChart.doubleEq C σ q) from
      originalUniversalDoubleLineFrameGenerator_eq C σ q]
    exact (complexFibreOriginalOrderedDoubleIdeal C σ).isFrameOn_regularEquationSection
      q.U (OriginalUniversalCartierPairChart.regularDouble C σ q)
      (OriginalUniversalCartierPairChart.doubleEq C σ q)
  exact sheafHom_eq_of_cover_generators U hCover s hGenerators
    ((complexFibreOriginalOrderedFirstNestedIdealSequence C σ).f ≫
      (complexFibreOriginalOrderedFirstIdeal_moduleIso C σ).hom)
    ((originalUniversalFirstThenSecond_productKernelIso_proved C σ hSmooth).hom ≫
      (complexFibreOriginalOrderedFirstThenSecondInsertion C σ).f)
    hFrame

/-- Same precise original frame condition for the
SECOND incidence ordering, requiring only the actual
double product equation generator on each common chart. -/
def OriginalUniversalSecondInclusionFrameCondition
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) : Prop :=
  ∀ q : OriginalUniversalCartierPairChart C σ,
    ((complexFibreOriginalOrderedSecondNestedIdealSequence C σ).f ≫
      (complexFibreOriginalOrderedSecondIdeal_moduleIso C σ).hom).app q.U.1
      (lineFrameGenerator
        (originalUniversalCartierAtlasOpen C σ)
        (originalUniversalCartierDoubleTrivialOn C σ) q) =
    ((originalUniversalSecondThenFirst_productKernelIso_proved C σ hSmooth).hom ≫
      (complexFibreOriginalOrderedSecondThenFirstInsertion C σ).f).app q.U.1
      (lineFrameGenerator
        (originalUniversalCartierAtlasOpen C σ)
        (originalUniversalCartierDoubleTrivialOn C σ) q)

/-- Generic sheaf-map detection applied in reverse:
once the actual original second frame generator equality
is proved, the second global inclusion equality follows. -/
theorem originalUniversalSecondInclusion_of_frameCondition
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hFrame : OriginalUniversalSecondInclusionFrameCondition C σ hSmooth) :
    OriginalUniversalSecondKernelInclusionEquality C σ hSmooth := by
  let U := originalUniversalCartierAtlasOpen C σ
  let A := originalUniversalCartierDoubleTrivialOn C σ
  let s := fun q => lineFrameGenerator U A q
  have hCover : (⨆ q, U q) = ⊤ :=
    originalUniversalCartierAtlas_covers C σ hSmooth
  have hGenerators (q : OriginalUniversalCartierPairChart C σ) :
      Scheme.Modules.IsFrameOn (s q) (U q) := by
    rw [show s q = (complexFibreOriginalOrderedDoubleIdeal C σ).regularEquationSection
        q.U (q.t1*q.t2)
        (OriginalUniversalCartierPairChart.doubleEq C σ q) from
      originalUniversalDoubleLineFrameGenerator_eq C σ q]
    exact (complexFibreOriginalOrderedDoubleIdeal C σ).isFrameOn_regularEquationSection
      q.U (OriginalUniversalCartierPairChart.regularDouble C σ q)
      (OriginalUniversalCartierPairChart.doubleEq C σ q)
  exact sheafHom_eq_of_cover_generators U hCover s hGenerators
    ((complexFibreOriginalOrderedSecondNestedIdealSequence C σ).f ≫
      (complexFibreOriginalOrderedSecondIdeal_moduleIso C σ).hom)
    ((originalUniversalSecondThenFirst_productKernelIso_proved C σ hSmooth).hom ≫
      (complexFibreOriginalOrderedSecondThenFirstInsertion C σ).f)
    hFrame

end ArithCoh.Archimedean
