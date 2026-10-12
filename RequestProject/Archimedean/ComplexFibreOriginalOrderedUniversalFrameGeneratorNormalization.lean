import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalCartierCocycleClosed
import RequestProject.RelativeCanonical.LineRepresentation
import RequestProject.Vasiu.IdealSheafModuleFrames
import Mathlib.LinearAlgebra.TensorProduct.Submodule

/-!
# Normalize the genuine chart-frame GENERATORS with original Cartier equations

The preceding source closed the global three-ideal Cartier
cocycle condition by selecting generating-section coordinates.
For the remaining inclusion-MAP coherence, one needs more
than the equality of line transition cocycles: the chart
generator of each ACTUAL module sheaf must be identified
with the literal Cartier section in the ORIGINAL curve.

Use pinned lineFrameGenerator, which is constructed from
the actual coordinate trivialization at a chart index.
For the new generatingSectionTrivialOn this is exactly
the original ideal's regularEquationSection, not a
scalar-multiple frame chosen independently.

We prove all THREE original frame-generator equalities:
  e1(q) = regularEquationSection(I1,q.t1),
  e2(q) = regularEquationSection(I2,q.t2),
  eD(q) = regularEquationSection(ID,q.t1*q.t2).

Composing with each ACTUAL ideal-module inclusion into
O_T gives exactly q.t1, q.t2, q.t1*q.t2.

The canonical pinned Submodule.mulMap' I1 I2 sends
the actual two original affine ideal generators to
the actual original PRODUCT ideal generator, with
coefficient ONE. This fixes the final possible
multiplicative normalization scalar before comparing
chartTensorIso with the TRUE nested ideal inclusion.

Thus the remaining proof is now strictly the sheaf-map
compatibility of the chart-tensor iso with the true
multiplication map, not an unknown frame scalar
or a fake identification of separate closed-immersion
ideal-module carriers.

Source-only, no Lean/Lake/CI, existing branch only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom
open scoped TensorProduct

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The REAL first original Cartier line-frame generator
is exactly its original ideal-equation section. -/
theorem originalUniversalFirstLineFrameGenerator_eq
    (q : OriginalUniversalCartierPairChart C σ) :
    lineFrameGenerator
      (originalUniversalCartierAtlasOpen C σ)
      (originalUniversalCartierFirstTrivialOn C σ) q =
    (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.regularEquationSection
      q.U q.t1 q.firstEq := by
  simpa only [originalUniversalCartierFirstTrivialOn,
      regularEquationGeneratingTrivialOn,
      originalUniversalCartierAtlasOpen,
      Scheme.Modules.presheaf,
      Functor.map_id] using
    (generatingSectionTrivialOn_symm_one
      (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModules
      q.U.1
      ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.regularEquationSection
        q.U q.t1 q.firstEq)
      ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.isFrameOn_regularEquationSection
        q.U q.regular1 q.firstEq)
      q.U.1 le_rfl)

/-- The second ACTUAL original Cartier line-frame generator
is its literal second tautological ideal equation. -/
theorem originalUniversalSecondLineFrameGenerator_eq
    (q : OriginalUniversalCartierPairChart C σ) :
    lineFrameGenerator
      (originalUniversalCartierAtlasOpen C σ)
      (originalUniversalCartierSecondTrivialOn C σ) q =
    (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.regularEquationSection
      q.U q.t2 q.secondEq := by
  simpa only [originalUniversalCartierSecondTrivialOn,
      regularEquationGeneratingTrivialOn,
      originalUniversalCartierAtlasOpen,
      Scheme.Modules.presheaf,
      Functor.map_id] using
    (generatingSectionTrivialOn_symm_one
      (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModules
      q.U.1
      ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.regularEquationSection
        q.U q.t2 q.secondEq)
      ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.isFrameOn_regularEquationSection
        q.U q.regular2 q.secondEq)
      q.U.1 le_rfl)

/-- The ACTUAL original product-ideal line generator has
exactly the literal original double Cartier equation
t1*t2; diagonal collisions retain multiplicity. -/
theorem originalUniversalDoubleLineFrameGenerator_eq
    (q : OriginalUniversalCartierPairChart C σ) :
    lineFrameGenerator
      (originalUniversalCartierAtlasOpen C σ)
      (originalUniversalCartierDoubleTrivialOn C σ) q =
    (complexFibreOriginalOrderedDoubleIdeal C σ).regularEquationSection
      q.U (q.t1*q.t2)
      (OriginalUniversalCartierPairChart.doubleEq C σ q) := by
  simpa only [originalUniversalCartierDoubleTrivialOn,
      regularEquationGeneratingTrivialOn,
      originalUniversalCartierAtlasOpen,
      Scheme.Modules.presheaf,
      Functor.map_id] using
    (generatingSectionTrivialOn_symm_one
      (complexFibreOriginalOrderedDoubleIdeal C σ).toModules
      q.U.1
      ((complexFibreOriginalOrderedDoubleIdeal C σ).regularEquationSection
        q.U (q.t1*q.t2)
        (OriginalUniversalCartierPairChart.doubleEq C σ q))
      ((complexFibreOriginalOrderedDoubleIdeal C σ).isFrameOn_regularEquationSection
        q.U (OriginalUniversalCartierPairChart.regularDouble C σ q)
        (OriginalUniversalCartierPairChart.doubleEq C σ q))
      q.U.1 le_rfl)

/-- The genuine first chart generator maps into the
original structure ring as EXACTLY q.t1. -/
theorem originalUniversalFirstLineFrameGenerator_ambient
    (q : OriginalUniversalCartierPairChart C σ) :
    ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModulesι).app
      q.U.1 (lineFrameGenerator
        (originalUniversalCartierAtlasOpen C σ)
        (originalUniversalCartierFirstTrivialOn C σ) q) =
      q.t1 := by
  rw [originalUniversalFirstLineFrameGenerator_eq C σ q]
  exact (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModulesι_regularEquationSection
    q.U q.t1 q.firstEq

/-- The true second original chart generator maps to
the exact second section equation q.t2. -/
theorem originalUniversalSecondLineFrameGenerator_ambient
    (q : OriginalUniversalCartierPairChart C σ) :
    ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModulesι).app
      q.U.1 (lineFrameGenerator
        (originalUniversalCartierAtlasOpen C σ)
        (originalUniversalCartierSecondTrivialOn C σ) q) =
      q.t2 := by
  rw [originalUniversalSecondLineFrameGenerator_eq C σ q]
  exact (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModulesι_regularEquationSection
    q.U q.t2 q.secondEq

/-- Original double line generator maps to the true
product equation with coefficient 1, not merely a
unit multiple of the correct Cartier divisor. -/
theorem originalUniversalDoubleLineFrameGenerator_ambient
    (q : OriginalUniversalCartierPairChart C σ) :
    ((complexFibreOriginalOrderedDoubleIdeal C σ).toModulesι).app
      q.U.1 (lineFrameGenerator
        (originalUniversalCartierAtlasOpen C σ)
        (originalUniversalCartierDoubleTrivialOn C σ) q) =
      q.t1*q.t2 := by
  rw [originalUniversalDoubleLineFrameGenerator_eq C σ q]
  exact (complexFibreOriginalOrderedDoubleIdeal C σ).toModulesι_regularEquationSection
    q.U (q.t1*q.t2)
    (OriginalUniversalCartierPairChart.doubleEq C σ q)

/-- The actual pinned original ideal multiplication on a
common Cartier chart sends the two genuine affine ideal
generators to their exact product, which is the original
double ideal generator. -/
theorem originalUniversalCartierAffine_mul_generators
    (q : OriginalUniversalCartierPairChart C σ) :
    let R := Γ(complexFibreOriginalOrderedDoubleTotal C σ,q.U.1)
    let x : complexFibreOriginalOrderedAffineFirstIdeal C σ q.U :=
      ⟨q.t1, by rw [q.firstEq]; exact Ideal.mem_span_singleton_self _⟩
    let y : complexFibreOriginalOrderedAffineSecondIdeal C σ q.U :=
      ⟨q.t2, by rw [q.secondEq]; exact Ideal.mem_span_singleton_self _⟩
    ((Submodule.mulMap'
      (complexFibreOriginalOrderedAffineFirstIdeal C σ q.U)
      (complexFibreOriginalOrderedAffineSecondIdeal C σ q.U)
      (x ⊗ₜ[R] y) :
      complexFibreOriginalOrderedAffineFirstIdeal C σ q.U *
      complexFibreOriginalOrderedAffineSecondIdeal C σ q.U) : R) =
    q.t1*q.t2 := by
  dsimp only
  exact Submodule.val_mulMap'_tmul _ _

end ArithCoh.Archimedean
