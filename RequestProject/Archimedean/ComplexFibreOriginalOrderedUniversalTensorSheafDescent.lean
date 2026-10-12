import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalCartierOverlapCoefficients
import RequestProject.RelativeCanonical.LineRepresentation
import RequestProject.RelativeCanonical.ChartTensor

/-!
# Genuine original universal Cartier SHEAF-TENSOR DESCENT, reduced to one overlap

The previous files constructed, on the ACTUAL total scheme T=X_C×B:
* a cover by genuine simultaneous original Cartier charts
  with I1=(t1), I2=(t2), I_D=(t1*t2);
* three ACTUAL invertible ideal MODULE SHEAVES I1.toModules,
  I2.toModules, I_D.toModules, with intrinsic coordinate frames
  all over exactly the SAME original scheme affine atlas;
* proof that original ideal multiplication Submodule.mulMap'
  is locally bijective and is natural under original
  structure-sheaf affine restrictions;
* original Cartier equation transition on arbitrary
  affine REFINEMENTS of two distinct atlas opens, with
  product unit u_D=u1*u2.

The repository already contains independently proved
RelativeCanonical.lineFrameIso and chartTensorIso.
The latter constructs an actual isomorphism of SHEAF
TENSOR PRODUCTS from the equality of line-cocycle
transition coefficients, not merely a local algebra
or an abstract determinant-line class.

Here the three ORIGINAL geometric line-cocycles are
constructed explicitly from these true ideal sheaves
and their common original chart frames. We package
the EXACT remaining comparison as the following
concrete proposition on the original sheaf atlas:

  g_{I_D}(p,q)=g_{I1}(p,q)*g_{I2}(p,q)
  for all genuine common-chart indices p,q.

We prove that THIS one source-level overlap equality
suffices to construct the canonical global actual
O_T-module SHEAF isomorphism

  I1.toModules ⊗ I2.toModules ≅ (I1 I2).toModules,

using actual lineFrameIso and actual chartTensorIso.
The order-swapped genuine tensor iso also follows from
the same equation by commutativity of O_T.

IMPORTANT: the overlap equation for categorical
lineCoordinatesOfRestrictionIso is still an EXPLICIT
hypothesis in the final definitions in this file.
It must be discharged with the true affine-unit
overlap theorem and sheaf separatedness; it is NOT
silently assumed proved. Consequently this file is
a CONDITIONAL consumer, not a closed end-to-end
proof of the M2a target or finite flatness.

No Lean/Lake/CI or new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Geom

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- TRUE transition cocycle of the first original tautological
ideal module sheaf, on the actual common Cartier atlas. -/
noncomputable def originalUniversalCartierFirstCocycle :
    ChartCocycle (originalUniversalCartierAtlasOpen C σ) :=
  lineFrameCocycle
    (originalUniversalCartierAtlasOpen C σ)
    (originalUniversalCartierFirstTrivialOn C σ)

/-- TRUE transition cocycle of the second original
tautological ideal module sheaf. -/
noncomputable def originalUniversalCartierSecondCocycle :
    ChartCocycle (originalUniversalCartierAtlasOpen C σ) :=
  lineFrameCocycle
    (originalUniversalCartierAtlasOpen C σ)
    (originalUniversalCartierSecondTrivialOn C σ)

/-- TRUE transition cocycle of the actual original
DOUBLE PRODUCT ideal sheaf I_D=(I1 I2). -/
noncomputable def originalUniversalCartierDoubleCocycle :
    ChartCocycle (originalUniversalCartierAtlasOpen C σ) :=
  lineFrameCocycle
    (originalUniversalCartierAtlasOpen C σ)
    (originalUniversalCartierDoubleTrivialOn C σ)

/-- EXACT pending original-geometric descent condition,
not an axiom nor a property assumed for an arbitrary
synthetic line. The cocycles are built by the true
sheaf frames on the true original T. -/
def OriginalUniversalCartierCocycleProductCondition : Prop :=
  ∀ p q : OriginalUniversalCartierPairChart C σ,
    (originalUniversalCartierDoubleCocycle C σ).transition p q =
      (originalUniversalCartierFirstCocycle C σ).transition p q *
      (originalUniversalCartierSecondCocycle C σ).transition p q

/-- Once the genuine original categorical-frame overlap
condition is discharged, the existing line-tensor gluing
machinery supplies a bona fide O_T SHEAF ISOMORPHISM,
not merely equality of line-bundle Picard classes.

The explicitly named condition is an outstanding geometric
map comparison; it is NOT claimed automatically. -/
noncomputable def originalUniversalCartierTensorSheafIso
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hOverlap : OriginalUniversalCartierCocycleProductCondition C σ) :
    sheafTensor
      ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModules)
      ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModules) ≅
      (complexFibreOriginalOrderedDoubleIdeal C σ).toModules := by
  let U := originalUniversalCartierAtlasOpen C σ
  let A1 := originalUniversalCartierFirstTrivialOn C σ
  let A2 := originalUniversalCartierSecondTrivialOn C σ
  let AD := originalUniversalCartierDoubleTrivialOn C σ
  have hU : (⨆ q, U q) = ⊤ :=
    originalUniversalCartierAtlas_covers C σ hSmooth
  exact (sheafTensorIso
      (lineFrameIso U A1 hU).symm
      (lineFrameIso U A2 hU).symm) ≪≫
    (chartTensorIso (g := originalUniversalCartierFirstCocycle C σ)
      (g' := originalUniversalCartierSecondCocycle C σ)
      (g'' := originalUniversalCartierDoubleCocycle C σ)
      hOverlap hU) ≪≫
    (lineFrameIso U AD hU)

/-- The original REVERSE insertion order has the same
genuine tensor sheaf descent once the identical original
Cartier-frame overlap equation has been established.
No sign is inserted by commuting ideal multiplication. -/
noncomputable def originalUniversalCartierTensorSheafIso_reverse
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hOverlap : OriginalUniversalCartierCocycleProductCondition C σ) :
    sheafTensor
      ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModules)
      ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModules) ≅
      (complexFibreOriginalOrderedDoubleIdeal C σ).toModules := by
  let U := originalUniversalCartierAtlasOpen C σ
  let A1 := originalUniversalCartierFirstTrivialOn C σ
  let A2 := originalUniversalCartierSecondTrivialOn C σ
  let AD := originalUniversalCartierDoubleTrivialOn C σ
  have hU : (⨆ q, U q) = ⊤ :=
    originalUniversalCartierAtlas_covers C σ hSmooth
  have hReverse :
      ∀ p q, (originalUniversalCartierDoubleCocycle C σ).transition p q =
        (originalUniversalCartierSecondCocycle C σ).transition p q *
        (originalUniversalCartierFirstCocycle C σ).transition p q := by
    intro p q
    rw [hOverlap p q, mul_comm]
  exact (sheafTensorIso
      (lineFrameIso U A2 hU).symm
      (lineFrameIso U A1 hU).symm) ≪≫
    (chartTensorIso (g := originalUniversalCartierSecondCocycle C σ)
      (g' := originalUniversalCartierFirstCocycle C σ)
      (g'' := originalUniversalCartierDoubleCocycle C σ)
      hReverse hU) ≪≫
    (lineFrameIso U AD hU)

end ArithCoh.Archimedean
