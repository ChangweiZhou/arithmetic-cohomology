module

public import RequestProject.Mumford.OriginalOmegaTwoAtlasRefinement
public import RequestProject.Mumford.OriginalS6OmegaDivisorNormNaturalityInput

/-!
# ORIGINAL S6 norm multiplication on a genuine TWO-ATLAS common refinement

The previous file constructs an actual common affine cover
    W_(i,j) = a.U_i ∩ b.U_j
of the original projective arithmetic curve C, equipped with the
literal RESTRICTIONS of the two original omega frames.

Here we put those TWO distinct frame families into one real
`AffineCommonFrames` object. The resulting omega|E and omega²|E
chart modules are the genuine restrictions of the original
dualizing sheaf and its tensor-square to the ORIGINAL finite-flat
Cartier divisor E. This is not the old same-cover frame swap
re-labelled: a and b may have different underlying index sets
and entirely different affine open covers.

The previous proved native original S6 multiplication-square
producer can now be instantiated on this common refinement,
giving the complete B-linear diagram (B=Gamma(E,O_E))
between the a-restricted and b-restricted omega chart-section
multiplications. The exact INVERSE-map `hMult` consumed by
`FiniteNormGeometricNaturality` is produced as well.

This is a cross-cover REFINEMENT-LEVEL multiplicative coherence
statement. To obtain independence of the ORIGINAL unrefined
atlas-dependent norm comparisons, it remains to show compatibility
of their restriction-to-refinement maps, then identify localized
top exterior determinants with the original global S6 quotient
lattices and descend.

No normalization scalar, external Mumford map, or determinant
comparison is assumed. Uncompiled source candidate; no CI.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

/-- One ACTUAL finite affine common-refinement atlas carrying the two
independently restricted original omega frame systems simultaneously. -/
noncomputable def twoAtlasMixedFrames [C.X.IsSeparated] :
    AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf where
  ι := twoAtlasIndex C a b
  fintype := by
    letI := a.fintype
    letI := b.fintype
    infer_instance
  U := twoAtlasOpens C a b
  affine := twoAtlas_affine C a b
  cover := twoAtlas_cover C a b
  A := twoAtlasLeftFrames C a b
  B := twoAtlasRightFrames C a b

/-- For two arbitrary original atlases, the actual restricted
omega section multiplication is natural under their FORCED common
refinement frame change. All four sides are genuine B-modules,
with B=Γ(E,O_E). Both multiplication maps were constructed from
the corresponding original pulled-back geometric line sheaves. -/
theorem twoAtlas_originalOmegaS6_multiplication_square
    [C.X.IsSeparated]
    (E : RelEffCartierDivisor C.f) :
    (originalOmegaChartMultiplication C E
      (swapOriginalOmegaFrames C (twoAtlasMixedFrames C a b))).trans
        (originalOmegaSquaredS6FrameChange C E
          (twoAtlasMixedFrames C a b)) =
    (TensorProduct.congr
        (originalOmegaS6FrameChange C E
          (twoAtlasMixedFrames C a b))
        (originalOmegaS6FrameChange C E
          (twoAtlasMixedFrames C a b))).trans
      (originalOmegaChartMultiplication C E
        (twoAtlasMixedFrames C a b)) :=
  originalOmegaS6FrameChange_multiplication_square C E
    (twoAtlasMixedFrames C a b)

/-- The precise inverse-map commutation required by the
native original finite norm determinant comparison is PRODUCED
on the common refinement of TWO DIFFERENT original atlases.
It is not a named `hMult` hypothesis. -/
theorem twoAtlas_originalOmegaS6_norm_hMult
    [C.X.IsSeparated]
    (E : RelEffCartierDivisor C.f) :
    (originalOmegaChartMultiplication C E
      (swapOriginalOmegaFrames C (twoAtlasMixedFrames C a b))).symm.trans
       (TensorProduct.congr
         (originalOmegaS6FrameChange C E
           (twoAtlasMixedFrames C a b))
         (originalOmegaS6FrameChange C E
           (twoAtlasMixedFrames C a b))) =
    (originalOmegaSquaredS6FrameChange C E
      (twoAtlasMixedFrames C a b)).trans
       (originalOmegaChartMultiplication C E
         (twoAtlasMixedFrames C a b)).symm :=
  originalOmegaS6FrameChange_norm_hMult C E
    (twoAtlasMixedFrames C a b)

end ArithCoh.Mumford.OriginalS6Divisor
