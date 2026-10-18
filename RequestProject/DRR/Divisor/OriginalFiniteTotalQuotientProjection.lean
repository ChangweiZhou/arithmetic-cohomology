module

public import RequestProject.DRR.Divisor.OriginalTwoStageFiniteComparison
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedCech
public import RequestProject.DRR.InsertionMaps.ExtensionSequence
public import RequestProject.SerreLambda.CommonCechSourceMap

/-!
# R25: a genuine finite-model projection to the original total supported quotient

The missing R24 quotient-side problem is NOT the existence of an abstract
determinant line for Q_{E,F}(N): R22–23 constructed its true finite-flat
H0 determinant and normalized S6 finite model. Rather, it is to compare
the actual QUOTIENT maps of the E/F and F/E compatible nonacyclic
finite-projective insertion towers, preserving their S6 augmentations
and degree-one extension blocks.

Starting from the actual original sheaf/S6 exact sequence

  N(-F)(-E) -> N -> Q_{E,F}(N),

the existing `ExtensionModel.middleModel` constructs the DIRECT
compatible finite extension D of the same original double-kernel
finite projective model M. Its `finiteProjection` is a genuine chain
map D -> [H0(Q_total) -> 0]; its `augmentation_projection`
proves that this finite quotient projection agrees with the original
geometric S6 quotient map N -> Q_total after the original
augmentation into unchanged Cech complexes.

For ANY finite projective model T of the SAME original S6 ambient
complex of N, the existing `projectiveModel_comparison T D` now
gives a genuine integral finite TOTAL quotient projection

  T -> D -> [H0(Q_total) -> 0].

The source theorem below identifies its composed S6 augmentation
with the ACTUAL original quotient S6 map up to the canonical
projective-model comparison homotopy. This retains the original
nonacyclic ambient H1 via the finite two-term augmentation
and does NOT assert raw Cech cochains are finite projective.

These are SOURCE-ONLY Lean theorem candidates. The actual E/F versus
F/E quotient projection HOMOTOPY and graded determinant Koszul
permutation are handled in the following producer, not postulated here.
No Lean build, axiom audit or CI run.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The original direct finite extension's ACTUAL total-supported
quotient map, concentrated in degree zero and retaining its full
extension block in the source differential. -/
def originalDirectFiniteTotalQuotientProjection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (originalTotalDirectAmbientFiniteModel C E F N hN).d
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N))) := by
  haveI := originalDoubleSupportedS6H0_projective C E F N hN
  exact ExtensionModel.finiteProjection
    (originalDoubleKernelTotalS6Exact C E F N hN)
    (originalTwoStageKernelFiniteModel C E F N hN)

/-- The finite quotient projection augments to the SAME ORIGINAL
geometric quotient map on the original S6 complex of N. -/
theorem originalDirectFiniteTotalQuotientProjection_augmentation
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (ExtensionModel.quotientToAmbient
      (dC := commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))).comp
      (originalDirectFiniteTotalQuotientProjection C E F N hN) =
    (originalDoubleQuotientCechProjection C E F N).comp
      (originalTotalDirectAmbientFiniteModel C E F N hN).toC := by
  haveI := originalDoubleSupportedS6H0_projective C E F N hN
  rw [← originalDoubleKernelTotalS6Exact_projection C E F N hN]
  exact ExtensionModel.augmentation_projection
    (originalDoubleKernelTotalS6Exact C E F N hN)
    (originalTwoStageKernelFiniteModel C E F N hN)

/-- ORIGINAL total-supported quotient projection of ANY finite
projective model T of the UNCHANGED original S6 complex of N.
The comparison T -> direct D is produced by the existing
S4/S6 projective-model lifting, not supplied as a comparison
scalar or as an assumed filtered diagram. -/
def originalFiniteTotalQuotientProjection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (T : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C N)) :
    TwoTermHom T.d
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N))) :=
  (originalDirectFiniteTotalQuotientProjection C E F N hN).comp
    (projectiveModel_comparison T
      (originalTotalDirectAmbientFiniteModel C E F N hN))

/-- After the ACTUAL quotient-cycle inclusion, the finite
quotient projection is homotopic to the original geometric
S6 quotient map following the ORIGINAL ambient augmentation.
The proof is the REAL direct-extension quotient square and
the existing projective-model augmentation homotopy.
No H1(N) vanishing or arbitrary chart-section finiteness. -/
theorem originalFiniteTotalQuotientProjection_augmentationHomotopy
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (T : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C N)) :
    TwoTermHomotopy
      ((ExtensionModel.quotientToAmbient
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N))).comp
        (originalFiniteTotalQuotientProjection C E F N hN T))
      ((originalDoubleQuotientCechProjection C E F N).comp T.toC) := by
  let D := originalTotalDirectAmbientFiniteModel C E F N hN
  let q := originalDirectFiniteTotalQuotientProjection C E F N hN
  let e := originalDoubleQuotientCechProjection C E F N
  let c := projectiveModel_comparison T D
  have hproj := originalDirectFiniteTotalQuotientProjection_augmentation
    C E F N hN
  have H := (projectiveModel_comparison_spec T D).some.compLeft e
  change TwoTermHomotopy
    ((e.comp D.toC).comp c) (e.comp T.toC) at H
  rw [← hproj] at H
  exact H

end ArithCoh.DRR.Divisor
